import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s32023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 8560118010396182773810) (lf 57349)) (node (lf 88859811084653856798556166) (lf 131956428636200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 1080977168320561230) (lf 1728595) (lf 1728595)) (node (lf 13724936103172049240148) (lf 7748299118475156291592) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 111061010333835) (lf 1008901983706660880) (lf 120952453627964) (lf 111061010333835)) (node (lf 4094074901) (lf 918833285667848244) (lf 4094074901) (lf 4094074901)) (node (lf 51133398278219) (lf 12818284556) (lf 51133398278219) (lf 51133398278219)) (node (lf 909407) (lf 81371108376588) (lf 909407) (lf 909407))) (node (node (lf 83418980840616371454885892) (lf 900818891990007836) (lf 1044953868054364248) (lf 83418980840616371454885892)) (node (lf 1564735) (lf 1080973874214862906) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 12818284586) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 747678906567671828) (lf 3375389) (lf 3375389))) (node (node (lf 51129237020685) (lf 918829986595848232) (lf 51129237020685) (lf 51129237020685)) (node (lf 99739700883462732043010058) (lf 113263120121934) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 1004413780866187334) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 828753594659717158) (lf 3293511) (lf 3293511)))) (node (node (node (lf 873778601320824964) (lf 3408255) (lf 909824986633027634) (lf 873778601320824964)) (node (lf 10920940896786378440712) (lf 900825490267832366) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1089990970752647314) (lf 1135039055815114836) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577650871) (lf 74772159741960) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 1008911879311458320) (lf 990910671452045372) (lf 9731956875)) (node (lf 100617327796375) (lf 9298122882434240004148) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 120959097602060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 1044932977064558604) (lf 2105473) (lf 2105473))) (node (node (lf 1499287) (lf 7527109337371195686940) (lf 1499287) (lf 1499287)) (node (lf 11806492703664705568800) (lf 123157785542714) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 97862910705714) (lf 7315726437) (lf 7315726437)) (node (lf 3522857) (lf 801722101559345172) (lf 3522857) (lf 3522857))) (node (node (lf 270363) (lf 864791188308672552) (lf 270363) (lf 270363)) (node (lf 8634058124478159274122) (lf 123159933681754) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 1044957722653294666) (lf 7584210991) (lf 7584210991)) (node (lf 3195219) (lf 972868784883204134) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4765048839) (lf 112163272949836) (lf 945857082320977976) (lf 4765048839)) (node (lf 1581201) (lf 1135002771931168814) (lf 1581201) (lf 1581201)) (node (lf 51132995510293) (lf 1135039062526099568) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 945830694041911304) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389073414974177288) (lf 963849490866536464) (lf 120952453726276) (lf 10035389073414974177288)) (node (lf 66524279119913) (lf 1008911881861595190) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890977997) (lf 1004411578487455764) (lf 123709890977997) (lf 123709890977997)) (node (lf 3195139) (lf 120952453562380) (lf 3195139) (lf 3195139))) (node (node (lf 12416360585) (lf 981894680399265820) (lf 12416360585) (lf 12416360585)) (node (lf 97926681115943859833552900) (lf 918839885153534016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 105015709368376) (lf 16577798375) (lf 16577798375)) (node (lf 3326259) (lf 891794094777925652) (lf 3326259) (lf 3326259))) (node (node (lf 1269903) (lf 105558753935400) (lf 1269903) (lf 1269903)) (node (lf 59928820162573) (lf 981896874993287244) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856913489) (lf 1004423677276291154) (lf 62129856913489) (lf 62129856913489)) (node (lf 3244381) (lf 1044926380263669798) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1188972292462395396) (lf 7526974222785304559632) (lf 1044936275599687736) (lf 1188972292462395396)) (node (lf 133602810945683) (lf 837768492375031860) (lf 133602810945683) (lf 133602810945683)) (node (lf 9076798002144061571270) (lf 990866691188293640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389501021) (lf 945830695786921992) (lf 8389501021) (lf 8389501021))) (node (node (lf 10403094675) (lf 864776894657396764) (lf 972888577434910794) (lf 10403094675)) (node (lf 137451705688242) (lf 1135007169977679926) (lf 137451705688242) (lf 137451705688242)) (node (lf 778331) (lf 860285396503117862) (lf 778331) (lf 778331)) (node (lf 3195149) (lf 111057922768908) (lf 3195149) (lf 3195149))) (node (node (lf 6107389979) (lf 963856087936303132) (lf 6107389979) (lf 6107389979)) (node (lf 8486466154191170060422) (lf 981890279936835648) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 122609103093828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408193) (lf 909808495837659156) (lf 3408193) (lf 3408193))) (node (node (lf 1581217) (lf 112158239719464) (lf 1581217) (lf 1581217)) (node (lf 100949364644899552838074382) (lf 1135019264605880396) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7718199347) (lf 127550597431391) (lf 7718199347) (lf 7718199347)) (node (lf 3244397) (lf 111055641018410) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 548869) (lf 3473785) (lf 945853783786094642) (lf 548869)) (node (lf 127005875298439) (lf 1135039055815114792) (lf 127005875298439) (lf 127005875298439)) (node (lf 63228026216531) (lf 123159664312404) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936099872574701620) (lf 747672307753074696) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 9887580933094851559428) (lf 810727105817378832) (lf 1044943972181000252) (lf 9887580933094851559428)) (node (lf 12416622741) (lf 927840484922605620) (lf 12416622741) (lf 12416622741)) (node (lf 104576584825608357357895706) (lf 14965833740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 91264834125836) (lf 2105583) (lf 2105583))) (node (node (lf 99516339626131) (lf 7896017197248293535772) (lf 99516339626131) (lf 99516339626131)) (node (lf 516143) (lf 1008918479199895610) (lf 516143) (lf 516143)) (node (lf 876611) (lf 14965833770) (lf 876611) (lf 876611)) (node (lf 3522845) (lf 828743699055067156) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280084) (lf 981880382318559272) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129206509478091) (lf 113263120416846) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722662989) (lf 990900776048754758) (lf 62129722662989) (lf 62129722662989)) (node (lf 3244363) (lf 801731997163995174) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 990889780731052082) (lf 4630585349)) (node (lf 1433647) (lf 109962840408110) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 9298140915524447191126) (lf 51132995625029) (lf 51132995625029)) (node (lf 8658034777) (lf 801715504489578504) (lf 8658034777) (lf 8658034777))) (node (node (lf 11745222795) (lf 927851484065415184) (lf 120953527566396) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 1080987067951743028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294605) (lf 127558314950668) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034801) (lf 909828284765110284) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159239) (lf 837755300651417628) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231119008) (lf 918844288031883328) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315693637) (lf 1044940128856637490) (lf 7315693637) (lf 7315693637)) (node (lf 3260715) (lf 7748434233061047418900) (lf 3260715) (lf 3260715))) (node (node (lf 221207) (lf 123157516566568) (lf 221207) (lf 221207)) (node (lf 44535388921869) (lf 131956429357168) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 122609640030288) (lf 16175194343) (lf 16175194343)) (node (lf 3359063) (lf 91264834371622) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 113255335444515) (lf 101162318004280) (lf 13355786375)) (node (lf 1466419) (lf 1135030263077634094) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 12818571332) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 74774038937608) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956873) (lf 79172890951696) (lf 990907372917112900) (lf 9731956873)) (node (lf 12953526455) (lf 109963377279030) (lf 12953526455) (lf 12953526455)) (node (lf 121510733389981) (lf 1004418175557320724) (lf 121510733389981) (lf 121510733389981)) (node (lf 3285391) (lf 111055641018380) (lf 3285391) (lf 3285391))) (node (node (lf 14563942537) (lf 1135017067730141212) (lf 14563942537) (lf 14563942537)) (node (lf 12027664488512300269574) (lf 1008919579114192960) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 14965833788) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 990873288056471572) (lf 3506487) (lf 3506487))) (node (node (lf 1564823) (lf 1135012667535654952) (lf 1564823) (lf 1564823)) (node (lf 59929625468941) (lf 1135019264605585484) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577312605488510992464) (lf 122609640243282) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3162467) (lf 101159096746026) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13490004103) (lf 783705503087001616) (lf 8560235107285029503032) (lf 13490004103)) (node (lf 1089971177462849682) (lf 900825490670485556) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9076798001593970114710) (lf 74774039224328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 990866692060708872) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161207443) (lf 123155771621404) (lf 115455969345616) (lf 14161207443)) (node (lf 35738222026781) (lf 900825491073138746) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 91265841004582) (lf 1827035) (lf 1827035)) (node (lf 3326221) (lf 127550328799244) (lf 3326221) (lf 3326221))) (node (node (lf 14698127515) (lf 85769960718364) (lf 14698127515) (lf 14698127515)) (node (lf 128106595147913) (lf 1135030264285593664) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 115455096930372) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522881) (lf 1044916484390387732) (lf 3522881) (lf 3522881))) (node (node (lf 319523) (lf 113257751363624) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 1080977167783460942) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 801715503818178568) (lf 16846315699) (lf 16846315699)) (node (lf 3285391) (lf 120952453627946) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 97863783120946) (lf 548875)) (node (lf 126456052375686) (lf 8855247898978539700270) (lf 126456052375686) (lf 126456052375686)) (node (lf 102158438020455122562727954) (lf 123159932780628) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147495) (lf 747672310303211528) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887797112474035109892) (lf 1008906381753237520) (lf 118753162035260) (lf 9887797112474035109892)) (node (lf 93696104730989123407855654) (lf 963869282075836468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 6375997452) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 4026875916) (lf 2056431) (lf 2056431))) (node (node (lf 810733704834072708) (lf 6863008536317934354460) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564847) (lf 9298086856935755857978) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 122609640030250) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 909808493555695636) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230805) (lf 837768490630152232) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206375243915) (lf 15034024020) (lf 129206375243915) (lf 129206375243915)) (node (lf 13429734148749317144652) (lf 108858899685446) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3457359) (lf 828753595465138214) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10000343173) (lf 107214464286772) (lf 972875383295377458) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 1135017068938100782) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 1080981566367072342) (lf 46734814781461) (lf 46734814781461)) (node (lf 66527500640313) (lf 828737102790721544) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13892968591) (lf 1080973871396290576) (lf 111056043720772) (lf 13892968591)) (node (lf 35737953558581) (lf 9298239976024551850036) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398229021) (lf 860278798225293332) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050849) (lf 1044936275599491084) (lf 17249050849) (lf 17249050849))) (node (node (lf 12416376981) (lf 864776895999770652) (lf 12416376981) (lf 12416376981)) (node (lf 680003) (lf 123158725656640) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 122607492759602) (lf 7986815079) (lf 7986815079)) (node (lf 3408175) (lf 828743699323617300) (lf 3408175) (lf 3408175))) (node (node (lf 516111) (lf 109963645501480) (lf 516111) (lf 516111)) (node (lf 59929625469003) (lf 1135039060915486832) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 122610311200848) (lf 16040943791) (lf 16040943791)) (node (lf 3211609) (lf 91266713419814) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355901063) (lf 131948912214051) (lf 972878680487919672) (lf 13355901063)) (node (lf 92487031319406406334308386) (lf 900819993112264756) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103366625961301253300994070) (lf 1004384089891045384) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846250171) (lf 990866690986770440) (lf 16846250171) (lf 16846250171))) (node (node (lf 1812111379) (lf 9298122862643030704144) (lf 1044953867785797700) (lf 1812111379)) (node (lf 33539064487979) (lf 1135017069474971702) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 1004423673115541524) (lf 139103322218653) (lf 139103322218653)) (node (lf 3350935) (lf 120952453627916) (lf 3350935) (lf 3350935))) (node (node (lf 972865490509791368) (lf 1008918477186629660) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 127007486189767) (lf 981890277923520576) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 115455096930364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473723) (lf 909808493555908628) (lf 3473723) (lf 3473723))) (node (node (lf 2214830097) (lf 119860189937704) (lf 2214830097) (lf 2214830097)) (node (lf 14765629642) (lf 963882478497087564) (lf 14765629642) (lf 14765629642)) (node (lf 16175194345) (lf 118760074477656) (lf 16175194345) (lf 16175194345)) (node (lf 3309923) (lf 1044936275599491114) (lf 3309923) (lf 3309923)))) (node (node (node (lf 900799099506311300) (lf 918813493921382416) (lf 8560280143281303289912) (lf 900799099506311300)) (node (lf 33538930286643) (lf 864790092555223092) (lf 33538930286643) (lf 33538930286643)) (node (lf 189121973370964) (lf 122605478772748) (lf 189121973370964) (lf 189121973370964)) (node (lf 16980590812) (lf 828743699054886924) (lf 16980590812) (lf 16980590812))) (node (node (lf 7748434236364146507923) (lf 6862972507520915324956) (lf 120953527566416) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 1008911882130030650) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890961569) (lf 1004421475300212774) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522833) (lf 990910671452045324) (lf 3522833) (lf 3522833))) (node (node (lf 14698111115) (lf 9298140883638609985564) (lf 14698111115) (lf 14698111115)) (node (lf 127556839325832) (lf 927853686846767180) (lf 127556839325832) (lf 127556839325832)) (node (lf 1925227) (lf 120952655151172) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 8560235087493820203028) (lf 3227973) (lf 3227973))) (node (node (lf 1876149) (lf 131948912214056) (lf 1876149) (lf 1876149)) (node (lf 62127843434573) (lf 963883578008715342) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121114709) (lf 74772159496200) (lf 8121114709) (lf 8121114709)) (node (lf 3457393) (lf 118753162035242) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 990889780730953778) (lf 1204357)) (node (lf 57727112241161) (lf 1008906383766503470) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361344659) (lf 131956428636244) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880279) (lf 828737101985300488) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 7527136352371890192400) (lf 972892974139195452) (lf 3154255887)) (node (lf 101717107957911) (lf 98964100251700) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 122609640030220) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 97860561813516) (lf 2023615) (lf 2023615))) (node (node (lf 5838921751) (lf 1008906382558543900) (lf 5838921751) (lf 5838921751)) (node (lf 11806208975238779568160) (lf 102262635135034) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 127556167467050) (lf 1892547) (lf 1892547)) (node (lf 3375401) (lf 990873288056324116) (lf 3375401) (lf 3375401))) (node (node (lf 990879889489084564) (lf 98961684070440) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8634058124478226456770) (lf 981902379933450326) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1957999) (lf 1004418179181199434) (lf 1957999) (lf 1957999)) (node (lf 3244369) (lf 8560118003799113007142) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617319431) (lf 123158187737123) (lf 101159633649720) (lf 2617319431)) (node (lf 1581231) (lf 981880382318870574) (lf 1581231) (lf 1581231)) (node (lf 5973385285) (lf 123159933026394) (lf 5973385285) (lf 5973385285)) (node (lf 8389615707) (lf 828737105475076104) (lf 8389615707) (lf 8389615707))) (node (node (lf 44531361898505) (lf 1008918476381323280) (lf 1044946171204288580) (lf 44531361898505)) (node (lf 66524816023607) (lf 9297996782744185028662) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 122605479100436) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248821441) (lf 111055640952844) (lf 17248821441) (lf 17248821441))) (node (node (lf 14564139159) (lf 9298023790048298139676) (lf 14564139159) (lf 14564139159)) (node (lf 11953940565911115702338) (lf 7600977398250670227520) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7986798663) (lf 122607895085112) (lf 7986798663) (lf 7986798663)) (node (lf 3162419) (lf 8117396136133673811988) (lf 3162419) (lf 3162419))) (node (node (lf 1319055) (lf 1080966172666970152) (lf 1319055) (lf 1319055)) (node (lf 59928820162629) (lf 8855365009061525962828) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855513644349823500462) (lf 14966161488) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440987) (lf 1044926379995037734) (lf 3440987) (lf 3440987)))) (node (node (node (lf 22541129293831) (lf 138546787287107) (lf 909828287046959160) (lf 22541129293831)) (node (lf 100617462112403) (lf 819754096281436212) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441748167) (lf 891787499385962504) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615725) (lf 990866690986868744) (lf 8389615725) (lf 8389615725))) (node (node (lf 5570224147) (lf 1135030261064368144) (lf 127550597431364) (lf 5570224147)) (node (lf 94905178124558541550665754) (lf 981884780365381686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 81371108728852) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293449) (lf 111056043720716) (lf 3293449) (lf 3293449))) (node (node (lf 972878685320413320) (lf 927827290783072284) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 127008023109831) (lf 1135012667535818816) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 12818677820) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277117) (lf 990873288056537108) (lf 3277117) (lf 3277117))) (node (node (lf 10805813393) (lf 138551887888424) (lf 10805813393) (lf 10805813393)) (node (lf 61028331806795) (lf 1080987069562355788) (lf 61028331806795) (lf 61028331806795)) (node (lf 942163) (lf 1044957723861254236) (lf 942163) (lf 942163)) (node (lf 3211625) (lf 120952453562410) (lf 3211625) (lf 3211625)))) (node (node (node (lf 5033517067) (lf 79172890591248) (lf 111055641018428) (lf 5033517067)) (node (lf 3557187605) (lf 123158725558324) (lf 3557187605) (lf 3557187605)) (node (lf 14564384969) (lf 14965620748) (lf 14564384969) (lf 14564384969)) (node (lf 1056863) (lf 81369229328396) (lf 1056863) (lf 1056863))) (node (node (lf 10182836931262867980292) (lf 783712105122873372) (lf 8560280157574954451026) (lf 10182836931262867980292)) (node (lf 68723570810909) (lf 918844287629230138) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 105014501408806) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277077) (lf 120953527566348) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 9298239962830412316700) (lf 15944730714125) (lf 15944730714125)) (node (lf 50033081294923) (lf 123158994157644) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 127558314950724) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 972858890620960788) (lf 3162439) (lf 3162439))) (node (node (lf 30239321546759) (lf 1080981565829988392) (lf 30239321546759) (lf 30239321546759)) (node (lf 1513271052884099148) (lf 9298140911126400680014) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 8389599285) (lf 666607514460258312) (lf 8389599285) (lf 8389599285)) (node (lf 3178869) (lf 118754504278058) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 97861098766386) (lf 90117)) (node (lf 88859811120682653817520134) (lf 15033368616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033618231379) (lf 9298239990318203011150) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172049240116) (lf 8117233999950018412552) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 15944059559947) (lf 783705508053106704) (lf 127550328700988) (lf 15944059559947)) (node (lf 12416622771) (lf 1008918478797242420) (lf 12416622771) (lf 12416622771)) (node (lf 67626206978123) (lf 14965768204) (lf 67626206978123) (lf 67626206978123)) (node (lf 115457138689183988937637950) (lf 828753594659684364) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981059645553156100) (lf 7527082315773431414812) (lf 1044956067077619804) (lf 10182981059645553156100)) (node (lf 532543) (lf 109963646009402) (lf 532543) (lf 532543)) (node (lf 876647) (lf 14965768234) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 7748380189865518874644) (lf 3391773) (lf 3391773))) (node (node (lf 51131384569877) (lf 927837185984806952) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291179273090748661770) (lf 963883583377424462) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 137454927306954) (lf 945864779774967878) (lf 137454927306954) (lf 137454927306954)) (node (lf 3342663) (lf 91263491981350) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 3441023) (lf 909824988512075826) (lf 1089541)) (node (lf 1333122668064743432) (lf 864786791604420654) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 8929206034056095482002) (lf 138546787582036) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1112522164304265398) (lf 1044909887320309768) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9731956871) (lf 864770301345923088) (lf 1044953867785797692) (lf 9731956871)) (node (lf 135801968418983) (lf 1008926175378751540) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 120952655151116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 97863783038988) (lf 8658067577) (lf 8658067577))) (node (node (lf 1761431) (lf 837755298235498524) (lf 1761431) (lf 1761431)) (node (lf 12953526433) (lf 1135030263882940474) (lf 12953526433) (lf 12953526433)) (node (lf 860261) (lf 105015306387506) (lf 860261) (lf 860261)) (node (lf 3162411) (lf 801722102096216084) (lf 3162411) (lf 3162411))) (node (node (lf 270359) (lf 109963377033256) (lf 270359) (lf 270359)) (node (lf 1679437) (lf 1080983770759037018) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 111057922941002) (lf 7449927759) (lf 7449927759)) (node (lf 3277139) (lf 990883183661121574) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9597689991) (lf 123158994116684) (lf 972878680487854136) (lf 9597689991)) (node (lf 1974465) (lf 1008926174976098350) (lf 1974465) (lf 1974465)) (node (lf 6241820693) (lf 138553498501240) (lf 6241820693) (lf 6241820693)) (node (lf 16980599027) (lf 972852292208787464) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389081661512728588) (lf 981863889644453904) (lf 127550328799300) (lf 10035389081661512728588)) (node (lf 66524816023593) (lf 864791192066850870) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218715) (lf 1004413777510744084) (lf 139103322218715) (lf 139103322218715)) (node (lf 3219847) (lf 127550328635404) (lf 3219847) (lf 3219847))) (node (node (lf 14563844233) (lf 123158725361692) (lf 14563844233) (lf 14563844233)) (node (lf 1630279) (lf 9298077853035035983936) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 122607895412792) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 909808493555843092) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 123158187737128) (lf 1564827) (lf 1564827)) (node (lf 59929625468997) (lf 123158993207372) (lf 59929625468997) (lf 59929625468997)) (node (lf 70926084186217) (lf 1044950569250971730) (lf 70926084186217) (lf 70926084186217)) (node (lf 3277149) (lf 97860561813546) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1188972292932182022) (lf 702640712344371216) (lf 101162318168120) (lf 1188972292932182022)) (node (lf 133602945163411) (lf 1008908583192444980) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191327264458147414166) (lf 1044909887320743944) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389500989) (lf 8560262102494514708488) (lf 8389500989) (lf 8389500989))) (node (node (lf 12013707411) (lf 109961632088092) (lf 990902975944425546) (lf 12013707411)) (node (lf 1126004372998078618) (lf 1008926175512969270) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778327) (lf 860288695038050342) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 115454224498700) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 981870486714220572) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489704943750) (lf 9298140903429819285568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 6375997508) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440961) (lf 945837291111841812) (lf 3440961) (lf 3440961))) (node (node (lf 1843361) (lf 1135019264605519912) (lf 1843361) (lf 1843361)) (node (lf 131405532717255) (lf 963883575726997582) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 127558314983528) (lf 16577880275) (lf 16577880275)) (node (lf 3260781) (lf 5369266218) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 90119) (lf 3506553) (lf 972875381952970802) (lf 90119)) (node (lf 100067236438150) (lf 138546787581992) (lf 100067236438150) (lf 100067236438150)) (node (lf 50033618214931) (lf 1080981565829988436) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103171109584948) (lf 6567788562548890320904) (lf 13724936103171109584948) (lf 13724936103171109584948))) (node (node (lf 81000833945388945089052676) (lf 9297969740255699828752) (lf 990902974870536252) (lf 81000833945388945089052676)) (node (lf 101167217918100) (lf 1008919578308886580) (lf 101167217918100) (lf 101167217918100)) (node (lf 121510733439179) (lf 108858027065356) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 1044926379994693644) (lf 2105567) (lf 2105567))) (node (node (lf 10537312389) (lf 1008905283046899740) (lf 10537312389) (lf 10537312389)) (node (lf 1581247) (lf 8855355991966666555450) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 122609103093802) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 81367887331348) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280076) (lf 123156979630120) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113813212455051) (lf 1135020369217814606) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 1004423676470984774) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293515) (lf 8560090982201348735014) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 864770297587589136) (lf 97863783284786) (lf 1409392645)) (node (lf 25841409253391) (lf 123158725509166) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241820755) (lf 1080987070233444438) (lf 6241820755) (lf 6241820755)) (node (lf 8121032793) (lf 801715505026449416) (lf 8121032793) (lf 8121032793))) (node (node (lf 13892706443) (lf 109960827142160) (lf 127550597431356) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 123157382889524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 12818677772) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 101160438923276) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 9297996768450533867548) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 109964048367680) (lf 565315) (lf 565315)) (node (lf 827461) (lf 1044957721042681906) (lf 827461) (lf 827461)) (node (lf 3309867) (lf 7969795161945964691476) (lf 3309867) (lf 3309867))) (node (node (lf 221199) (lf 1080963973643681832) (lf 221199) (lf 221199)) (node (lf 51132458688581) (lf 15034024056) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 122610042732624) (lf 16175194319) (lf 16175194319)) (node (lf 3408215) (lf 945847186716393510) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208351879) (lf 123159128334414) (lf 909828284765208632) (lf 11208351879)) (node (lf 32439284441139) (lf 1080959576134516782) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587159) (lf 120959097626716) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315739) (lf 909801896486141960) (lf 16846315739) (lf 16846315739))) (node (node (lf 87970662170760) (lf 1134986279256752144) (lf 1044950569250865220) (lf 87970662170760)) (node (lf 12953526453) (lf 123158725574710) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766813) (lf 972882532805312532) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293443) (lf 5369266188) (lf 3293443) (lf 3293443))) (node (node (lf 14564139169) (lf 7600977378459460927516) (lf 14564139169) (lf 14564139169)) (node (lf 12027736546106338197510) (lf 927847084408291392) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 122609103093820) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 1044916484390223892) (lf 3359035) (lf 3359035))) (node (node (lf 1564815) (lf 112163608428584) (lf 1564815) (lf 1564815)) (node (lf 14765629642) (lf 8043744298613848326220) (lf 14765629642) (lf 14765629642)) (node (lf 13577380161132323242064) (lf 990910671653404760) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3195235) (lf 101159633616938) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9731907717) (lf 819734300642836496) (lf 8117540271112959230008) (lf 9731907717)) (node (lf 1089973376486105234) (lf 7527136372163099492404) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1777753) (lf 122604674187272) (lf 1777753) (lf 1777753)) (node (lf 140754468946140) (lf 1044909887589253128) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12013756563) (lf 1080949679992406044) (lf 1044953867785797712) (lf 12013756563)) (node (lf 68723839311931) (lf 7527136375461634375738) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 122606687125542) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 7248412684) (lf 3375377) (lf 3375377))) (node (node (lf 12550627475) (lf 1134992876326518812) (lf 12550627475) (lf 12550627475)) (node (lf 128107668906121) (lf 1080969471739166784) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541542600) (lf 122609640030276) (lf 128108541542600) (lf 128108541542600)) (node (lf 3547567) (lf 81371108868116) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 1135020364117164072) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 113257751412814) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 828737101985054728) (lf 16309182643) (lf 16309182643)) (node (lf 3375473) (lf 127550328700970) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 909824986230325298) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 810743598491795502) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102158438020456222074355730) (lf 1080983764853276756) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 8117315064743311228936) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797112474236461060) (lf 819734305072136208) (lf 120952453726268) (lf 9887797112474236461060)) (node (lf 93696104730989123407855638) (lf 981883680853753908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 14965932044) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056415) (lf 4563746828) (lf 2056415) (lf 2056415))) (node (node (lf 1237015) (lf 7084369465202851627036) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 981886979388637242) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 118760074313770) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 81369229508628) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682645) (lf 864790088797028392) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314800843) (lf 131954818023508) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408012) (lf 122608834936902) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3490127) (lf 828753596270444582) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122437) (lf 1135006070465789987) (lf 8560280139982768406578) (lf 1122437)) (node (lf 11745419407) (lf 1008918478394589230) (lf 11745419407) (lf 11745419407)) (node (lf 5704933397) (lf 9298239994716249522262) (lf 5704933397) (lf 5704933397)) (node (lf 113643749955258445145505848) (lf 828737103596027912) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7600842263877932630150) (lf 109960827437072) (lf 945866977925742660) (lf 7600842263877932630150)) (node (lf 31339772813353) (lf 1135006070466347060) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 1004393986301149204) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050817) (lf 101162317971468) (lf 17249050817) (lf 17249050817))) (node (node (lf 14563860629) (lf 1008911880116764700) (lf 14563860629) (lf 14563860629)) (node (lf 1630403) (lf 1080973874617516096) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 105015708975160) (lf 7047274567) (lf 7047274567)) (node (lf 3440943) (lf 828743699860488212) (lf 3440943) (lf 3440943))) (node (node (lf 86441664369572614215221262) (lf 918836583665713192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132458688525) (lf 138551887888504) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 127550328922192) (lf 16040911055) (lf 16040911055)) (node (lf 3277145) (lf 891803991053746214) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13356032135) (lf 131948912214083) (lf 990893079265837112) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 819754093865517108) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 860288693024784392) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846119099) (lf 1044909887320522760) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 1008926172962832400) (lf 118754504278084) (lf 3422724115)) (node (lf 33539064487963) (lf 918834385179476022) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103053652125) (lf 1044940126843371540) (lf 139103053652125) (lf 139103053652125)) (node (lf 3178761) (lf 127550328700940) (lf 3178761) (lf 3178761))) (node (node (lf 972878685320429716) (lf 8855355975473992138780) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 113812943986823) (lf 123158187900992) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 118760074313788) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 81369229721620) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 15034023976) (lf 4362346525) (lf 4362346525)) (node (lf 1802445) (lf 9298122895628379537484) (lf 1802445) (lf 1802445)) (node (lf 17248952553) (lf 118754504335448) (lf 17248952553) (lf 17248952553)) (node (lf 3342691) (lf 4563894314) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1138699) (lf 79170474672144) (lf 990893080339775544) (lf 1138699)) (node (lf 3825639475) (lf 9298023803242437673012) (lf 3825639475) (lf 3825639475)) (node (lf 189124053770324) (lf 105014500835340) (lf 189124053770324) (lf 189124053770324)) (node (lf 17181941980) (lf 81367887151116) (lf 17181941980) (lf 17181941980))) (node (node (lf 1220629) (lf 900815593455075356) (lf 127550597431376) (lf 1220629)) (node (lf 35738221977629) (lf 8855301948771138011194) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564942040) (lf 1004423674323501094) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178773) (lf 1044953867785797644) (lf 3178773) (lf 3178773))) (node (node (lf 14698373275) (lf 1080987066341130268) (lf 14698373275) (lf 14698373275)) (node (lf 1044953874296258696) (lf 112163608494156) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976939) (lf 122610311200836) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 945837292856688660) (lf 3260741) (lf 3260741))) (node (node (lf 15302295684) (lf 8053751848) (lf 15302295684) (lf 15302295684)) (node (lf 44535523155985) (lf 9298122896727891165262) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389550133) (lf 990866690986311688) (lf 8389550133) (lf 8389550133)) (node (lf 3482023) (lf 127550328799274) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1044932977064706098) (lf 1138823)) (node (lf 57728185999369) (lf 7084387489496965791790) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089990970954113218) (lf 15033368660) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880247) (lf 74770817564680) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 7600923328666862616592) (lf 990907372917112892) (lf 5301739535)) (node (lf 135802102669491) (lf 1135006070466052148) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 118760074313740) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958111) (lf 97861098684428) (lf 1958111) (lf 1958111))) (node (node (lf 10256777044238822162438) (lf 9297978754052024352796) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11806492703664705601592) (lf 1135009369000935482) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 127558314950698) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 1044916484390076436) (lf 3424553) (lf 3424553))) (node (node (lf 120957017759898) (lf 123157382332456) (lf 120957017759898) (lf 120957017759898)) (node (lf 8043708269824413548682) (lf 123159665246294) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211051) (lf 1004421477716131914) (lf 7584211051) (lf 7584211051)) (node (lf 3293521) (lf 828753598149492774) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4764803079) (lf 123158187761728) (lf 891813885987225656) (lf 4764803079)) (node (lf 1433745) (lf 123156979941422) (lf 1433745) (lf 1433745)) (node (lf 48933972254741) (lf 1135030266030424154) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615675) (lf 74771354583048) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143082815497) (lf 8855355968876922372112) (lf 111057922768964) (lf 18143082815497)) (node (lf 66524279136297) (lf 900825490804703286) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718491165) (lf 105013293121556) (lf 68725718491165) (lf 68725718491165)) (node (lf 1157563658807279808) (lf 5369200652) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10805747849) (lf 918844285615964188) (lf 10805747849) (lf 10805747849)) (node (lf 11953868503918561476612) (lf 918839882737614912) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6912794663) (lf 105015709139000) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 8560117993903508357140) (lf 3227955) (lf 3227955))) (node (node (lf 1564833) (lf 1135009369000722472) (lf 1564833) (lf 1564833)) (node (lf 44535388872717) (lf 927853681478058060) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 972892981051457618) (lf 1974385) (lf 1974385)) (node (lf 3473755) (lf 91266713518118) (lf 3473755) (lf 3473755)))) (node (node (node (lf 22541129293829) (lf 6641530507245635469328) (lf 945857082321141816) (lf 22541129293829)) (node (lf 133602945179827) (lf 9297978767246163886132) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415315) (lf 945830694914506760) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615677) (lf 1044909887320621064) (lf 8389615677) (lf 8389615677))) (node (node (lf 3422773267) (lf 783712100156768284) (lf 1044943972181082182) (lf 3422773267)) (node (lf 94905178124558541550600218) (lf 123157516812342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763637916) (lf 81371108990996) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3326217) (lf 972888576092618764) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 1008919576698273820) (lf 1269787) (lf 1269787)) (node (lf 8486466157489772093634) (lf 1008923977160769600) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860044900) (lf 108858027065412) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326269) (lf 1044916484390289428) (lf 3326269) (lf 3326269))) (node (node (lf 12953329821) (lf 927853678659469352) (lf 12953329821) (lf 12953329821)) (node (lf 61028331806791) (lf 123158993502284) (lf 61028331806791) (lf 61028331806791)) (node (lf 942131) (lf 120953527591004) (lf 942131) (lf 942131)) (node (lf 3309929) (lf 127550328635434) (lf 3309929) (lf 3309929)))) (node (node (node (lf 80396297311661228071944203) (lf 1134986279256391696) (lf 5369266236) (lf 80396297311661228071944203)) (node (lf 33538930286613) (lf 1080973873812209716) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101272265) (lf 105015306240012) (lf 15101272265) (lf 15101272265)) (node (lf 1007727) (lf 945837291111350284) (lf 1007727) (lf 1007727))) (node (node (lf 10182981046450943836164) (lf 9297942725255005323292) (lf 1044950569519480914) (lf 10182981046450943836164)) (node (lf 11658630518499585720348) (lf 927851486883987514) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1153045214564909216) (lf 122606687453222) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293461) (lf 127550597431308) (lf 3293461) (lf 3293461))) (node (node (lf 18143888187405) (lf 1134992876326813724) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829979639883) (lf 1080976074177642572) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960523) (lf 12818677828) (lf 7449960523) (lf 7449960523)) (node (lf 3211591) (lf 8560280123490093989908) (lf 3211591) (lf 3211591))) (node (node (lf 56628540153895) (lf 123159932780584) (lf 56628540153895) (lf 56628540153895)) (node (lf 1513254010252525584) (lf 1080987069696573518) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121000021) (lf 6567707497755597504520) (lf 8121000021) (lf 8121000021)) (node (lf 3228021) (lf 828760191998033970) (lf 3228021) (lf 3228021)))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 891810587452342322) (lf 155653)) (node (lf 100617059360903) (lf 138553498501160) (lf 100617059360903) (lf 100617059360903)) (node (lf 63227757764691) (lf 1135020364117508174) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936103172049109044) (lf 8559955857719852957704) (lf 13724936103172049109044) (lf 13724936103172049109044))) (node (node (lf 15944059559941) (lf 810727103401459728) (lf 7248314428) (lf 15944059559941)) (node (lf 101716973740181) (lf 918833288083767348) (lf 101716973740181) (lf 101716973740181)) (node (lf 104575551798932480008470554) (lf 12818350092) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105595) (lf 91263491948556) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 7600869292068403839004) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 1135017069743407162) (lf 516155) (lf 516155)) (node (lf 942183) (lf 12818350122) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 7969741118750436147220) (lf 3440925) (lf 3440925))) (node (node (lf 51131384569869) (lf 95663149137960) (lf 51131384569869) (lf 51131384569869)) (node (lf 99740291233316286277107722) (lf 123159128375374) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930667) (lf 1004418178912763974) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162443) (lf 1044926379994726438) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 3473791) (lf 945853783786258482) (lf 872488965)) (node (lf 10994736874783047434250) (lf 1008911881324724270) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48933972369477) (lf 1008926177660452950) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147497) (lf 74774038790152) (lf 8121147497) (lf 8121147497))) (node (node (lf 11745239183) (lf 9298023783451228373008) (lf 118754504278076) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 981883682867068980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 122610311200780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 101159096745996) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159251) (lf 1008908581581832220) (lf 12282159251) (lf 12282159251)) (node (lf 17248559289) (lf 9298239979323086733370) (lf 17248559289) (lf 17248559289)) (node (lf 7047258181) (lf 97862910869554) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 7453286327881157722132) (lf 3195179) (lf 3195179))) (node (node (lf 270351) (lf 918834384642424872) (lf 270351) (lf 270351)) (node (lf 44535388921925) (lf 119860190183514) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 122609103372362) (lf 7449731119) (lf 7449731119)) (node (lf 3293523) (lf 1044926379994873894) (lf 3293523) (lf 3293523)))) (node (node (node (lf 10134560903) (lf 112163273244748) (lf 990893079265771576) (lf 10134560903)) (node (lf 1974417) (lf 1080987067549089838) (lf 1974417) (lf 1974417)) (node (lf 5704818709) (lf 1135039055815180400) (lf 5704818709) (lf 5704818709)) (node (lf 16980599019) (lf 990866690986704904) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389081661512728584) (lf 123154966675472) (lf 7248412740) (lf 10035389081661512728584)) (node (lf 106115288719541) (lf 9298023804341949300790) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890977949) (lf 122605479264276) (lf 123709890977949) (lf 123709890977949)) (node (lf 3227907) (lf 7248248844) (lf 3227907) (lf 3227907))) (node (node (lf 14564139157) (lf 1080973872201596956) (lf 14564139157) (lf 14564139157)) (node (lf 56630687948871) (lf 927847081992372288) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257831) (lf 12818350140) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 81369229656084) (lf 3424567) (lf 3424567))) (node (node (lf 1826971) (lf 1080969471201902632) (lf 1826971) (lf 1826971)) (node (lf 51132458639373) (lf 1080976068271833164) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722695761) (lf 1044957723190165586) (lf 62129722695761) (lf 62129722695761)) (node (lf 3318163) (lf 97861098684458) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188972292932182020) (lf 1008892088101863440) (lf 7969939296925250109496) (lf 1188972292932182020)) (node (lf 837769598330101906) (lf 837768494790950964) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9076798002144061571222) (lf 1044957718224109576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389369917) (lf 972852293551194120) (lf 8389369917) (lf 8389369917))) (node (node (lf 14161191059) (lf 918820090991149084) (lf 1044946171472969802) (lf 14161191059)) (node (lf 137451705688218) (lf 123157517107254) (lf 137451705688218) (lf 137451705688218)) (node (lf 778319) (lf 105014501015590) (lf 778319) (lf 778319)) (node (lf 3260685) (lf 118753162035212) (lf 3260685) (lf 3260685))) (node (node (lf 10537361547) (lf 123155771981852) (lf 10537361547) (lf 10537361547)) (node (lf 128107668906183) (lf 1080987068757049408) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 14965932100) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473729) (lf 972858889278717972) (lf 3473729) (lf 3473729))) (node (node (lf 15100813457) (lf 113255335444520) (lf 15100813457) (lf 15100813457)) (node (lf 113813078204559) (lf 981897974504915022) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 666607512983797768) (lf 16577880243) (lf 16577880243)) (node (lf 3309933) (lf 115454224400426) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 155655) (lf 3539321) (lf 990889780730888242) (lf 155655)) (node (lf 126456052433063) (lf 810743596075876398) (lf 126456052433063) (lf 126456052433063)) (node (lf 102158438020456222141603906) (lf 117655797940308) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 6789149491433807593480) (lf 2023543) (lf 2023543))) (node (node (lf 9887797105876965343236) (lf 7084369458605781860368) (lf 1044946171204288572) (lf 9887797105876965343236)) (node (lf 1499191) (lf 927840487338524724) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 122608834625548) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 91266713174028) (lf 2105535) (lf 2105535))) (node (node (lf 12147990677) (lf 810733702887145500) (lf 12147990677) (lf 12147990677)) (node (lf 1564859) (lf 918836586618650682) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 6375997482) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 81368424202260) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663780156267462668) (lf 1135002771930857512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 129207314784459) (lf 117661166649428) (lf 129207314784459) (lf 129207314784459)) (node (lf 110016824881924623630630988) (lf 1044943972181205062) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359055) (lf 801732000385220646) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 864770297789153296) (lf 7969939293626715226162) (lf 4630618117)) (node (lf 61026049810471) (lf 1080973873409556526) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995624981) (lf 123159664590934) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121032761) (lf 801715507710803976) (lf 8121032761) (lf 8121032761))) (node (node (lf 11745222791) (lf 981894679593959440) (lf 108857020432452) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 1135030263480287284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 7248535564) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969217) (lf 972878680487821324) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429905047) (lf 900825489059872796) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 963880284305670208) (lf 581699) (lf 581699)) (node (lf 1908965) (lf 97863783145522) (lf 1908965) (lf 1908965)) (node (lf 3326251) (lf 8560090972305744085012) (lf 3326251) (lf 3326251))) (node (node (lf 778267) (lf 100063611633704) (lf 778267) (lf 778267)) (node (lf 59928551710789) (lf 138553499123836) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194287) (lf 120959097602128) (lf 16175194287) (lf 16175194287)) (node (lf 3424599) (lf 972868784883269670) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 117653516222499) (lf 101160439021624) (lf 13355835527)) (node (lf 63225878470707) (lf 1135002771931463726) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426915254343) (lf 127556167467103) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315707) (lf 74772159954952) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 1008923973939544080) (lf 115455969345604) (lf 1204243)) (node (lf 105565532897460) (lf 1080973873946427446) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103322218701) (lf 1004421474092253204) (lf 139103322218701) (lf 139103322218701)) (node (lf 3318163) (lf 115454224400396) (lf 3318163) (lf 3318163))) (node (node (lf 14564139145) (lf 918820091528314908) (lf 14564139145) (lf 14564139145)) (node (lf 12027736550504384708614) (lf 9298086860234290741312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 12818448444) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 81371108704276) (lf 3391803) (lf 3391803))) (node (node (lf 1826959) (lf 113263120072744) (lf 1826959) (lf 1826959)) (node (lf 1679562) (lf 1008923977966075980) (lf 1679562) (lf 1679562)) (node (lf 13577380161132323209296) (lf 1004423677678944344) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3228003) (lf 101160438923306) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13490004101) (lf 864770297587630096) (lf 8560262128882793775160) (lf 13490004101)) (node (lf 1089973376620322962) (lf 864790090139303988) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66526426882133) (lf 105013292728332) (lf 66526426882133) (lf 66526426882133)) (node (lf 17181942010) (lf 81366679191564) (lf 17181942010) (lf 17181942010))) (node (node (lf 14161240211) (lf 85769960357916) (lf 118754504278096) (lf 14161240211)) (node (lf 33539064504349) (lf 7600923351756606799930) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 1004413778718703654) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 972892974139195404) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 1008923974744850460) (lf 14698111123) (lf 14698111123)) (node (lf 127557845983430) (lf 9298239982621621616704) (lf 127557845983430) (lf 127557845983430)) (node (lf 131957033582792) (lf 118753631862852) (lf 131957033582792) (lf 131957033582792)) (node (lf 3178821) (lf 7969939277134040809492) (lf 3178821) (lf 3178821))) (node (node (lf 417827) (lf 117653516222504) (lf 417827) (lf 417827)) (node (lf 1071978770998018190) (lf 1135020364117213262) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1126035163082014898) (lf 74770817318920) (lf 1126035163082014898) (lf 1126035163082014898)) (node (lf 3408241) (lf 7248314410) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 97861904138290) (lf 1106053)) (node (lf 31338833174537) (lf 9297969756748374245422) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361377491) (lf 119854821228628) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 747672312182259720) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171471) (lf 7084387473004291375120) (lf 127550328799292) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 123157382594612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139035) (lf 115461539381260) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056383) (lf 5369053196) (lf 2056383) (lf 2056383))) (node (node (lf 5838659603) (lf 900819991501651996) (lf 5838659603) (lf 5838659603)) (node (lf 35738222010401) (lf 123157785247802) (lf 35738222010401) (lf 35738222010401)) (node (lf 1925351) (lf 122610042732586) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 945837291111530516) (lf 3309863) (lf 3309863))) (node (node (lf 87971467575444) (lf 109963242799144) (lf 87971467575444) (lf 87971467575444)) (node (lf 120410416439435) (lf 13422755924) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788191944845590604) (lf 111057050402890) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3178833) (lf 7969822193439333613606) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1220741) (lf 105558753935395) (lf 990889781804892210) (lf 1220741)) (node (lf 16040452263) (lf 927837186387722286) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 1135024762164019286) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056315) (lf 7969822176946659196936) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 1135017066924834832) (lf 972888576092618820) (lf 1187857)) (node (lf 66524279136309) (lf 7084387493895012302902) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556749) (lf 122605478952980) (lf 68725718556749) (lf 68725718556749)) (node (lf 17248952545) (lf 4563894284) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416376969) (lf 8855301932278463594524) (lf 12416376969) (lf 12416376969)) (node (lf 1663171) (lf 109964048662592) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 105015709040696) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 828743700665794580) (lf 3457327) (lf 3457327))) (node (node (lf 1319067) (lf 102260219002920) (lf 1319067) (lf 1319067)) (node (lf 59928551710733) (lf 927853679062138956) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 127558314950736) (lf 16040911023) (lf 16040911023)) (node (lf 3359067) (lf 891803992932794406) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7305658333200028598407) (lf 8053751843) (lf 1044936275599589432) (lf 7305658333200028598407)) (node (lf 92487031319405306755432466) (lf 1008906384169156660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215052822) (lf 74771019038728) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298289549712696230074) (lf 74774039003144) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 1080987065535823888) (lf 1044956066809086020) (lf 5570207763)) (node (lf 67624059232307) (lf 1008918478931460150) (lf 67624059232307) (lf 67624059232307)) (node (lf 1135030266232520908) (lf 1044916484390510612) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211529) (lf 7248314380) (lf 3211529) (lf 3211529))) (node (node (lf 972878684649324680) (lf 918820093944234012) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 127008023060679) (lf 1080969471202066496) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 127556167467068) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522875) (lf 945837291111743508) (lf 3522875) (lf 3522875))) (node (node (lf 4362346513) (lf 131954818023464) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 1008926176989364300) (lf 1695823) (lf 1695823)) (node (lf 140753663541480) (lf 122610042896472) (lf 140753663541480) (lf 140753663541480)) (node (lf 3424615) (lf 111055640952874) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2885787659) (lf 123154966315024) (lf 1044936275868319800) (lf 2885787659)) (node (lf 33538661834773) (lf 918844287226576948) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709622509769) (lf 122606686879756) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056891) (lf 81368424022028) (lf 1056891) (lf 1056891))) (node (node (lf 46731190509573) (lf 783712102706954268) (lf 8117540285406610391122) (lf 46731190509573)) (node (lf 68723839311925) (lf 864793391090106426) (lf 68723839311925) (lf 68723839311925)) (node (lf 1013431976714764448) (lf 1044940128051331110) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195157) (lf 118754504278028) (lf 3195157) (lf 3195157))) (node (node (lf 8043618171440365453450) (lf 123155772276764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127557845983368) (lf 963882483865796684) (lf 127557845983368) (lf 127557845983368)) (node (lf 8255283307) (lf 127550328700991) (lf 8255283307) (lf 8255283307)) (node (lf 3293509) (lf 8117540251321749930004) (lf 3293509) (lf 3293509))) (node (node (lf 1368103) (lf 138546787287080) (lf 1368103) (lf 1368103)) (node (lf 62127843434513) (lf 1008926177123582030) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389599333) (lf 1044909887320064008) (lf 8389599333) (lf 8389599333)) (node (lf 3506545) (lf 7248412714) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 97863783186482) (lf 1204359)) (node (lf 1333096278779019272) (lf 1008908582789791790) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 981902380672499858) (lf 138553498501204) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 74771354435592) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723147) (lf 864770298930003984) (lf 1044950569250865212) (lf 5301723147)) (node (lf 101717107859607) (lf 1008923976355463220) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 118753631862796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 891810587452260364) (lf 1958079) (lf 1958079))) (node (node (lf 1237139) (lf 7084387479601361141788) (lf 1237139) (lf 1237139)) (node (lf 96718788228421268288241696) (lf 1008923976758116410) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1089999768121016514) (lf 14966161450) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3457321) (lf 81371108556820) (lf 3457321) (lf 3457321))) (node (node (lf 120956816408724) (lf 98964099989544) (lf 120956816408724) (lf 120956816408724)) (node (lf 8634004080183119200394) (lf 117661166927958) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211047) (lf 1004423676739420234) (lf 7584211047) (lf 7584211047)) (node (lf 3342673) (lf 91264028999718) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2617434119) (lf 112163609403468) (lf 909828284765143096) (lf 2617434119)) (node (lf 1974447) (lf 1080959575597416494) (lf 1974447) (lf 1974447)) (node (lf 5973385237) (lf 1080983765390327898) (lf 5973385237) (lf 5973385237)) (node (lf 8255332443) (lf 891787497708158984) (lf 8255332443) (lf 8255332443))) (node (node (lf 44531361882121) (lf 927820693713305616) (lf 115454224498756) (lf 44531361882121)) (node (lf 35737953542185) (lf 7527136373262611120182) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839492372788973043788) (lf 81370236354580) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3162371) (lf 115454224334860) (lf 3162371) (lf 3162371))) (node (node (lf 12416458901) (lf 927851484870721564) (lf 12416458901) (lf 12416458901)) (node (lf 11953940561512599404548) (lf 1008918479602548800) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118569510) (lf 1004421476508172344) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3277107) (lf 828743702544842772) (lf 3277107) (lf 3277107))) (node (node (lf 1826977) (lf 109964048203816) (lf 1826977) (lf 1826977)) (node (lf 59929625501773) (lf 9298086866831360507980) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129856946281) (lf 972892974609006674) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490139) (lf 972868786225610790) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188959098322862084) (lf 7084252365015470014480) (lf 972878680488017976) (lf 1188959098322862084)) (node (lf 102816485367955) (lf 7084387492795500675124) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748119) (lf 1004418174752014344) (lf 119311441748119) (lf 119311441748119)) (node (lf 8658067565) (lf 74774039101448) (lf 8658067565) (lf 8658067565))) (node (node (lf 5570453523) (lf 810733698323644444) (lf 1044946171204337738) (lf 5570453523)) (node (lf 138001260109979) (lf 1080963973643927606) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232406172) (lf 122605479493652) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3391755) (lf 990902974870536204) (lf 3391755) (lf 3391755))) (node (node (lf 3959660571) (lf 927827293198991388) (lf 3959660571) (lf 3959660571)) (node (lf 7896134315035445444742) (lf 9298122889031309770816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282160193960349040680) (lf 122608834625604) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 81371108769812) (lf 3350935) (lf 3350935))) (node (node (lf 15100813469) (lf 112155823800360) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929465358) (lf 1135030265090900044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896947) (lf 122610311331932) (lf 7986896947) (lf 7986896947)) (node (lf 3178861) (lf 7248248874) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13624270987) (lf 900815592649768976) (lf 115454224400444) (lf 13624270987)) (node (lf 4094107701) (lf 109963243356212) (lf 4094107701) (lf 4094107701)) (node (lf 123159866687688) (lf 105015708942348) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007711) (lf 972858889278226444) (lf 1007711) (lf 1007711))) (node (node (lf 10182981059645553156114) (lf 6862999529118679597084) (lf 8560280160873489334360) (lf 10182981059645553156114)) (node (lf 11658900736126696767540) (lf 981894682412531770) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 843877) (lf 105015708942378) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 6567788569145960087572) (lf 3326229) (lf 3326229))) (node (node (lf 33537319477269) (lf 837765192095219752) (lf 33537319477269) (lf 33537319477269)) (node (lf 50033081278475) (lf 112163608789068) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 7248535620) (lf 7181262891) (lf 7181262891)) (node (lf 3227975) (lf 990873289130475540) (lf 3227975) (lf 3227975))) (node (node (lf 56628003266567) (lf 1080983764853276712) (lf 56628003266567) (lf 56628003266567)) (node (lf 12396716465226540220432) (lf 123159127720014) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8120868917) (lf 666607515668217864) (lf 8120868917) (lf 8120868917)) (node (lf 3277173) (lf 828760192534904882) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 97861904072754) (lf 286725)) (node (lf 127005875364007) (lf 131949449314344) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834460741651) (lf 981902372551442516) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724918085474065219636) (lf 666607518889443336) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 42333143965709) (lf 1008905282241593360) (lf 990900775847247932) (lf 42333143965709)) (node (lf 12148170901) (lf 9298077846437966217268) (lf 12148170901) (lf 12148170901)) (node (lf 104576584825608357357961242) (lf 6375899148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 91264028819468) (lf 2105591) (lf 2105591))) (node (node (lf 12147925139) (lf 810733700471226396) (lf 12147925139) (lf 12147925139)) (node (lf 516151) (lf 918836584202731578) (lf 516151) (lf 516151)) (node (lf 942187) (lf 6375899178) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 747678909252026388) (lf 3490077) (lf 3490077))) (node (node (lf 85837127537679366701088780) (lf 963865983540641832) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 120410416455883) (lf 1080977173689270350) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930661) (lf 1004421477447696454) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195211) (lf 6789203551122010554406) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 972875381953134642) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 918844286823923758) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5973385299) (lf 981902374564741206) (lf 5973385299) (lf 5973385299)) (node (lf 8658034793) (lf 6789203534629336137736) (lf 8658034793) (lf 8658034793))) (node (node (lf 13892722831) (lf 918844284810657808) (lf 1044956066809086012) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 9298140896832749518900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 127550328922124) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 101159633616908) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642899) (lf 8855274910680699322396) (lf 14429642899) (lf 14429642899)) (node (lf 17248559265) (lf 1135009369001230394) (lf 17248559265) (lf 17248559265)) (node (lf 893029) (lf 972882534818578482) (lf 893029) (lf 893029)) (node (lf 3244331) (lf 801722102901522452) (lf 3244331) (lf 3244331))) (node (node (lf 778273) (lf 100061195714600) (lf 778273) (lf 778273)) (node (lf 59928820162635) (lf 1135026966287581274) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194347) (lf 115455096930384) (lf 16175194347) (lf 16175194347)) (node (lf 3342675) (lf 91266713354278) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208302727) (lf 1135019269370642508) (lf 1044936275599523896) (lf 11208302727)) (node (lf 131954281660560) (lf 123156980236334) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 122605479125012) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 1044909887320457224) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035389081661512712200) (lf 1080943082922999824) (lf 972892974139195460) (lf 10035389081661512712200)) (node (lf 12416639157) (lf 918844287360794678) (lf 12416639157) (lf 12416639157)) (node (lf 139103053766861) (lf 945837291984273428) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260675) (lf 108856349327372) (lf 3260675) (lf 3260675))) (node (node (lf 12416458889) (lf 109961632743452) (lf 12416458889) (lf 12416458889)) (node (lf 12027736550504854511682) (lf 8043708263219759530048) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 6375899196) (lf 16040911047) (lf 16040911047)) (node (lf 3473719) (lf 972858889278554132) (lf 3473719) (lf 3473719))) (node (node (lf 1237135) (lf 105561169854504) (lf 1237135) (lf 1237135)) (node (lf 59928551661581) (lf 112158239785036) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323242088) (lf 115455969452114) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3514795) (lf 97863783039018) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9731907719) (lf 9297861653864642740240) (lf 8117513249515194957880) (lf 9731907719)) (node (lf 1089973376620331187) (lf 9297996781644673400884) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 9076798002144061472918) (lf 105012488142856) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68726792364093) (lf 8560280116893024223240) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013723795) (lf 85767544438812) (lf 990907372917112912) (lf 12013723795)) (node (lf 35738222026805) (lf 1135030263614505014) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843423) (lf 105014501081126) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 120952453726220) (lf 3293453) (lf 3293453))) (node (node (lf 12550643867) (lf 1080949679992766492) (lf 12550643867) (lf 12550643867)) (node (lf 119310502125705) (lf 123158188195904) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033582820) (lf 115461539381316) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506497) (lf 990873288056635412) (lf 3506497) (lf 3506497))) (node (node (lf 15101075617) (lf 123159127375912) (lf 15101075617) (lf 15101075617)) (node (lf 1071978770998051014) (lf 123159127425102) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 747672307484426248) (lf 16846315731) (lf 16846315731)) (node (lf 3342701) (lf 118753161936938) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 1044932977064640562) (lf 155659)) (node (lf 126455515504774) (lf 1008905284254859310) (lf 126455515504774) (lf 126455515504774)) (node (lf 102158438002440724053245970) (lf 1135024762163740756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147507) (lf 747672308961034248) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887797112474236461066) (lf 900819990696345616) (lf 111057922768956) (lf 9887797112474236461066)) (node (lf 31339772796967) (lf 9298086853637220974644) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 12818448396) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 97859890659340) (lf 2056439) (lf 2056439))) (node (node (lf 12147925125) (lf 9297969746852769595420) (lf 12147925125) (lf 12147925125)) (node (lf 1564855) (lf 9298077849736501100602) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 14965932074) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 891794094777778196) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736230924) (lf 819754091852234792) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 120410282221707) (lf 119860189937748) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314408036) (lf 1044957722384859206) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408207) (lf 828753594928267302) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630683653) (lf 79170474893328) (lf 945853785531105330) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 109962840703022) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5704933445) (lf 1135030265761988694) (lf 5704933445) (lf 5704933445)) (node (lf 8120901689) (lf 828737102253850632) (lf 8120901689) (lf 8120901689))) (node (node (lf 13892706439) (lf 123158725263376) (lf 108858899480644) (lf 13892706439)) (node (lf 1515577) (lf 1080962874669400116) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 14966161420) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050865) (lf 990893079265738764) (lf 17249050865) (lf 17249050865))) (node (node (lf 10134659209) (lf 7527136358968959959068) (lf 10134659209) (lf 10134659209)) (node (lf 614467) (lf 981894682815184960) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 97863783407666) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 801722104780570644) (lf 3359023) (lf 3359023))) (node (node (lf 188431) (lf 864793387331960872) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 131954818089072) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 120952655151184) (lf 16040943823) (lf 16040943823)) (node (lf 3490135) (lf 990883183661187110) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208417415) (lf 15033983060) (lf 945857082321043512) (lf 11208417415)) (node (lf 92484965266054652776169490) (lf 7084369478396991160372) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038939215151174) (lf 74773166129160) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846250203) (lf 945830694041976840) (lf 16846250203) (lf 16846250203))) (node (node (lf 1543675923) (lf 963849493148254224) (lf 990910671452045380) (lf 1543675923)) (node (lf 1531963) (lf 109963377573942) (lf 1531963) (lf 1531963)) (node (lf 123709890863261) (lf 990873288258060308) (lf 123709890863261) (lf 123709890863261)) (node (lf 3326211) (lf 118753161936908) (lf 3326211) (lf 3326211))) (node (node (lf 828750302433935496) (lf 7896125283639350624284) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 118211393167559) (lf 963875879145603136) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 6375997500) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 891794094777991188) (lf 3440955) (lf 3440955))) (node (node (lf 8191210140627507527822) (lf 13422460968) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14765629642) (lf 8855401037858544992332) (lf 14765629642) (lf 14765629642)) (node (lf 13577380161132188991568) (lf 1044953867785855064) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3260771) (lf 972878680487821354) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13490069641) (lf 109960826781712) (lf 972878681830260792) (lf 13490069641)) (node (lf 1482805) (lf 1008911881727377460) (lf 1482805) (lf 1482805)) (node (lf 1549304248486510676) (lf 81370235961356) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 140754468946140) (lf 801722100888010764) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14161436819) (lf 1134992876326158364) (lf 1044956066809086032) (lf 14161436819)) (node (lf 68723570860085) (lf 864793388674187322) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474265) (lf 972868785353195558) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490065) (lf 115455969345548) (lf 3490065) (lf 3490065))) (node (node (lf 12550627467) (lf 1008926173768138780) (lf 12550627467) (lf 12550627467)) (node (lf 118760746303624) (lf 1135012667536113728) (lf 118760746303624) (lf 118760746303624)) (node (lf 131957033566408) (lf 122610042732612) (lf 131957033566408) (lf 131957033566408)) (node (lf 3195205) (lf 8117513229723985657876) (lf 3195205) (lf 3195205))) (node (node (lf 1482885) (lf 15033073704) (lf 1482885) (lf 1482885)) (node (lf 8781650092016033906830) (lf 1008923978100293710) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389599347) (lf 74771354189832) (lf 8389599347) (lf 8389599347)) (node (lf 3441009) (lf 115454224498730) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 972875381953036338) (lf 1138821)) (node (lf 57728185999399) (lf 6863008546213539004462) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410953375891) (lf 1135026961187029076) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 801715503818424328) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 900825488254566416) (lf 7248412732) (lf 1140973575)) (node (lf 101717107957927) (lf 1080962874132299828) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 115455096930316) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 7248101388) (lf 2023663) (lf 2023663))) (node (node (lf 5838659591) (lf 819740899725983772) (lf 5838659591) (lf 5838659591)) (node (lf 70922862567481) (lf 1080966172667183162) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990887) (lf 122610311200810) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 972858889278406676) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489084564) (lf 918833285130780712) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129206509461643) (lf 138551887888468) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314358860) (lf 122609103142986) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3211601) (lf 8117396146029278461990) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 105558753960000) (lf 1044932977333436466) (lf 1105927)) (node (lf 1071961176664227982) (lf 963865983540953134) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241853525) (lf 1080987070501879898) (lf 6241853525) (lf 6241853525)) (node (lf 8389615723) (lf 8560117987306438590472) (lf 8389615723) (lf 8389615723))) (node (node (lf 44531361898509) (lf 918813494458548240) (lf 990902974870536260) (lf 44531361898509)) (node (lf 35737953558569) (lf 1008908583326662710) (lf 35737953558569) (lf 35737953558569)) (node (lf 51132995575837) (lf 1004400583371014164) (lf 51132995575837) (lf 51132995575837)) (node (lf 17248952513) (lf 108856349261836) (lf 17248952513) (lf 17248952513))) (node (node (lf 14563860617) (lf 864776898415689756) (lf 14563860617) (lf 14563860617)) (node (lf 1728707) (lf 1135017070146060352) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 101161445654584) (lf 7449927751) (lf 7449927751)) (node (lf 3506479) (lf 7748461254658811691028) (lf 3506479) (lf 3506479))) (node (node (lf 1319063) (lf 123157785034792) (lf 1319063) (lf 1319063)) (node (lf 51132727140421) (lf 1008919579919499340) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040714415) (lf 7248535632) (lf 16040714415) (lf 16040714415)) (node (lf 3391835) (lf 990883183661285414) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 138546787287075) (lf 101162318069816) (lf 1122313)) (node (lf 102816619602099) (lf 8855256909476329340980) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038389123694614) (lf 74773166587912) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 909801898767892488) (lf 2072701) (lf 2072701))) (node (node (lf 3422740499) (lf 123154966970384) (lf 120953527566404) (lf 3422740499)) (node (lf 33539064422427) (lf 918834387595395126) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008927827197264028) (lf 1044957719029415956) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3227913) (lf 108857020432396) (lf 3227913) (lf 3227913))) (node (node (lf 972878685320429704) (lf 9298077833243826683932) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 118210990497927) (lf 105561170018368) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129454243881) (lf 127558314950716) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178813) (lf 972858889278619668) (lf 3178813) (lf 3178813))) (node (node (lf 1319069) (lf 13422755880) (lf 1319069) (lf 1319069)) (node (lf 44535523139655) (lf 8855419052257054507084) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 1044956066809110620) (lf 1990771) (lf 1990771)) (node (lf 3178857) (lf 5369200682) (lf 3178857) (lf 3178857)))) (node (node (node (lf 5033271307) (lf 1080943082922639376) (lf 108856349327420) (lf 5033271307)) (node (lf 4094074931) (lf 109963243061300) (lf 4094074931) (lf 4094074931)) (node (lf 15101272279) (lf 12818137100) (lf 15101272279) (lf 15101272279)) (node (lf 1056879) (lf 909808493555515404) (lf 1056879) (lf 1056879))) (node (node (lf 46732801187861) (lf 1008901984511967260) (lf 972892975481421906) (lf 46732801187861)) (node (lf 68723839311901) (lf 9298023806540972556346) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 1044957720237375526) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227925) (lf 1044956066809085964) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 1135030261869674524) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 981896882375311436) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 127550328922180) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 8560262109091584475156) (lf 3342661) (lf 3342661))) (node (node (lf 30239724216359) (lf 123159664312360) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843418129) (lf 981897976518230094) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389599317) (lf 74774038544392) (lf 8389599317) (lf 8389599317)) (node (lf 3539313) (lf 1044953867785797674) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 891810590002561074) (lf 1204363)) (node (lf 1333122668064743462) (lf 9297996778346138517550) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1089988771729391762) (lf 131949449314388) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 909801896485928968) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 8043645186436697161744) (lf 115455969345596) (lf 5301985295)) (node (lf 135802102669479) (lf 963869284357554228) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 122610042732556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 97861903990796) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237127) (lf 900822190524940316) (lf 1237127) (lf 1237127)) (node (lf 11806492703664705601568) (lf 981886981401952314) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 97860763222066) (lf 1876069) (lf 1876069)) (node (lf 3506473) (lf 6789203541226405904404) (lf 3506473) (lf 3506473))) (node (node (lf 120957017759892) (lf 1135006070465789992) (lf 120957017759892) (lf 120957017759892)) (node (lf 8634058123378647646346) (lf 1135024767264325718) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211023) (lf 1044946171204460618) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 91264834306086) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764917767) (lf 13422460963) (lf 101160438956088) (lf 4764917767)) (node (lf 16174817455) (lf 95665565368366) (lf 16174817455) (lf 16174817455)) (node (lf 6241820741) (lf 131956428701808) (lf 6241820741) (lf 6241820741)) (node (lf 8255266907) (lf 74772159889416) (lf 8255266907) (lf 8255266907))) (node (node (lf 10035172900632860393480) (lf 1008919575892967440) (lf 118753162035268) (lf 10035172900632860393480)) (node (lf 66524816023605) (lf 864791189650931766) (lf 66524816023605) (lf 66524816023605)) (node (lf 105181121517887267174711324) (lf 122605479165972) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3187075) (lf 118753161871372) (lf 3187075) (lf 3187075))) (node (node (lf 14563942549) (lf 109961632448540) (lf 14563942549) (lf 14563942549)) (node (lf 11953940565910645915652) (lf 8855355995265201438784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 1044940129259290680) (lf 16040927463) (lf 16040927463)) (node (lf 3309875) (lf 81368424349716) (lf 3309875) (lf 3309875))) (node (node (lf 1269911) (lf 918839882200645672) (lf 1269911) (lf 1269911)) (node (lf 51132727140365) (lf 963882476215369804) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129856946257) (lf 990907373118521426) (lf 62129856946257) (lf 62129856946257)) (node (lf 3539291) (lf 8560280133385698639910) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740061023700435124228) (lf 900805697044971536) (lf 990893079265935416) (lf 9740061023700435124228)) (node (lf 133603213615283) (lf 900822192135553076) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116164807) (lf 1004421473286946824) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067517) (lf 8117513223126915891208) (lf 8658067517) (lf 8658067517))) (node (node (lf 10134659219) (lf 837755296490520604) (lf 111057922818122) (lf 10134659219)) (node (lf 104466155454618) (lf 100063611879478) (lf 104466155454618) (lf 104466155454618)) (node (lf 1826911) (lf 105014500868134) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 1044946171204288524) (lf 3178765) (lf 3178765))) (node (node (lf 6107144219) (lf 9298086840443081441308) (lf 6107144219) (lf 6107144219)) (node (lf 8486430125394151096454) (lf 1008926176184057920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004648) (lf 111055641018431) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375425) (lf 891794097328144404) (lf 3375425) (lf 3375425))) (node (node (lf 1319057) (lf 123158993141800) (lf 1319057) (lf 1319057)) (node (lf 100949364644900102929432590) (lf 1080976068808933452) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255332403) (lf 127556167499880) (lf 8255332403) (lf 8255332403)) (node (lf 3195245) (lf 108856349327402) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13624369291) (lf 783705505637187600) (lf 118753161936956) (lf 13624369291)) (node (lf 3825639445) (lf 1135017069340753972) (lf 3825639445) (lf 3825639445)) (node (lf 1794139) (lf 122607894986764) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 1044916484389896204) (lf 974959) (lf 974959))) (node (node (lf 10182981059645083369476) (lf 7084360458003596869660) (lf 990910672525819992) (lf 10182981059645083369476)) (node (lf 11658900734477227950108) (lf 123158725607482) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 876645) (lf 122607894986794) (lf 876645) (lf 876645)) (node (lf 3227927) (lf 747678906030800916) (lf 3227927) (lf 3227927))) (node (node (lf 33537050976269) (lf 109962840096808) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291233317385855918146) (lf 1135019269706186828) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 14966161476) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 1044916484659019796) (lf 3260743) (lf 3260743))) (node (node (lf 56628540137479) (lf 119854821228584) (lf 56628540137479) (lf 56628540137479)) (node (lf 1513271052884082704) (lf 1135030265225117774) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 8389304373) (lf 666607516205088776) (lf 8389304373) (lf 8389304373)) (node (lf 3309941) (lf 828760193340211250) (lf 3309941) (lf 3309941)))))))
set_option maxRecDepth 524288 in
private def p32023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x190c1364fab815a02a4010433f86560cfa7b6c16f22153c167828427087a10e47aa4f059e0a10cc2178f569e0b3db422290c6883f0cdc20f4f019e023eb42228f049e0310f421c8f009e07494c78184451f55494e219842f1e0149460918354a49f074c174924d82ba0622925c4332191492622284332195491e0b880a1039d1eae0ae84e3248a100c3da87b7103e205c38087ab0312068c22947098ed61c22922c1610c82100c243524383be053a920c64905c148fe2368b5aa47b11b44fb523b8a8a15aa91cc5a90b4e147291ac30f02420a92402c807100938167238df502fe3812701d2351c06060c0c28de49c07380c0bf8df2a46f15142b352359bfa37b40c08e44a4670cac01780ff23ce0cfa20fc5eb083d48c60b28194a45f1abc336435589d618741aa8466a45b078c23d8152883f03bc20f522b896e2f6a914cebd1ce610c475a522782be100c242522589ce11ec0f186b109ed0b8e18682e2a44706d40df814e8e5b1d74396522181ca108290fc16f05c948760238210a43713a4275841aa43315342a4869e84a707b4129521783ae053a58cc96916320ba45ab5215866e039420f52138c920b8a908cb4112aa0ba4586520f8af207ac8b3520d8d660ca2905c337083d48263ed86d98f8a1b62903c121055548162a2820ca2670c2c0f083288e5f44cc3975203813208c2172c30d05c94806186864905c947fe0b3819aa3af14942af45b58b6a16c428e433b86560cea76ec1eb00ea089a27dc6b509f50ec65578aa523ae2aca1d5cedd07563b441d68ef887573b741d883ab1da947f6292833e87630ec476ecee11dba0f0c76451fba2621b7a8fcc12308c91b36197857d0d9a47c28fbc3b3075e435a8fac02d23dd47ce0da81bf02a147c60f58079044d47be2948340a3db0f1c2948579065607ac03a802d044e1c8c1a047758f8a1dd28f5c1b5037e055a37dc7c50df547a62e985d10d3d479e3bb86fd8eba1bf28f2c1dd0d261a1426784f89cbf397c2178e50a3c70f0c1e28df6a3c3145428b8654a22f153c88b51df81ee06221f5c4e7014e0faa8eec30b0d72079c19451db8d7213e28ecc5a10612026411751d78d4a18e42c584af0cd2172c40a88170fd94756353831ca3a70cac1dc8529067947461dd80bd1171473e03a916aa39b149c3318594a397176c21e80d301fe094c8e4c7390de5471e19984ed09d60d8a8ddc6b92375471621e80fea38708dc03e80b10739470603c82248e73203c39c51bf851246f601a81f2a377139c0f384faa373077c8dbc0a701950566293852b218905560aa81b702b146d6077842285270c1c14951b380520cf402e91b18daa1dba8d7c029067946b6199804d01620d8a8d5c053046a083a8d4c297222d469e85f83c71dc946960b481650735468e40f872ea34306ec8cfc1cb01951c0e40b8702a33b07848cdc12302ad460e30a9182a33317348cbd1330f19465632286430a39437e86f90c5231e42c286fd0df075e0eb477550dfa1be0f1c76c51938356030a8c8c15f0911463e1da83ad1d9546362d085cca31716840fb82308ce713b40588672a313393472e83c71be1461e8c390c5078a3baa8c3c3c307923b2a8c2cee721e20f1c8605183860e07dc2d08231035e0a528c0c12103c20b240ab517f8c82058416c517d861a19442d3869e833f17ac0778268833b06740da819ea2cf142c8b38594a2f709e422280d3020145e629d804106991b5640886d4a2ef00ec030517582ee11fc32b84daa2e7192434f51718d5e19aa8b7c6470cd545b633083c90b2945ae01283c1017a02328b4c50b22cf1f7440787c8a2cb15dc2c851638af216428b0c66309fd457e0eb8152a2bb0cf48adc59522b31dc43f0c8010fc1454e33186088e47454c3915157878e3ab2364c6c90ffa18228aac621025a0aa23c2c78522a7203c3b651518036005c038514f8276453609781cea29714ac0178445068145262f4865304d5451e21980d502014516310812d08c9450e19885d901aa104237cc7e90df1450632384a08b2f139c27d4593809e084227fc59709fe164a89fc13d0262073a89ec5770762165289dc65105c144e600380052271037e07080df039d19ce2db83ea87df13b42db83ee8ce319c43428672a273176c129513782420b1c0a7471789da0faa368c6d10e2d44d638a87818f8a1e02894d1290e4544ce40f87ea8ef3203c3c246bf8d7e1de2898c80f0e4544be00f81108f0f1dec3c3512d8246073a3d1c6c90f451f66029854f051a0842361c6c30fb11cf6364873c8ef71b0c3bd46cd87061b34395512b8b2a1e14894c80f0fb91c4e4088712a24f14b486c478b81c60442366c6cd0f151c464078710a24b1cec393c8010e4d448e29a855ea243039408846ed8fe61bb288fc1270256008288ec129024a008288dc11f023a008288cc0990189445e0298210958713a41c383ea863f0c0c18f49ad850a2686071826885670acc15f82b1057a26b2159c9a115860acc4e349a1856a0b044d0511583ae04840ab505982ca05a41cf504ba22a41641e3904aa22b0ed41d79056a2270f1c83c5111a22209f413b8ffea223401c139903ea21f06e40e0819aa21b443476283c5215144361e383c31d81442e346868505c9442682385c52091441e1f88b84a20b012c02781cea1ff441477a83c521fd44161e383c31de1) (ReplayFast.packedGroup 6 0xc7c33487e90ec14b7e08592dea5fb11dc8cd52bb82d24aea97dc6c30fbd4be61bb83dca5ef1ac426692a2a5eb06ac97352f3a3461baa978c1c7029d4bbe320837909114bb688e82aaa5d7194c25252e982420aa2953c59f254d4b9e18f92ad01854b962d092b30fee172a971c66910371c2440d52e182c2122296fc105004146ce1bb838723662a9296ec1b9038e054296dc54525b3011c1075193a326062a96bc5ad0ba94b562a2820ea5a74ab418f52d18d4e0c7a967c6b525094b362cf83dca597153c1b052c98382032a963c1e309e94b164868a7103a64acc3b3875d0e0e4afc937c1e509ea49bc53e52c382be12cc960c63909114afe25384c1154a2a640af8639090e10cc0c452bd88f613d295dc38709454ae60f184f8a56f0e1c33952b5869e0fb434b84668b9f01bc8db45c98b9e19dc2e452b383a64ac6356831ea55f19a433d85caa55b1bbc3b3529f89a24a7a955c03303e54aa60aa812105994a9e04d83dca54b1fc42e647f78ed21fda951c1e509f14a860199202a53f077427c529da3ea01c294dc24511114a660af8639252f100c24352958b3e1732949c78d0dd54a4625c8a98a51f151490e528d8a8615aa945c0c50de21732944c7a30ee54a1e0e38156a50b11ec923c1e30b2d49160ee8596a44f1dd437f472d8e5a1c2a903c035240714b40f951fd87a60f341c384d8a3ef05a455251f5808601140e751ef83661f3a378c6f10fed476e2d583eca3ab14ac93151cb8faa142a8e2c52d06e9470e2d585d4a3830d3c23351b38c721f1a8d7c09b0189464607785eb04d5463e00a801d0221461e29386688f5712b43d5515d865645728c2c30f240d460e0f691caa2f70cac8d9516d866a470a88cc2bb230520a62709226904f009c8e248258a4e45b2411d187230920862749246903f1384922481d876a47da40bc3c723e9205601491fc8d9b01e436648118612480a170c31105c1203e27391da900f0c0c8ea4801865647ba3fec32b235d1fce2be91c08f8f13848c847c5874e463a3dec02f22f5093e0f6824e86430c0c190422f861208ba113c1eb044d08960f582248ed7075488c4347865a0d1a1a6c32d06990a561838294840707a4101420183d20802118c30904610e0e197838285230c1c148425583da0952128c1ed04a10c76181831c86370c0c18d431986060c6219ec32b06790ce6195833886830cac1a0440f8662103a1a4c32d06910d2e196834a881b0cc420644138662104a242c4e109091226270848887bb13941ee47698ed61da23aac76b0ea91c863b587208de31dac37841b38f8e06ca383c7c70e0d1e4e3e387928ebb1f1c3de46ef8f8e1bba009c75d00251d6e3ae875a8dd31d7437446db8eba1b6a3a0c75d0e811b2e3e286ca8f371f143cd46e78f8a1b9a3d2c7c50f491fc63f987f08f231fcc3c847358fe61cd238ec7f30e3914f6403853c8f5b201c3d6407b902e01ea3f4c81710291ede40b87b68e9b205c3a647cb903e1f2a367c81f0d9d1ed640f87b48f53207c3d4478d903e1e323a5c81f0e951d0e40f87428fab1fa43fe47c38fd21f0a3d9c7e90f651d663f487588f8320043e0479990021e623c4c8010f111b8e40086e28f6320443d8479790221e5a386c80f0e191af640786bc8f3f203c3cf4683904a1a0a3e9c8290d051f4641086828f9f209c34147cd90461a0a3e5c81d0d0514f63ea853c8a171f3c28547c98f9a142a387c7cb0a151c363e4850a8e171f4c28546ff8fa2142a0d9c70f03651b7638681b28d9f1c2c0d9411b8dfe046a03dc6dd00f5004e36780128d971b2c00946c78d8e004a362c6c500251b0636080128d7b1af4009528387a60e7a16cc30505b10b6e18282da890f1384243444f89c6113a229c4e308a5115e271845688a3138c228445589c611521f0c4e507c10f7e27283de87030cbc1c04385865e0e121bfc32f06fd10461988410a4830c34920514189d2450227dc4e709f54836185920ca3f313ac8fc5213861a484a910c33724414a061659132a353153c8d451f18afa47c28d2c335234946d62f591b4a2970cac8a5517f860a45fa8bcc32d22f144ee186913a846f0c4411b449d89d212721d0c33507410e6e19a839a87330cd41cc43e989da0fa21f3c4ed07cd0fb627683ec854f0c3c15342ab861e0aaa156c30f0559106e19b841aa4ff0c3417042df861a0b7a211c3370845107619b841c86c30ccc1b0446989d611a2233c4eb08cd11962758464854b0c3c15242a9861e0aa21b1c33306c50d7e199835e86b70ccc1ad435d86660d721cec33507390e7e19a839e88430cdc210446189d61182231c4eb08c50ca6185832889ef139c27b4ac38b562b0a252c4e90949128627484a0893f13a424f44a389d2128a82cc33520b113d627384f489e7139c27944f989ce13e2885c3332215494623c9250a4370cdc90d514589d645128aac30f22a949f60698253239204028d5c54f235549ee017833ea4f300bc06a9277820249d68f3833e8e37201c38d527389562a62938c7490f5f1f1c3d74745900e1d12937c47b155549b60bf8df6a4d7082c10680150a1a07ca934c141028a0dd2933c1d724cb059c0ca52638c0e498619f925f8eea1ffa92ec0d32465496e0bf8e8ca4b31bec3ff525780963eac107525583c611ec0ab5253808e014c1b9510b80a6153c1b14fad8c92)) (q (ReplayFast.packedGroup 6 0x4df61688edd8af23b72938d271268923fe47f88fd05d6243a9bdc62b01294de6299937780760d329b8c53323ad4dbe22c9214a6db11641b2854306c133d62f080dd081d339e9b58ce119ce4dbc67a8cb126e200bc222936d0bb64dd6129873f0df603fa9b6d36b04f2338267ac30d061e0c2c8a6936d19e94dce2ed8606a6e30c3418780cd01a60994670536fa6de0c3c1858095059a338c15c82bb132533d6187830b006a07cc2968cf5012a0b343168ce2a6df0c3c185936b26db338413982cd19c54dae186830f26d3099c1328511003207ca9b3c30f06224d96023820aa6c716842e55361860a18ec3e5535f837207040ca52e783aa4b9a9aecba9170a0fd4457535b920229fc1788a5ea61717a498553598c7619a29abc1e3024613dc3438466a6ab06fc252530f813e4c3a9a9c12302a14d4603e83cca69f46c419d44a182e6194c250534d8142028c010534b80d6019c01053258d624c92956d2ad06410b660ae863b05b1203e0f3880ea693187c156534783ca165a9a2c61702320a529a1c7450e9d4d0625d8a7d85e229f299fd11d00420964154533d896612b460e53398c5618bc83a53378306061473e52958ab24a52991c12d08d1438e0b18194a16f0eac40e90b7078e438a986c0ed01d2073a870d0e11dea0ebc86950ffa1fe433a971c2cb029d235e46b83f317f94b861868167039d4b160b382e4a57f22cc5d783f517114a6e61f88d707ea2ff2949c5b701620fb258fc119163d4a463a68760a4e71904970526f91ae30fc1fb8bdaa3bf07548ec86ad23461d7c190456f82be12b48ef456d8ada14342b7519383a21bbc38391928e93046430b81b30e920a4a912c039040547fe31c8668a3cb2a140c451b3854a186c1355197849645fa8a6c0e304c9443e0968466a137048c2334b1f8c2e0a4a559c387153d2abe08c861723dd2aae0b681ce954b4a4c0624a9f8d0a1a242518a9983821c5a546c63b0c722c7a542c7070ea51cc63a6873094fb057431d92e3031529c609191c094cb0c143a586cf05b2044c12482a8911307042514831811a173e374877687631b0c3b740958762173c04a8aab03b307749814095812a173c1d88aab03ba4a7c27c8ab30d7229c417591ff14c90256557809511120ec40ec85cf14fa4af455540958b9e0ec404a883107ee0fd45428aab14fa2a340ee929f23ca13e427a8ab30d421ae423a8a71153e2a640ea831f0ece1d7495d8aa50c72100c255909b090e207c8da815b05c629922e7c5cf229a4a6a2e7c095221e2a14557914d11120fc45468a7d076207642e7514da21e2a141d8809507ee465a887c3b1099e2aaa509c30d2619243601891f5004113467a3844520fd0ec61d884d124de2aaa268d33909a2284c542890d264629c40e98ab30d4e0bdc253858b25fe18d431d863914ca2a9452cc17305c9284e486932314e2074c55982f7266e2aaa268caaf048a0ec626883b11556489453e43b189a202544448a13150a0ec45554a13899a2aaa268c889012a2acc55584d11112284c5558a59155e1ad495c4a59921a4a4404a83f5151a284c486932314e2074c96887670eba46cc1e74a13955624349918a7103a64b443b387070eba0bdc04a92bf09a32a141d8c3f7155e4b3c53e43798242054a04ad2c514b20de404a80c9048a2abc11d8a130b42090453892c503b22acc55584e709a22a1488783b105d629941868167229a0652887c169098a066a268caab06f209045389273258902565558379258a07648db8a8d0196443c04a824114e2091455786ad099e1344542533b82e60b8a962d2c5267329f455592e58d624a12962c90d15664b145428ab306f2090411d824514e2284c55782f70d4e162c97252c5a58a2aaa99bd2d10ece1d7438392bea58b24341bc92c505ee090453852c586f2090412292c5155d4ca61a7836ca64b133427c4379a64a29649928ab306f2465e5578aab03ba1ad42cb847b14f926760ee84cf260512be0eb819a86f3267453886a7111207549928aab09ce07749398a85095e162c532830d02ce47fc0ca84c5154a4ca416f82e501c61a443268269232e02540588379151949ce0ee84cf033647fc0b48a65154a0bac9399092a6370b248ee499da64a26745598a59a53e2aaa4cec243155e08e4509888901320c244ce932503b61a9455591dd0d7213e42678a850b164c6c52c5335863e4cce0c593318e0e1d9a995c09b01854c969928ab3264629c4444890d26562a140438ebb05d22994555932f8d624cb6324866ca6574c94559932715554ca62dd8246a64f13341e95325a64629c4486888903a24b443b38aab0e0e1d7417b8ebb010e2a1495f9291212529661648a58a64729f455593218d724a1294fc6b1253d4c7e0918468a63b14b42b544d1a21e02942688a1285b7057416d531b8b42462c39785caa623058c0b2802085b70bc416d5197839e0a8411b43798b3e0de42e5919707b91e3e3db878e89a3168426284d1154a2acc988858b0f1a1fac2e5531982ce480298bc6870d1e19ba98ac59523ef1ba43f344af8d5a162c31d82eb25fe129c25791f6a627186434f531186f24c3e2d283dca61b1934171930b8bca1a7a984c02d0121194632882e4a3ef47dc0cd53078c8e130c33752d185ee4b42982c697046d0b6e31d82daa6071ad427c512d89d644b2980c6a725ff) (ReplayFast.packedGroup 6 0xd043b683850e1a07ac685438589d613b429a853319da442c6c04383878a00b40e685250656504c03b8c5d070610fc40a876d0eee1dc43bc86e90fc20e146328dc898bb0f140168429275e1e141a04383839a1494a098c5d087e34e41a08d850eda1de41c183d71b5132e6a098cb91b3215dc6e44cb9979e317c65c8cf09a7b141c28193fe9a7313ac276941e9a5705146a14cf1839a3584678862d028a34e2675c4eb09da14d42998ceb22163572678d4131ad610ac2408cf098bf2f3c0e68c5f1ac235bc315843719e21204a098d6a99e313a460a4c5f979e0734292802d087e50943b686bf1a5618b43158d3d19e2050462f821900724e9405e8daa99e307346788d9b0282317c9f683d71b5533c627584ed19e2442c6c34d2b89ce10fc60d4bd781c609aa5e7cd9d079e504c6e081cd0d361a2c27584e91bba0ed46d885d50b8a2f5c5e78403178933ce27584ed0a6a14cc679910b1b1533de3bc876d067932e621483c509ce0f445e146678cce32e266bc6c30ab5319603b913c92e34dfc2e788008f9b20143e646c5808214ec1a544098bb249648a3437d8d8a1e249f241cd9bc635e429484eb09d236d490d8dd906fa07346e28337236a504c20e8d2b19ae033413c9232839b378c6bc852912e236841d681cd081610249ef8c6519ee1db419c4cf79bc635e429489711b420eb42bb832f09d613b43bc838307ae363c885804919ee471c0f4852f0e194f7e6f18d790a5225c46d083ad0aee0cbc27584ed00521ff43b6877907060f5c6c7910b19ee07a401c86bc86fb486c4b88da109ce13b41be8be6a43735e4222842f284e335a6ecc4e909ce3042364c6c90ee532a61d7834092e313ac27489711b8a13b465483a1003e10726abd3df0eed32a64b88dc50a36486a4b8c9711951346e2738c1c92e306f40e28d1b0336378c68d8dd9285a073427489711aad50be28781f292e3199c0c2896b080625c2a16cd1b28571a4c345866e9a37378c6ab942b1a3601d42bc84e709d2135426c83a302ee35e401680910dd21f9c8e6542b8d261a2c33654298cae1362a13d4131b8950961e28340a84703fc92cd2590c1150860de81c50335073634d868b0baa0732a0fc367266907360e68db4a83b479c07d47b18f621dba36bc6e30dad506e356859f03aa0fd4a0cd2a50641505e37186c4839b073427384eb037a13b45f78c2b07ea2e6c466806f01954a969528764a82b13ac27485d70bb232640728422a82713ac274941181ca10729e8c5db01a60cfc3b687770ee61ce437e93d0a81f0cdc8da533580920d7297ac4bb07ee021c0e886a505ee4bd499a4a598ca6296289cc52b0ff21ffc39c877522720cfa97fc6a70c724bfa9d9c52927654b2e02992caa2e71abc8b9540d81a6176c13c80ff2393472412a455d87621572964c1b52591337e2918cdea8171ffc30453af80ee0ecc9d7540984aa449476e54078a860d7aa02c10128071be437247a58f4a1cfaa00c6970ba94ffe207800d06994ff68b493f8a7f70a040bf9146a7f30f042e28590a7ef0f0405e8092a7eb01dc1da808ca7e7052c09c81cea7e313540b484dca7df05a425253e580ee15dc9f253ed8a6600ec1a553eb8502454c0bf87ff0df6451a9f4c2970421489629a9224a7cf17142ae53e5876a0e0a9f1c29704d14f862c58b928f4f1e9c9efc6fd01fd4f760918462a7b70f1c19e53d980fe0b92991c62126454f5e1ad836300920dd2895c0770aee0ed48958382a7ab05bc16f4c8f876e323a9e9c48b24414f463ea93cf84aa1ef41788608a79b4b44367875ea797074c99a474f8c6620143a753c981ba178420853c7875a15dc2ca53c581a603e29e1c00f04a94f063b4880c8e1709543a0870aa77f1ce43ab53bd8d560c829bac0d3005e4dd2368c6d10eed4eee1788aeea76f1af43794c958ff2180a636d36b195645349db8cb1190a31b41378c951902454c3ff877522960ee464753b985064daa8a6c30d061e0a1c8a653b78a5632129dac5170a2215aa9d9c34122b216429d8c2f11569454e21985d922a520962bc8824a75f12041c2513d812212cc89e405f80be4826904855ca75b15e468c47878f0e0e0a9d5c5d5048d4e169be872b0dce4dfa488d3850d3a1a342ea891126ce4ea6188830b2342091a9d3c2d11a0946c68d8833ea74b00a419f91b100bd4e8e3c086fea743086c01487770db601829cfc72306791b6636c9176a6c74d8c3978810a73b0adc56f539b8916106a92ec44524b94e663168094a72f0c3c18582cca72b01d404653938af21c329c2d38512214e462be8382a71f14541ce538da712496441353898a4609e49c4538b8f461dfa360c77b0d814e262ed8cdea70f2e141f988aea70b0c3c1889204a7074cc40c453818a660d1a67cc45919cf01241b04ce580ee45aa671c2e905ee2c6a670c48b09a9337e315843d0c0d32c6186830f18e703bc2f5826c923703fc92c860692234e046588c7319ce1a54186868d0376070c67c8ce5032a337c0bf891b1222338c141866d19c2198c168892a9237339467c86950d1a0c2c3368663127124466728695061a1a3448882b711be0bac33688ee9223339434a830d0d1a0c3c48882eb0cda246a9c0cce70d2a0c34346830f06160a241438ce319c2339467c866d19be198c1688ab913760adc57b4a6785d2299a9bfc0750121))) (q (q (ReplayFast.packedGroup 6 0x464228442d885a16f26aec52127cd352e01693da9a930a048a94d438a4e4faa69ec02527ed34e62d093629a6309e48c14d2b862245b268ec439198932260758c889a2b0c348b94d1180564fea687c02d2849342e29493c69a1307849714d0382c24bba67fc4ad253120a6256882899f70c248c54cf385124e5a678c219244933b623b935685b30bc416c4ceb83a64b4266ec1e325f9335e26492ba902f0cac40b4815865620523f9c1eb0fe533463599280999b14943fe4cc980ea15e41124cc58a560cfa661c48b073d330606f8110997f0e2c05583e8997318848874cb78a7e150434f4cb58c2a0a4a659c4c503b132be0ee84f4995301441ae4c9f8afe0e8264cc04d039d324e04f85a507c1323621f84451ef532260e281c319074c2c1354c7f89da029c0e74c798666153c8ca4c7589c630b2638c2e705d2242a635c5af0a39319626083871566317e27c81b50372128c348871698bb026c1fa859f07bd31460f386b909ed2aae03f8493073d20860ef8821269613a45554c4783b60ca261ec5db04a52f3e1648152951b154c1b647d3804e45da333c66d09b116f614085bc8c03007c1d04451a4e211422e7c29704d200749f445bd8306199420445318ee21f842c6400781e6001a0e6c7110da5001e0038c71039a16f46468531282632642758145193e18ac22485c3884e30322dec531195e073427684eb221631d4290941319320cc4a0a85bd0b861fe42e786010c56051464f45cf8cc6320a2e1c535084a31e22dec42f191114c663f8caf039a14c42e28c928a630734316869b0d161754a098c9909d613a461e8c310806307a212c1eb0a424e4a01fc0e3050e09ac28881f2800f073400384250a6232d42908cbf005a0f1c01f4531839a001c2128cb519a232fc1e485790a4200b4333915c885312cc6084425839a001c290941318a231740e680070852314462394130a6216f42128d108b7b148401683c7067a1dbc36187730faa18ac30085bd0a0616142ad45bd8a4200b41e3833d0ee21f842e74531839a001c290802d078e10a419e87710fc21ddc374876d22620cac62884a709be13a40f580750af22f3c76e808d22ba4dfc2c8870d060a0b3c546815d05e207442de85c30a62062438487d298a3504c2838c5f0bb2148401683c7067a1dc43f093f91b51311ea098c4718be17646288d1098bf504c2ec8d6a988f504c2908c4718bb34246758d6b03d615e419893fd1ac9311e6288d1518ba311a628c3c7005a148401fc33d0af201d41e3802d007d311e29094131a220cac21788170ee61f5430086631a0510a60e68521188e314468b8d090656504c6888429102e1dcc3ea85d90cc218021d8c3b1067931460e694130af207ac2908c51065620946798dc1085e1764913881698a315e40f585211ad633ac62f8d72988f07342908c47282631446848d6b19d635cc0f5857918bf0cc41e486610bb2459a628cc5118bb18b40a28cfe98a30f1c0169413104a37042ec8bce988f07343158d151ade3734412c32b087e20948ac8816979f15e40f5852106560cf43b687710e1a1f842aa8590890717f46104007839a148c0e6800719ba504c6e48d1d188e13a42768483073215c46bf802d179e1db4217833e979f07ac6284483979e0e8c0e6800709060cf46bf44838ede1b0c66e8c471afe31742af84830c5a34ac6ea4c5d8eda504c6e483311a3a07ac62384e909da1764217870d0ae20e8400d8c5d04de0a24931862d1a8531763b6879f0d7e00d40f9850d238e364c69e84491baa050c0a28c6b0436350a623c4eb09da14d42998c4698a30cc42ec870c8c631ddc37493948b9f4fe4687448389d613b431591d726e214d4623438587ae1b121c1c3410b9e024201fc4e709d23172004ccd70edd001e01f8383039a18c4290941300120f1c0038d99070a3142003c03f070618c42bb8077282600241e38007039a148427384e9090631763bb87710dd21f84048859502ee50a2004c1cd0a4235846758d6b065e0ed42ec8d4900123422100c535007208641004c518662352c68585d90013198c9074007805a35840168631076a15dc0048007039a1484a098ceb1ad617648b386631a9118c63188bcf805a35fa318c63118d631446d28bcf00ee0cbc62e876d0eee1ba401a8c5f022205dc04883af1afd317e06680e30d7a07b46984c5d979e504c01a81f30a3e120c6bf4631839a05046a181431baa18c46dc869b0d16139c27685d5253601bc5d54c5189d613b401d8039188f364c8858cfa979f1a4c34584e709d215ee336810d09b1120e2bd8483085e36622bdcca906820eec6cb4483875e0cf21d9c5cf06790e0e65f8cdd198607341d7869b0d16139c2ea8cc5079a17145ec403f839a13ac276838319a2330c2918cbf005a10fca1287770db62f3c01f8cc1221634e46598c5100720864030403f99a232fc21f8523005a50943b68779076601dc235803f07020f5c662403f98be10fc291802d284a1dcc3ea876d0d7e0cbc62384eb09be13a4240848319920cdc8da8cb703da176c62e86250c4e1c342bd837b0f9e1ebc632844f08a600fc1a54c6589ce13ac2768bee98bf13ac27685350a6632cc8858cc098bb176c300866119b92f3e6688cbf087e07342738ccd0c56306a1c1cbcf039a317ca098cf10656149401683c519720e0c6cc84290bb2) (ReplayFast.packedGroup 6 0x15842b19194825b04b465c91451b5636d2a4fc1e124191cde09082ac82071e4c39b40fd8206001407e549d8a860da42b4549b85d6237aa2fc9b111c60ba44de542d91c2272417889ae92f30bac4bc4b23964650b26a5c5291a9535262938d489a8700ac6a154158d525052321c643245d489630d9224a5c7194c9714d1d8052347290dc61b243537363108dcc9b57153c6d5470b83da1c2a56bc4d30ce12af6a2f8baa934b269456b8abd16812b5e15b82c315ad2af615d8abca9330f3426b5497a30a5186a308acf959e0aec1618aba959f2b3c15b8b34a1bf2eac1618b309dc3437c3e2c7c51dc15256a4a949707720f0475354979d560f1c8265495a0c6415c1dd8eb2a927456419c46318c620cf2a48c3c5076e3aaaa2fd45f1721523e110948d8e361d8a4d9c9b311c92c2e59f8b0b05d2254a4d9c9b305d226fa770cee107520eec85d4ee19daa0e947705375a6ea4512a45c2d1281952261a78cb8a90f156460d5485808e51b2a41c4bd0f831f043b8548189623042a3fc07f093205d248bc91703ee23d2a3ec4331d994986295802f088a4984305547b8dd21f9c27f49a78572269aa3cc1e5236d51cea398ae5856e0b0c57247f785d22c222a4c54904191fce3fb944c8e5b15f439687f2a8c326f44eb82b91345172e2e5944c9f8351844e24e099c46085c7044de79bea085c6f349a593c226fc15c89a49c2b3f0473582171c293f0610d82151f8151de296853e9d9315e401283c70b791f163e283c107723b228fdd1cf23f63322a25cf8f0432411a3fbc7f7289551d62e592b0a8e72d9c15d8ac0a8e3270c4d482b91405172e3fb85caa72301e49c84e1f80ea01dc70f4f379e6610bc79b546f81aa10c4919546d8a92083aa35c4450866413a700d46b1bfe10bc700546b888a10cc7275469801a0172a33c7d528cb1764304546383a6184c1618da8a8c326e417488eaa8bf11b45cd531fa63e11f2a29c2e928a5441e8838b78935726ac503545da8ba086c10a8fb8a8bb418410c8f929c6741847c982191c65516e88d8156a8b3516486984272199516621c842f21ed3ed601d80391f69515e017844523a903be2f580eea62b15e403a931501193ece01d80391f654a9635692a52565515623c919aa8a705749e55451829e0554091847c95fb057c0ae8afca89f4c3420e5107a20e2ea27b7cf6f085e3d62a26c6ad06410a4630a82908b971ab42e5544b8d5a171aa24c6ad0b8e1fdc9585447836e071c06554458c26113a591cb2305d60bdc4924b2396460ba44bb517f8c72057c25984869037206c33450b7a16e0bac17b8928a16f25ec1748b269ad7078c34484770b2d2a161728d6b24fd15be176917f150a15ba40ec1bf038e020488d43ab875642dc40e83c9078a42ea3a6c74d05b1510e0208202a8830bb41778938a86b1aaca1a4bfb87e62feaa1fc47702a550f63159060a877417431690ea94e311e453840ef81de1082a1cd3db08d14e4e086921690cf095c9c982e290b7219c17a82f710b5219e43382f3111550de177891e821304240ca51778d221a5c8bb54358d462da2a19c2ed15d150c683a8eb1078e4152a16c93315e20bc45b4492185d62482a14c2eb123d509e2a38362a84b0ebc7ae541f814e0fa2a0ac6ab16c936a63558da8a827013c34d54078b162d02579c54706b524d65b6893505e22bca9ffcf3104f23fea495c2e705e60bd449553fd857e2b3a9fdc6ab0d5a2eba9fccb6516920fc459e53f7a22202529f6c2f305ea25ea9dbc2f305ea25e234dc69d0d221a6c34493b6a7d715fc1ce53e7802a005c05953df802a04429edc04d06bd4f1e1b8837508f20d8a9dfc47921354ede90c8212a677446c99d8020a75f09248bf5393837e0aa29bac12d24c60ab29b8c5f90bee241a9b1c2f30add4d5e9eb836ca677041c0a7521b858e486a97ec15b05c516e628b851b0b714bbe9df82fea5c7097c99d52d1a6c21d7a65ac2a9054e04a410746dd996a1b7295dc25705c54a663db87d08a7f14fc2b351e585b20bc40ae91e4a11f14fc2b24c6b8b6631aa6c3d08f1b0e4212940cd9d1af233728abd06f22ae4142938c33706661182931c3370bd61472912c25b0551486e12d92e882c319040b08486a41f09242f651d78bfa17e44fa51c787923b3a7bdc4671ef611828dad20b0949462e5d98b970bfa29fa8c1cbe10bfa2a1a8bbc4a5037e11a240dc81b031145ce2ff8094a2db17e42fb8998a2bb007c00e80b2a2a704b415641e783ce4c9289ec11908a5443e3168ee89fdf01241f44f7b824e1082754d10b06e1378e3a282949bb3412c7598ea7075a3aa26eac17302d610826e6c12d055537262458398900f10bc7f741a183a60bdc403418f8f6e1d820c6c18d0342063a6e2c6910d1219b265ac745196926ae4e282b913553706222828f1b73176c9ba4db5a3220ab2335c4c70cd536ae029820e9b530c746d2d3c10c65120e2fc84829b4332347ad43dd876a0f726cec4772135366e3b686bf06993666986842281271854319408f8126000c0474d97a44e452a6c9c3690092501a6c7c7cd0c65362e75c83ad1d69361e1d78ec49b0b4edc0804d8181ce09a26bfc02f088a176c8ea4d7980920d7a6b7c5db01a609526b5c0eb04d115762ae833c9acb040400780909ac3034c61e4409886610223a4c4e30e9116f6294915c88a3)) (q (ReplayFast.packedGroup 6 0xee43e14bf78916139426084c7070e2f9c5ff842f1b8e198c6a8479789ca1e5c26084c7070e35f45ff86631a8d2ef665b851c8f2f11dc3cb4799a88e11a23cbc4790f2e124c24583f907020fec6bb8d69086632f43cc8d890fbd1e666248335027e44b41f28bbb263d1e5e3cb87989777150430c851c8f3311e45c8479789220e041fd84df08ea13bc6bb8c49196e15aa1fcc3f909160e341c985150f2e1e643efc4e5176e130c5da87a1977a17dc5dd4797870213942718de11b8e35f4295842f081a1e843bd9289000200a41a48c691b220dac6bc43f98fbe0fe41c08de11afa1e5c2708bd50f870eec65643f98fbe15fc2c085150f860fe23efc4e509c20e245fa84cd17ca1f6e5fb85f717f11f0e2dd838107f6138426f87c308ea13bc2b28c4d1aee1a7c1dc845b178210bc6e147c389c21f0a1fcc4e509c20fe45fa83890f872f543ccc3b929dd0fe61fc879788ea53721fcc57f0b020e0427084df189a0fe427785d50d3e304c22d877d9b8610bc6bb43f98afe13942708c3717ea1754357838909a90e061c087c329de0fe23bcc4590916330c28d841a87f30e043e18c870efa1e5c1c087c30b8a13941fc879d0f361ba43ed87790a460d9c9b7814d0ab618b469b477d87021f0c6ad83810b8a1f0c27293810efa1e64a7783f88f2f0e042e2852309ca313c3158c6f07f21e5c3cd87df0fb6156c281859098df0e043e194ee989f0e043e18d6c9797198427f47c38a460ee4a688ca70f2a1e5c35f876f2702452c19c91d30ffa10bc01687c28703148c1c083a31afa329c6e98bcb087e11142178ddb19b6371c62784591b224e0435f876d067a00b46564c4f81ca138c20e84c1098e30bc2fb8c2c9797148c6be83a3194e374c27183390eda1afc3cf9381081a36446e38459179653cc2608c08979713842718c068703148c27084e31afa32b41dd802d194e0e04944833d1ba6368c6e3876d189e1afc6ed93810916364422c8bca989f148c65384e1094e10fc19c8c6f29ea10545e04381805a33dc1c047c3992e1f0c6458c4f0a2e32741b38cf8a9ef139427084e3184a0d3c5fa54f18d624d1a9b7c52f29e1341e1f293da87f70fec6838d89a9de35f2683c3fb1afa13942968d770b8a0fe43cb87df22c2351a3bccc57239e341a237c3bd1af90fee288851f07f61de4237802f1b120edc21f8ca706721db4a7a879f08193626288851f1bb6333c1dc94d1194e1e543cb8dcb0d7e1dbc9c083391b1210bc9b78dbe88df144428f928908de53d419e91d3076e376aa7ac76d0ede1afc3cb938129a2376c6e38d91076e10fc6e98459083653ce27284e318de0f2c1c38be2a9a313941dc85c507f111be27184390c5611bc19f4c6f89c62efa3bcc3fb0a22147c2728c6f077600b46539289067a1db43b786bf0ef21e5c9c0838107f217146e38d911b46374c66ac48b08b2106a637cc6f07f5329e27184390c560ce4237c7b108dd31be288851f09ca32b41dc85c507f21e543cb86bf0ede4e048a58339087210bc3e144bd88ea46ea1c0c4e509c20e021fdc4bd0a5a0fea3e1cc9718de322c9b78c9c87f7147c63187c31bae0edc21f83fb017a329a3e1c51f00524a246e1851106fe488466a844529e50dfe2458d9f074a1ff43b6877906fe378225ec51f29a214b425e8439088a373c0a18cd4897b0ee419c876d0ee61de43cf87c306fe103425e8d9f1b86375c24594f389ca13842718b8f17ca301c608834f08ea0db225ec4e109794a262179288a9a314b46f05289867e4a24206c4e109c6176420643fb89ca0feca688338a9e3339c22c8d690286053423b8cbd1a6e10cc3168c1aa9df0f0464354ed89c2138c21785d929da200225ec661097953b6944840c86ff1394270857706fd4e0627284e327010e0603b8380a9d7039401054e98d6a470aa73c48f0842107430c909aa74300e49d0458f8cc6149c2c74103813e040aa72d2ab0a1a4b62396c3f515151b760f5872c81a3034406780d30db9538e019804700e14e1e9c38b78a9c3130c407472183ee024c10f87211019441602994e08427441410954e18a9e0d7aa6fc61d08cd537628a850f0ad5536e9858266a9b3462c8b98a770bf22e528b9c5f722e5178e2f385e30d3d535e30c869f0bce11a2a6acbc9150217e45e354d38a8a08422b7c24b0add53463cc8770a99f176c06e8c3d0f4a103a2d2c5a5299b07dc40854cb83c61ac48aa8477228a13dc26180eea9931c0c3b083189a77075469d5065a0ca10bc82854c783aa026c356859f07ea4a2aa62c62108ee36740968dab058e3732a61c34f23824ab60e383ec9a774ab40624cfb869e4a4a397c5590d5202648c6872f19f51f0633f85cc80cb34ec63e83bb1a69018e032800100c512fe221914b0f8212faa60c52b0f7a176c92c4971878e25c2a5fc35b15e652f62a5869ea3af475ca5c4197a3e6065aa5dc10b020a0c447d581cf02ca4b7aa5cc09513e617fc50554b7899e0f4a982d305055952a6a5489d8995f133c65754b5809a0d72a59c2ef05ea2bba987c1d5063d040e2d2930f020608c2a58d2ad018552be090814ea5a7075496980bea95b2e045ca88ab17262cac4e78559283552a6a548994a95701c4021804907d952a62fc89d6a94f0d840268716a94b01240384da59b4a0c82a51c5810731311e1658c46a9431a4434285d49b6b) (q (ReplayFast.packedGroup 6 0x1054604446188c23022521c34f1811212e1a78a710d2e0f9a20ac4150ef91f7e0b680208fb71f6c21c8437084e35c42458d688fb735b4217843f1b7a122c6e5435589ca212c325800106aa0dbc1ba854307f611bc20687db09ca2a7c5f34355870200042728be70d36364c2728be709c62fbc09183fb0002192c1b684e309ca2fbc23383550d1e2ff42fb87db97fe48bc2b3464b89ca2e14237800107f6192c19b8c97082a31ac3be8359081a14741c985828efb31ac1f383ed0726071ca6f851c8c97138c5cd846f0002118432586970d220f8c9aa84648c97048c000846106b20ccc23783fb08ca1a3c30c84f90e2e0e4c28e44f983820f94252446f8002139427084e309f211bc6128bf517ee11862318461038e1a5c1f6446f89c2138c2378c2709c613843ef846f173a30a2237c7df09f200041c083fb08de290c325834f06b21df42b287c383c613ea237c46f000213e423087df09c21f6c1a787c288df000427284e10d0e1a5c2cb81b908de1c5c5f2446f800213e43438597036e118c19984f3248a187430c87df07f611ba5ccd331063911be3ed846f09b51f7e0008ae289f3138427184f90fbe2e645de92e518512ef627184e11732309c5cec5f7180d2e6600084f90fbe290c1a787db000213e4571c6b1248d290e0f185970d0e1a243588467255a1f6a469c3510b660fb23efc4e1000213e43ef92469113159434d47df8d621f0a3edc4e509c2192c5f244f989c213e45d0469b9b9e10e46bb44f989c2304427084e517ea53dc9498a430002138c6128cb915c60fec27c8bd50d3630dc1fb88d3014e0fb434b8467282627ec0fb8cef087233a234dd4f709ca13845fa84e3184a16ac8ed83e7038e01f41cf8c39238216042fb86870cda30ea27cc4e109ca2fd4a7b92931486138c6128cb915c60cdc65f84f9038e447c09583ed0d360dbc01889fb0f4707dc78044f9a9be470434b861907ce11be1c4851c8003138427184f900021f7c612437f86fe35a42228cc686ff10bc5ce400180020e043ed846f06fe329c26fc3e707d21a440e084a486ff1f6c000837f07ce00043ed837f066e13e41fd85ab09be1e8c3c1c4e3111230aa1bfc46f0f060e041b283671aee318c295843f06fe375a444c4e3283e2224466c8cd098e0fdc5e644df8fb61e0c27c83fb09c6137c3bfcc2f0bee31d226fc3370f4511be3ed800109f211bc26f833707f61e8c64b44df89c60f9c22c8b9a88df1f6c27c800107f6325c237833309be1f6c00084f917322a641c083fb0b562eb42638b79211e1dfa5cec43319792e663c185f709f22eaa444c3e707d21a444444a99893a127c3488a98953f17dc5fe484f82e64baa3edc4e509f2138c5f7847909ca2e123c1c3fb000213e43c18b9109ca13845f38c11109e0d3c26f91770f471054635478389f2138c60444f988f613e21a3c4e509c60d1a3bfcd9f074a35da27ec8c107ee302a27cc47709c613f45fc84c3171a13e42fb84e3173d13f623b84e109c62e6400084fd153e317a27ec47709ca138c5f184e509c62fc42fb84fd17e5192e27284e10fb5137e1f3871708b20d640e0840d094911be8bb83e6881b192c327851c87f316ac38b4001881a11dc1fc846f00021dfc3d184e507f22edc2708bd5072a1034000833507f6137c22c8417093210545e18c6b0f0610fc1f68ccf1896328c0dc80a723a2243463047a3978610bc21f8dbe8eff00041fc846f1ae2351c332867117b911be23780010efd10361fc800109c610345e6846f0eff35c41dc8dda88df0edc237440d89c611ec5c6847b0002138c20684f989c62e72206c5f703c613e43588b9e87f31394271840d07f20e1c0008bf117de13f45f985f717c510361fc8387000213943bf8c5709fa2fac602840d087e19946a3440d8efe13941fc838718ae11d45f5840d071a00041fd84df18962ef46df87a30d6a15b262bc77f07f20e1c2728bfc977b10bc6b847a3866a125c20a8bbc881b1dfc1fc838700020e04272840d17d51dfe1fc838700020e043bf847709ca10345f3477f88f21dfa3c1c445088635c23bfc3f909ca0e1c23b80010efe2ffc32391710ad91dfe1c384e50bee2f9a27ec6b122dd0fe61fc847709c230442708c390bee30ec00086708827029c1f6440d9bae10fc6bb43f989c613846138c0709c2138c61285f7264e30a21a3cbe317e217dc5f9400199160e041fc848b195a0dac65384e509c600046b48c5b1b0600a401d83490d7e1db48e98dc680030e0464583f90916329c656836b09c2138c2ec834700021e0c3bf86db0f461034209842f000a003462b805d017a321a1a3cd5b193a3162000c4e509c60d1c1a484fd000200ec9448c56995b329c27284e31b1a370c6bb852b085e4a24206800127160d22653c36706ca318c6bb8dc3193b00a4295928887f3322c1fc84e109c611ec6124c8b87f213842718c9719162e6264bc4e31735322e1fc84c309c62e34637cb9f189f17dc5ce48d191a217dc4674c4d977e2f4c2fb8bd097f313842718b9897ef53dc5d043f987f2138423b87df88f22e823e1cb8f0f332e9c2fb8ba487f311dc1fc47978eda1e7c222840d1b8d0fe63ef83fb07020fe43cb8bf709161f0c2178dc31b8e0ee464b833517762fe45bc834f06d61e625fcd1d116f20dac62d47c38f2e2fdc3e18bc28fbf1e5c5fb87df0f87) (ReplayFast.packedGroup 6 0x89a1cbc3970e2d2fe62d5942697ef15142c94a4f8576293a5fac40123f1164e09085928407176c139820297e749d407e4bf18c42454a5f7c48b01dd2f4e0f094ae84970bbc125919726862c7a5dec0391779093e127910a97a314b48df4bbd842a01825cec3c70782405258ec58109220e7a588c5e308412bae24894a2956b124c0c884d6954b122c2104a9f84de475a54cc4452101290e347927e943711b43194a178b2a44a48f8491d82ba0bc40c548ff91fe24aca20891c83fb035c0fe8dd093d710fc687497d8df203e20fecc9b03fa10bc6dd8d530cc632c46938529078e344c129912926f907f60fe8d1283ff1ce40f485db01a61c3435e81ff1879246e296826f03e507f648d81fd1b7525b60178d5692bb146c210491b993632c469391ed05a2354a0fec91b1a4e176c06e81fd102e326a0fec5790a520cac48881e90eda44c43868c9b00ea33240fe802d0d79246e2bc8529065624440f4914d196231b46658dbb005a01d440b80d50bb21db435e91310e1a07f466448f18ece1e4c1fa859f01364be41e748d184963fea275c4eb2625233e1fa9474919b176406a891a874f08cc10741a5806253aa063c577074e1652060c0c1034a031a3e0c6a90ec61d9440287f10f8218ca444c1bb03920542418c1bf05c5206e353815f09664f2a3f9c09b154a31723efc52527491f6e0fb80990b42204497980c48e8f1c743a347d78bb60b4412847a1891a106a3cbd46b1e6d1e0e2d98ce68efb45b44cf4681a9aa45cc8c145df81de4c8a2eec3bf077a3b5228cc51907760f1c8794519a1b20f0486145138d2e521415543178772192a18ad1a707820ee476743018a2a143c2b342718a32144c2b3424fa28a445a116ccb91b563732115c2590549036e988819481af1df46918681189224441868301061e0c2c3c18d35051e32143cb8d451af6341455a827126fa0c5418b822d04561ca439e824f04a2036c06b85df0bba47ba3c1c77d1a4633cc65d80d30f0609bc2ed877d1a461e5c6bd8d05281232123c1ccf319761df4691830d0376070c3cb8d45032a321413a817f11f91a063c186812772348a340c7831a8a33cc65d830d0376070c18887970d0232123c1c7830efa348c3cbd3a71a891df66368d7b0efa35123c1cd35061a0c3c188830b142e286c15b897c8eff00ac0bf80908efb0c341878c73229a359c6a18cba8d370bc45754681832a05fc478464b90460eec1db8ef88abf0484187869f230a0ab416382dd1911094e2bc8594840714d414782170abe1f5c38887390406003412944ed9bba32946d88d73077200b48e987770dd2192c6d88d73005a474c3b887e10a5213b468b467d83d601d435e4679a80603fa2e1c5c30ee113b66b98ca51b620eec27384ed1bba0f4c8b183f5176d192e9ca8d168b871f848b1456590621ff2208c5d9082113f6222842f1e5105b60b680f083bb36ac0589104833305a40ee84c5033113ce2a1835a89bf1ac495c446f88f247e20b8c1710fbd1186091841583ae05421fdc3e709f21c5a1c0c2cb23b90dfe1c383cc868f05cc32982e2866f2de445783f7175107960db8194835b21d41fb8a00834f16cc1ac83ec80030cdc0009247066e0004963800108de0cdc0f286b10d6a46ec1c0868109ca069c26084c5035a2d145f68be912b22ed42c58346835b11bc19b84c50982129c0f286b10d6a00048dd84e5035a19e43d083fb06fe162c1e08b4d12be4f2c1748a5916210dfe27283370d62079435a83fb000246ec1c0837f169a30144f58681034e0b0c3f9437f89ca0cdc35881e508de13043d086b507f6131400091bb07020dfa1fdcc030bee30021bfc68109ca069c2fb858b169625741a3c2f72891079600081e5068e0d56344868729850d1e1fd800108de0794343927106aa0cdc35a8565068d0d5628b83590ef90d1e1fd83370d6a11bc63286b1070200040f28689068e37845cb93e116e50d1e3ed83e7069e0d6444441e5866e11bc00084e509c60d1c1aa86890d6a1ac45f88c35186231945e883f70b16233c0f283eb09ea122c6e385c31ba50d560009247066d0d1e19b846f00021394271834706fe17dc1aa84f30b2e130c0dc8bf30fb61c5a1aac37f0bee0d1c19b846f0002139427186b50d622fcc6328bd306aa1f6c1f5437f89ca138c5f1846f066e31941a3800123760e0433e81ad034e19e42718b4f177e491c35a86b11816303c1fb858b171a230405381e507d60fb427a848b094e13146f08dd312c20da417b8d7d18d2206c3cb8d1c868f0cdc237800109c61a2427993470982130c62683470b5613f41aac5f711a20fdc619433788de0004271864b06aa10543ed8461069e0cdc38b8c2d0bee3714617433789c60d543258461069e105419b8a9d0bfa31d219bc4df06aa02ac325846106fe0cdc1a980e5021e008226fc0010c96071c0dc841508c20e0434d836902a111861aa800108de10543ed864b09c60f9c1f486970b56071c8e087830efd0dfe000846f082a1f6c1aa84df000211bc20a87db06aa2a64253837f01e60e0434d864b07f6138c199834f06a20da420684f9094a4fbc38b896d0b5611846158c2f2592233220ac3550c96138c521841488c3138c0d3884f0e2e2c7434b8c6b241e479220ac41506aa00042718460882b0d54237800107f6138c19b841506aa192c2718a42882b))))) (q (q (q (ReplayFast.packedGroup 6 0x150c2b344e78a22159a214c23d240906f6295920c800f10a40de9207000d10a621484ed0d261a2c27384e90af606f2212c2c3216d07162ec8424837b06f40e28195085213b4349868b09ce13a4333520fa5aa08f491b520d84f249728f8c0d312d90a3e295828f0c0d47962a1836299eb11248f2938b19e947be28a92d897e700bc5f9433b805e04048f3833aa3cb11248bc4565817a15928ebc6090a0e47328e8c27929810b16162894892db25b48a551c185864e728cbd19717cd10a621484a72855346e9d08ccc885347048e884291a35474627384e9187647442558976a3a313a42738c3b12dd10a68e084e712ca139c2748428a383129ca1051a78bf2280a38ac2ab055a0b1c13542c5a85224b20dbc2c50e2a219c1548685036d465e1fa8c18a32b36ac65c51938bb6149c33185790c121fe4898873917f9460e06a8431081d36c6295843f0786198436488008cd7191c335491d83a212ec48e4c998b7636c23c1cedb02a10fae0288c98814f51e41f580a7283e1a241b39346814f029ca3c83eb0f060fa28bbc087232545be0b98653257512860b986530942107c171516d83ae488c0ca5153815e00828a0c20526090de61638378a27b36ac3399104a2730fd443a5129a7460d2a892c5450a8601540104ca38c8e19b22a3c105194509c62a394bc834b09c40d2440d84e210325ddc271177505c6138817081b709c406d511f84e24c4288ec2712975446e13892ec9b6b09c46da50f584e2516a40ec27110394386138933a98d709c4635482184e22082864c271269542d6138934c9ff709c499f4fab84e24b7a2dac2710b692436138890c9eb309c492b4f3784e248e2794c27123293bb6138911c9db709c488d402184e2008228ec2710a3937860f192bc86ab0d54942456986ca15a26eec0f302b606226edc5590f811e6e3cd873e9baf14a48bd479b8f360ff2385c0d30bb61c2a6e3cdc70799356e016833a99df070c6774bd3886e356a592c6a716490cce2d083328f0b14a43c2492b862624aa3ebc2770fad1e862f387a093d714ac4f5422b85922f4a092c12504550e5e2d783969ac700046b14db3800236ca6d7c0011b5d32460008c909b6f00046db4d95800236526d3c0011b4d374e1388faa8e930c1c3a44dd1896e52026e7c2e7288104260b181089b97074c9b14dc787a613241d04dc3a03a36fe5ce8e9a8dd7029c38b467783aa1bac37691a30eca204433b83209b7b334412344fb83c613ea6ddc6b1260d36c611482469a1b00046864d2580023492468c2e7056223426a7c0011a9d36a630987ca836f06dc1944da38ab217326cfc6af0ba934ee04d8d3a9b2f0754a264d91858615644224d8d895a207a6c4c4c10741360e0e382369afb0ab416648cf83aa233a6bdc4c1257116c62d882369af31aac69d4ca384e2077c085934d01951c56347868719460b8a36cc029051e32f436c87148c0f176c89c86069ae748f44f74d718b5a144a6b6c02f01aa507419f4d6985ea255a6b3c2191e05356e21c8427219130ee25684b91875355e1788a729a4f3aec84981811e8932c60e981d11141127e252849f0c8e1372652c271038e02ac0578157034a054a423c84705ea0bcc4b5484795360bdc48348458d5a5062421d2c90329185e30b8d2690830a1ca57483d817a061a19ac30302be4f32138c84310820cd465282711079210e6588ca5108517d62fa85ef1b2d2106652884519622102138c47b04e11b5e36b805c908b32c465288450bee211a6a9c3cd09a93546324922e9a8f0ba418f4d458ab236a269bc6132532207a69acecb085e3b8a19ac335099a0f2a693c403227921166588ca51089348e178924c9a2f0b7c93f81b50d0a0ca2467c59f119d206e17b881a989b10e46264a678bc2299a689c1d7032a343e0df81528f6311cc3d8833a86671ab42e6427186664b3c1384d058ebe513267cd383261d33de0e9815f031133ce94882d899df071434f4ce998723b3a533c0dd04ab0b4412a912523e11e161eb8c370f0a4f923f1d4670fc524ae533892a998f438466390b5076a3b3a667d1bb09b1331e1d68cc6999700b49ca85290765331e1e38eda9063095c15382a50d1e20c265fc5290b2245643fe4cbd8a76510a65dc68f0cd932c619a83cc995b1aa404d83f50b3e15649454ca7853e0842652c3351dc1328e0da83288f8f076c906478fa59a1e3c3e3491d810e2472203c115080e114a64ec12308f2118a64dc2f126b109c6138836c992f43d421790ce991716ac1f343ef81620fba644c5e7083532160eb92e094cf0bdc47f492b91fe24ac5334c758972254224bc69f092e2c42634cf3b20aa10c483444fb88ee13ea631d0bf088a3d92630c47723752c96175935892f318849ba493589161362493c93512f2249c17b8b2492f30ba44bc4c5f898e45021cbc0ab072d316e316910089a3134421e84391e7d316618880a900fe073a57bc2f915ed049e093846498af1acc9964c4d884e413a625c4371eb1312622284391ef130e621c842f1dd930de1dd802d067930d61e08e868a33146477d85191dd214641dc8ed298670d8c28a83a09863141c12a4c2fa92613fa615c43d1eb530a62228f768f4b1e9412a4c2787e62d22612c3f313cd3016017833c9807029c050839c980300b4436c5250a6a1572435c86d057221aa5fec2d12786) (ReplayFast.packedGroup 6 0x50ac5d64d579bae274a52ecd5714b92bde6e78af6aa7f54fc8fc554985d22c12aa3cf3729d550fe65181749caf0f1c1d78e569437184c50d524ba87e492c7aa5545920229a417b8a7eaa87493458844eb89d61a7aaa0c5ad0a9154fe34784eaaa7b09bc166553b80fe0e6aa9cc04f041d54de2b1851caa6b074c190455fa5d64fcc2af5533857a0b0c04a53c18c8e1a7a18dc6130d560c6c9e08a1aaa63425c75d83c720f554bea978e47042a3e92a97c21b042e383aa96c445086641f2a95c6ab0635532634794c8aa53043c0838020aa4f0ee41e08eb4a1934934210416b82d64322a92d2eb00fe4322a8dc30d2a35524e29494930b211d063a087e6a433244490c552384e25202a90c5d52386327a8cad19517e1547e20691e8aa3b5474841405f8a46017aa8ece3b04323e727c8cf91043238c29a5c20f00364d2aa8dd3071d7154660cd819d0062447a040c1bf01023bb2a8bc41f1e09545616e80eb04d9544e32991b4a5e705c49795511874a3b7a228c1f708a10ec629283b10ab5543e12b944897ab2f545e184ad12a154361b88271278d36b61e283bb1b59541e4e59507144d4a2694494df0a395246a48905f07763abaa85c5ad29090fae18681ce85670acc1f54d7fa106403c6bf8f4aa413148410c853524111a76346869d0ba95426028812306c5500634394009f0708647c1405f8432017a3c3c3a109260f4a2bec07f02e20e821abc357004101e62be807907ae1e1c1c2550783ee2b1a06fcedb0042037c0a955059e3a3f1c0de8fecaa07111c23e5113861e14749f9925d1969362e6c583b5222554068428f4d037a4042a7fcfa71c92086485554fd89ae328c26e4a4fa0923a941e3903887d70fac04a82c3149d53ee2a08622a487077ca689242a413482403154f9a7e60aa2a7bd3f325d153d60e381b925da0dac0a954f3888a25b2a77c45f0d3d53ae2c1851ca9b706ec0e4814ea9af26dc31d8a04a9ab1aa4319533d8d46310261dd33d18763042a68c10f21c145f62a194de8c3b0c3434f917d0c3953262c18bba85c7193417154c38d1e160c9f954c1879a0f4c1c684d8a97f05ac0e780e705c552f62f1920aa9770e2c38b542ba85629e2a47c62d1de552060038360a8eb007c05954679ae6280a9c5c04f0415448601a91212715516e9f9869e88c311e4230544f800e0d72a24c2c725d1510e90c8210a8830a7c34f543f888a3d5230ec64d0a3913ae275861d0a3950ae2fc8baaa853232c44285f9119146b6188827123594f8628a93e0a84f18b48794c5ba672316aa12c5e3284349349054e7b9cea10bc73d541f9d5a18ac758541da84a3d82a0cce751d020eb473b541389ba24d41e65405888611148295403887e3ce29fac4450886433a9f9c61f0c361472251c17109454fbe2c0869ea7cb312486953e18a36188a9e6c4450886435a9e1ce7d088a3b3a55dcabb056a2cd29dcc1b9038e4b7c0a753a3a74618b431790a2a74f075c0ca5259a4b204029d2c133027e073a887d10f1d554e8e823862b2085080e316852304054e0e7078f9d1f124e0c77f53a18d5e36d43364ca78a9a329a9cec27d01294e2e24f84d6a70700a43de538184ba00829bac1d722591e6e3cd8c3ca6df445c1b8455d8a4a15729b1c147026a073a02fc0390a6a017a75cc1370292073a75bceb91d6e0f5c75d5359a23e073a9aac0e300413fbe0218feea69b0e44040534b881a4c428afcedb22bd223e44788b30572225a9a3c07f039d359601586fb0dce35929a1c26f04d14cfe03f807d229d1c3e2b8870ea6774e5433e86dea6630b1c989408f80565014047532da4ba09a2989d1850a8215aa847c5d1211d4c462c083a08937126c6774bcba5d615ac2a0855e942f15e450b476b83ee1a9c15b948f064119de33b876a8fc7149c33087e3179545962bb832f0a4e17648b491648cf300ac33c93f4a61b05c41c78080a61703240e7530782de4be60b58020a5e701fc1cf4677856e07dc33b52f1a16a032a976c1b925e14bae1878121039d4b8652c80eea5bf041c0878dd2814b077c05281cea57b104ca5541b784ae06da27bc6b1098613da95dc1e3024650fa956cdd3046d013e027804b039d46960e091a520b216bc1f651838bb2460a2b2c02907761592891c523224549ee91a91e79b9a107a7b7c52b24f5358613c8d608f7b11143de91e71989375e188830f1bae24427aacf6f085610fc7aa529d83b649921f5c2b3131e025415c8992800f001c1f54271800e09c294cc00729b531660038c58892f001c24b4b11800e2c42642c00719094a4600393f28abf001c2af528b800e513a944c00729ad320e0038c82a23b001c88e45e3800e178a93ac007297d084e0038212a4e3001c94e4cc1800e33028a7c007229d32de0038cb6a3d3001c8f44d15800e345292ec0072615495e00392e0a49b001c986490d800e2432509c007142547d600391f4a433001c90c517d800e45f289fc007227d037e00380de8d3f001c34f41cf800e073a257c169099612ba5ccc1d305d22e649274d9983a60bcca648dca86bf001c2f18d98811b001c1f5835e800b003c002808ca48b18bc8ea523d8a0e182291cc5c522c5040e0fb8102a41b0b0c5ad48d791ae2f6a8bdc245270d375e56581f714551a4e29d870c8d1702f41dd917a8ccf00ec6eb457b88da2a72276c36f09d3)) (q (ReplayFast.packedGroup 6 0x54240ab81d7219e479400e84d7297a127a867d1bd020e135c22f849e9c6b15842b18db5081a13622bdc0950af62a523f1c42b0fc53096612887480a3530c15581c700a2572a67ed0511c6a41bc7568cbf1f9d31f6186861d0d1e551c92e927e8723433c81c43578a360e441ab95c898a7035c63e8cfd1a8232fc62950b7a16e5072addc01d2b7532a68828ca8abab1ad496b55d383c21adc19455d1a8024612ae3d5c707d9573e0dd81c902ad573608682b2ab971c5c8f242b593ae268c15a8994a50f06e494355c98a3a53ec9f7486b90d621e2ae3c54329015716a998b35058229a210fc1f7043d4d36010934d0a39570ea188de71f22526c1e382191f35570613381ceab7f0fb405792d4aad710e421e8f32995337341ad8ca90a960aaaa8fce43042a3e82836c5b72a3d3e568ab8e351f2a41b4756905104323002a8fc0b1046d3a2e328851c9bcf55ac6f3821b042a3a2a22fc5d10ba62c4422f951eab7b3e4482a55bb803605d402755b9a7e60a9a006c00d12d956de014805cab6b14942949074ab6738bc10c8f8eab633cec82a81bd200156be7e88e1904323e02ab5ceb11bd6086474154df838208da305c0e704d918166d5836e8a03182c28086048e1b55ac88545f38be61c323a3c04f25a9087e10f8747052904ae116820b1b56083409594deab5b039c13555ab87ee221a593c2ed05f22c9aad4cc6b07cd249e34e8246904750b449388230ab2507261fd44d0642505461f55a7a0f63f5c84b89711d75555e1dd9084a83b507457a82f116dd211e423955714d95696ad28b3705f224b2816c0d301aa40b2abdc2f518394eee21c8c4a96870f4c1e6849126212c3e5bf8b2905ee24ea4abcb0f16860ba44ab4ce399c655ec9dd8b58ab4b0bd4179894884e309c41b055a389261362ad0cbe7192628eaacfca5909b15676ace82eb15ce28140fb8a48ab3b26dc55b81f71439566e5958b9705ee24faacccdc72b01208ea1689270ab242da2eec823062f0c5c2ee4bfb87ee2fea671cce32af5565e611896925863052613cc27114117762ee90d707823b42acac5d523864faaac9c3f107ee22f269dc3f51a75564644c83f51671563e6e285d497ff310446c83f517fd4bee97d84feaaa72c549398c109e8715644f74dd19ba22592081c9ef15b628ec0818be69ad33c2c77f8f4100f23d0a535cd6914d6240c17b8a86aa87109c76655218872109c83e4d699ad22d0c17c892e9ad30bcc6b4551187765442a0ed0b7126d09c68f08270a83354841e6448582be12122d7c351071214720f2c1bf03c9104e1f484130b5e2aaa93bc6972985492e017927681cf039caa945518b5215427aad24b08863d5224dd419283a0ed41e38f5087d74fbc1cc42678936550a075c0eb01ce0fac133558b812a26542ac8a7aaaeb4fbc1cf4da18d5a34ea646cda1191a55d29e0c6b327814fbe2bf93eea66b122c20e472d95521cb444350dda186562c86e46eba66a339c2d986eaa8b70c3ca2d558da1263b9c0bf8f66ab170ebc7744ef19de205fc7ba5589a4163c12265c4cb033947c622291f08c3f187c96c55878c3e18849f9838906c530a661490d0ab0b22e45db83f517b13d967b28ee502fe4242ac1c3ed0d2e1a442f68c6a9acb05fc6b25581a8260f4a6c4cd8907a5139e28b84e6aaff27044fa82f711cd55f617b8ae8aaf7248c4b582eb126155e60dd8194a273280489c89e68eb731ac1f642fb8eb60beaabbc9cb16fa15645bd557588864352ab9c9530ab22552ab8d1e1155d55be5e389dd0ab22f12ab6c1d1195954569088b0b0ab226ca004c52500120cfa36ec5db0db948e62909238a3e309e48f8471582421c528c9c277232535b62188d6c994b06e4652433583a60cd265fc3c7197d44760eb911c849f093c88253f5887a4fd23dec02f0f794cf605080caa3a311148e84971805a25c201fc035007d097e326825ea54f1aa499e40a58622029223ac3f5254d0d5623a8354a43317a4a8a4aaf83ea4862271c4e3155d33e60e88cf88e430aec390433589c20cd265fc579197d233621988cc81a30c1c06852958d524a5236ec32f0db9539e07694e6825b1884096419783ae065aab5c6731b5555a65a08b430bee2ceaab3c4b512ed524eaa58964862b0c548698ef5077643b2867cfc920923d5e2bc949298973d5c21e8c4aa02f075c918915e9eaf433c2218f5698e341fc7f390d32326405a1dfc3bf18e136266c483cca383470455f82bb16ad55961639184aac741ec2228f448f0f1e1c1e6555b9dc22692aacd5592ab60bd417b890aaac33bb415455559f564e9a4cbc9972aaa0afca9989e0aaab26fc1608b40932f265ca998a6a877f55541db83beaabf0e641cd85152abb006c107424f86ce093aaadca6f05f224caaacc97716d20bcc556555796b20be449853fd8bd637548c84abba7e60aaa158cabb05624ff2aaad063209a0f0c82f43bf877e3a9a4d3c9f3134e2702aa9c0eb039d097e12f927eaaa3238c4ec82f71379244e49b82bb1225526e71883c71c7152460838152a513048c84d8699251150b6a16949a98e352448294925924a31c453782ed15e131c663882f314c524964998c711249553e53a8b7d2a9b17e45bf542da85a0bdc17489baa93723bca4d88e0aa9712dc25d8c1ca34f28148d3899a97331aac5cc542b8ce2375e65184d69b9f) (q (ReplayFast.packedGroup 6 0xd5c96781e328c21f8c420923486af0d5c1e483c709ba394410a8fae86af26944cb835724f620c426e8f5519c52e6648981a70b76170c5cc8e37a59e087a5ccd53f13bd170eae185c292270e8c0d382430b76244c9679401230a51842e1821e922738dc0d38243294250048c282b328e22e64489952e9c6f0e8c0d38e369dbf3b7c1d68ed298eb31d45ee4fd58af215dc7ea51d384fe09cc79051138726135a67ec1e3295d314e01780291bf9023600381cf011a02ac01040559db601525ccc2e524fe0a1c9114807a7e6461210fc9d713b217dc4e741a78aa6069c66e92cf03c614b498993b5100e480c9038243047a00640a782b30226087a403c1a7259e14b42b593b52626314c2e992472572078c66e824303de201c0798133021a0a1c083911317325184a4a4b998486129c4d28b2916fa207649d8b9915f1201e2e894db029e33f44038aeb103937265b98b7d0bfa29d2629c5d3034e4ae40f192cf19ba174426094dd079a314c9019207002e536c67e83a098a7069c967852d0ad64c4c66e85d32572130492393b5264e537412181e30aa616ec0f78dc902660a1c08391130caa32dca308c52a2274f5416f81c12249372611e8243029e044c08e9461043f55145ca8ac91452273c30a821e99fb488c97695c6900f536ca57920c8723201c7f141a78ba6174412180510a5a444c1c894dd0ad64c4c23e85410a864c7c0d38e8b134a3b846e485dc834f150c2a081a707ce072c9768497020e481a1c8d11319fa474c93d93d30722481a9e9d16d274213742ee8f551785474e67e805108f21584889852d0486174c2e889a505663b84ad78391821a0e4267ed113292a4e842dd91d300a20d942b0852d0486174c2e8868103de33f45919393821a45b2889c52d00a20f4c1e6911329ba4ed42b5847d0a82150c98f93d3154a122c976801f034e0e82889d3a10ac214b411e85d30ba25204090911329824e4c8b6810b24055206a408243276351cca384913a16e109415d891327622b12ad7d4db294e5722a40d3a10b76314c8e9805108f215841e6852d047a090c2e985d12b5e49ec8899481298256d60869206ab5f14b4ae485e32902481c086825f16455206911916d0f2e284c6714e8ba92a2de2528cedb242d0ac6158809514a20ae45344a1394263a2a874cdcd08f93e4e1b09481003605d22e1c5c31f2510c61dd90e908623daaad2cf4507723d32ac3c16923c1556e1cc83aaaa8b482c3cb553f89ba0efa839c6630cca41ca6a6c6631a99547e1e38e50aa130f1ca845405ab4a5512a01d40528063ccaa4dd49b1bd5542601693b2a98715e49d9537580fa0e7a7c2c529005a458c741d159067938de2dd8f931c1a170e9ba8de72b7a56bc29485c3186d157612285bb1f2615744384e0d848a16ec7c9855d10e93826357958e8103071c0404c019c12086c10a8f848abb38dc2ae80bd1c623004706455d9bd63a9c014855d1d0538de71b80bd1d61157629a855ca94f4974145455d9d62157475347238e4630da7c9ce3320c241347c98c011d55528e9178ca329454e068868eb5210a0f24840521f879a4f643c382e49e3f09dc1408f1ea3a738bc81c90491d4a32fc7e44cfd8c3a1a3c67e4c25984a277a298c5290a62474a7cad21f270249fa67ed21f24fe09741728021037e070402a4051a7be01441218cfd28c247aca53815499fb16ec67e8f95047a04ac9ef81f5122247ac9438abd03c64bac9c554a7a8025284a5392e8a92f08f46d5412784da31cc0934f958f86090c7ca93df00a25004a4b53df80a20dd21abc9a506ae265a7cac0510b763e541ba89d29f2b3e54ade843927bd529e172803ea83b204410a80c4a7bf56f4ad795c32b6a0ce43b887e122c64dd671c8f9b043241d281ecf29245d40ee11e820e8b27164c0ab40518f8601427c7cfc9207a3e3c81f8079207541964a68b3b05d22c1a626cc4d20c94836a7d91e8a22b178c20d50cf9c7e0ee471d4c27a0fe10bc84c445f984e2cf2028c45f00a2090c5724e358a864c72572d4610a5a48ec98947e3ab8a26f44ca82bf13ad117e22f85bb19f9127e1168abc88bf014455e812322fa4c72171d4a709e501460aa824305c61f8c0288563047a0dbc6d591bd0723090c9d084dd0bba26941abc28724690146028824305c61f8c0aa8563047a0dbc6d5839106ae0a1c91a947087230acc09092350556561c07193de86af08f412181552b9e0b8c028836f06ae36ac3f191eb07220a1ca8f93a105be2c8a1c8c243050e48d41c88ae5093e2d9a1abc5610ac617442e9822d0566043c083835708be54fa616ca0313860afc4cd40518ac60b8c1e68c2d0ba2090c11e836f1b563b8402889a4985b090c11e822d2ab51f8e0aa91152b99127e161846d16a50e469068c2c85c705542b182e3237a174c2e885630ac2573c0aa91eb048616ec1378107021a0dbc1df828719fa0b7c1c8845f29790e463388391189a338a1c8d04920821f8c82242e382aa158c17191bd021a137471a922e85c7055424f8563219e46f41d181552b9e47ac2b085630ba2174c083810d266a38d4171851d245e5302171c2430b76497432182e319fa31346718390a19f08f424f836f02aa573c94391eb0ac64dd411691bd0ac2158c2e885d3021e041c1ab8e3509d5127eae7928702aa47ac2b085630ba2174c38b83cd06de) (ReplayFast.packedGroup 6 0x3282996d5af26592fe677f82791f110ab613b82811df904a634b8bf1055a04a45fc4e859bda086474255e39c7e05fc6f84d679c02359c2ae55e1821a1372ae7c2c70c45437600a801d2b9d0ea61d490dcabbf2ffc2fb9196abbb01a43c15087a10e424a104c2091ff54be616f93d525f12f9e46283f317cd43e68f993a6987747941b744ab987612aa1afca5905be07041af5099a13210cc7a34bd397a643e2a88c1b9038e4b7c0a94ab785762ada1d4d5110751576e11e95d686a30d443ad55d980fa1d6aaebc3711b560142ae8cbeb11920fd460f53bb88d64eea706c3111c1948e61e09238a7830c2c9e041ff84f207fa894c32d225117d619585f4a9931a5ca64552583be5492385c2790e15138e18384e28c0f14ac3034c5b855e316a255c4ab12c9465e8cb88c4a977573ca5d4d8384b64fcc15585b51b05573e1a995bc9e071e5c2ae82171e055636ae58185030639c2693cd272b1957363448328ab973cc482281811d4932d607189a12a7e0992040c0810551186e28b861b196950f603480daa87701b40348020a1cb1a1c87254198d0a44ca9ffd43b0c5e50f236cc2150db1474e91b8301100d13b627683749cbf506472f5071a3a64ffa835d06b0c5641c2ae4c2c305762232ac8c1212459422e01a8cc09d7b039c1324e419c8202f475e4b3fab222cfa843d08721163f6403c8fa2ab8f11b45e645b38e2e0fa42d98360ab8b110c2158f629e4f070497983e8815f19cc6d580ae98d731ac38b4d279e4e349a873c1e308f605427b3d0e708663d9aabdd57b05994fa600c93e3a7c6145c9f455c182fe3ba2a1bc443286d117622e845b2b81570e52c839eab7b454c1f655af861a0992a5dc02122a652eaad5cb930ab22e52a27cc7f289d4a8e35892a290f717e443d455f8abe0b325ddcbbb2135561602680b2aafb4b7c96e4f278306061473c4b27802a480a02ac055004125ee0c081851e9524a67938f4504f2401a177cb2712f60bbc4944f2b9e560a0413c900a9e573cac13b8f46aaab106c7825475802e07ca254c4a912762dcc2568b76895312a45c784b1127d12a625484b712812f868c78cc128ea04425eac5e317c10a16142834694bf4fc4aaa84dc9203297c53482e9120125be4b78bd491bf0b9c46f4aef94da2bbc1768930aaf74fcc39b40af87d20f9c057946c9e4f09dc1408f26917f22fcac25471908e23fc2f38f54a86f10fc79f46d18da233c2275d1f90d3213aa9adca5927aa0e7a677c29905360b7467781ce95ef4d6c57b943712912bde17c82ed16090b1616294712afa0b3c17882c494bb0d0c62e49e391ca0be44f1492b97660be44a348ff94ba23fc4958af694bb24ac52e88fea4a7082c902925297f70fd45a448d583ee220245fcbfb117e0fc446a41ad835a277a46cc8d907ee31028a9c0ab22a555c6173891eaa472ca4179893a9baf0b1c88b47378e6e0b323d0c7a11bae548c247928aaa9313749f895488327064c0c881ceaab72fc450f9144a9df2fc450f932297c3488424694ef21952c36586895505e22f82aa4c145274d4f4e44e88cb05ee218a8d5d1172356516a1d4d0b907523b4a7a4d3d31e9154fe2f492c485bb073c16e95ac9ddb3bb415655138c8e3222a6fc17f1ded536e45a8bb107ea2e2aa60c8b507ee2ec2a59c3f51699524eab8820ea90341b4123547fa55a091aa3ecb97127e12cc5c750cb8bc648525e9c43f219510de21b8bd2a19710ac8655471aa922cda87cd0d5085e43e2a0cc43f0856393a1f7c3ef048d3dc6a598b5905ce2c6a21bc437087e3dc26e8c237048d2f566e88bd4a7a710dc21f907ea38345141664b1596a647041739319162913ae09184650d0e13aa64bd57b16a5179e52c80ef0bcd2f4e5e98c969e93428421c90808bcf49fc16f85e71ba92a6654c8f48a62f15642e450c18ab246324b7cbd5095212dc4b74977a1ce10bc86044ab92ee12ac4b752e184be0b7c2da94dea4930dc498f51e3a9262f0a8e0cb5305e62592275c68f0d2e13aa89ac0ed28fd2ae605e907a8183021c0604a1f81de29648c849bba26a32f24b9ca1f137607dc55c495b92e621941fa895aa1cb1a3c34b869909d503ae0758268a18f4a4c7d7d11720d90fbe836911707dd30466088c1c9ee310ac8634e7ba5c231ca728ce511505304656d8c09162a092c6084e51ab562aa2709d28f222e0db25ebc3af078e4392521c2571486543a3fbcb3d0fee25422c8ce830b21264628685150a2e2f5ca7b4913a3c639541e48dee8b87264446e82e9132515769248f71085e3d6a1abc2170436384a0d3c0bd262901460d3805104864e4c1ab85bb034e170c48981a70ab9244e028899d034e244a3beca9f0efa025271bce7b088a51f2706c105021606446e993a4934f47044d34dd78382072ca91484195560fe2028c1a72ba2014234ecb2916fa0afc53a466f900e5182028c051048651844204357aba20aca028c1a706ae1abc8e192cf00a2090c4208dd7262e19bc8c286470c8a556c4d2425d82e60d1c12e951280a3090c4208357034e4c9c34e805121d2518234ec6af23860f4ca50869d098e543400d941897334134217905a908321041ab81a717321576a4a855c97334c9c489c3a31c1921060d385bb0b8520c648a82b9128d0d5e1ab8e3706ae244c26e85dd13bd0d5e5cc8913034e090c6f38e152a5e)))) (q (q (ReplayFast.packedGroup 6 0xc0423d8479063601bc0ef80a71806032a053c0a503be08ec032806f25921d1c23d84790636029c12285dd06ca0514a3b86710d762f0c7aa841f06be2c8cab18d6908862a62052c24100ca01bc964813903be019423d8479063631fc0378371000e02946d580a7048a05142ee86710d76277c5ec8bc32a1a32347aa8c890ca65454ab9855924563b7a18dc24500de077c99e91b9079a2d0c120831b06020e844f686bb196e0ea62968566863701bc0ef80cb014609048dc933d048a0dc4a868c3313da1aea053c06508f6135c26e86470482077c1228145055e11e403792c9019646dc18d85530602300c77084a5083e484c1d493f917b62f0c3fb80a687532f0c3fb95628637019403781df0196028c8db92c9047611ec26b84dd0c8e04e4157847908d60dc49e383431b5614546018ee1094a100420f934913be28cc56a84511799029e18d8bcc80cb199c4c280a7048a15b41d48d3f00ca55da1d4c30f0616518210fc4d70bb9029e11d841308ee199c1208985043e0ea40a1813700d6019c12281df0192073c410928b014e54ec37589b5130a050c23b806700d6029ca9d913c8dd715b46ec8b732aee31a2053c6eb014e4af42bf8f2688270904333821f075204dc23e90c921d22614064882109ae25bc5678f97077e541a1d4c245130a199c0ef80cb288e09040a78f3b0142028c23b94d10fc652545be8b2916e62dd477b95770635087e4c2866713a6087c120847721aa019c035813703be03240e786eb048a15b495184132172450c1d489caa27b09142b6913d0ab943560ef80cb288e053c05080a3139653447ccc7e329293cee0ef90d50195261611d89851e760c3c1858667048a15b47cc92f728c20c341858d3f104634ca4d3c56d061e0c2c9b389a71a7d3e664888695061a1a34187830b0cda2cc486f959d1a653cee4e992f7043d27b626383d2930b077ca3c813701923cec23b898510424a2c97b89ed00d6019c064951b028609142b686671eaa3c0c277949293db01ac03380c92a3609142b682410cce4d9c6719047136b2e541618b2a930b3cec97b847728f203240358067048a09047cc80012a4a27cc4e0898511ce27b44f8957f13ea546c35481d30b42184c95892d113693e6679d92f728f2050c0358067048a09047cc92f701920904ab1951b28593e669b389c1130a239c4f8957f25493ceea3c81370482199c23e90c921d24ec433394790286032409b847d219243a44e9806b00ce546c75c8f3b0f2e44d41e64f3b848a15b49b38f3b1d623e6448b817f208d51e633381df0196028405192ed21aa4bdca6894d8a1ab199c97680a30142077ca688b91175617f453c4ef7aa4629d2333cef708ee0904122856d027205140a681df016a57bc86a93a928f255dc5b995ab0cce15742778b0f2a2619b2a3cc14d03be032c050947908ee3b842ee8c03073613bc26194d90a2a146cae793eeabdf3bdc1209601029a077c8dc932501960284af78b4305ca0b12af7c14d03be3bdc06580a1048a4ea423b813921aa4c948dc856d028a02d41e683d32bde362427785150a364fbcb038623226e562ab03c26f29b1581647189470ab2251277bd607048a15b40a2814d03be3bdcb028fa10a325822b02c1df029a581c77b82452c09581e1209601029a077c8dc80cb01422d0c17296071662250c1748afeac1315b47d08f6921e63fcc86186632bfd581e0a6847d048a15b40a280b517223e842ae84592bdd58162b68fa12129580e4118c8d19c558060a692c8abff15e4a9743bd877a2f22ad5c56d2aee32345b95525abf6275a9b3d5ab139d450e1229327254642e489ecee12aed4326064936700ce208489e8211222e145c2a690c908d144f69b3806f03be45542ef80e72a4a44f2864c1df104243222efc5df22a93e3e6ec8f8e8f4f1e9c8a14fa3a08a40347d18203214d57f652c8c5709b1346e83d90951c7e3e7c68d903eabf717dc4ec55f98a1a4f1aafbd01d21b23ec41019056abeb383c71782031c513efe03f839c842707d448894af2446084a733cf552be90d5e1ab8e67042a3efaa1fcc57287d510611a9440abeb0eac5e155f3859246143438328abe314ac291852721b157b61408e06ab6f0a047ae5433a86624b2ad9d13b2bd9285e1d68a16aa5f149c2ca915922951bae67386eb0a2a4bca9a7c029269e56da8d8c0292361513ea9795b29def091477b4fa19f42274a893c27f273141a682a90691e76440e06a94f2a173124ca9d4edfa14e391410c8fa29b17449c5ebcedf17ae0ed485c4af3a59608dc8368af29b0f362c6c34f839f06386a364c52b0d91435696491a1289d3bde8db91068ccf42ac84490830cce391a1e4c3c91da63bec1e18ef687930f2486c83c522050f261e483c721a9449e8938bd71df557be76190ab2106391c84483c70ccd53e693b9448a3df48d48f794f8abdb097c28e4fa1975615645d4416fa146390c10c8fa082d705bc0b552a58b424a929f0c16520b24f84aba4605a5b61812af5cdb5294157a680182791e7d555e13c8dc291ab174c9f748919122235443a5527aa4e555aaf3c3b91bed579624c839aab5f3a147615557aaae3b12880ceeb1ed605fc84b4e659cca3ef410c91009bcb3fb403a8ed4994332848414dad805a37921e5d1350795328680d8feb232643625fdc8a117f62d92647cdad191e) (ReplayFast.packedGroup 6 0x31d48f152bd88fa054a953d1bb048d4a96015833d0eee1bf41d9800f01f5235646a83008cef272c4538a27165219dc56346c180761b049bc52a3a03626147ad50678a2e4fcc9a48d1504d5414e05e805e95e74b2c83694b515e5413e96a8050854f442c153442b8856419c2179052885710fc215904e86831f743f291310eea2dc4001834095a72b4c16f5297a46e0c04adc528da02219848065073997623fa5e4c91103ea050c0a28050978301941234bbfa0e641143309048960f50d412192a695a70c340da81c102ce422a1c1c02d0705092e5e48bc1160e2b4c1258bbea4b3075c9d390e3287647ca921c0651ba148ae1f2836ca43b243487a4cb582ce32d416f5213a19a10cc7ae4a538a561822506ca0d03ee294a908c16f1eb9322692e8c88a3df05c421051698af245a48b151e7a0c63aac81f8f351a86416a150c0e705424d1c01051c7a60e48024d9c305136546e612d861aa0cb549ca984aaf8cc60bfa4abc52d2542467a14fc68f0d0e2abc14f49218d0e0a6c99647f7a5ca2cf234dc69b12ae248435887f69243248483282e916524a1459e506595f21a6c4ab92e50fed369635582c31b4934de18284ad136524864908b0b80ca21824d9c64109c234da490c69b12ae248491795eb127524864d9892f12420b0c4aa4921925e2c2c3568d970ec62014908951512a2506c4a5893b20ca0d5450d894e8d371a6c490892e8d370bdc34d445f91ae117c1618c24a36f06e40e38152a3431f0c55e4f6f888a3dba8cfc56d247601428cac27f29e5450e163921ca27b01941b494a48e471c8c66451258592091a87fc5d12b7943ae19e90d581221dc2038c06500e12c9e06681108df32c9c96a46d78dae4e52006c00d269d1b8601380bd1a7a1b9437086f90daa51a407c50c988762fca85ac52d2143150c1b2856a9f2f082c16394e4812301d439386e30fc23b7404882f104a5264e03f8eb891bb237417c82f71325237646e82f511c11d6634386b70e6d0bfe9be82d10e521d6417f4dad867a1ff46d64f7baaea007c5884f67866e4182617c5290b8a30ba7a3c051048d3cee9ff93f69e4f55dc8754ef180ca22fa6b7c1d7251534fe29483b299771a1c65d4c8583ae132e036943c86a314b469f929f2b6a210c265935f06a25274180856d0ace139c1b585411aae1d6c1cc8ee117850d46ada81e526be132c4218d3f253e01940eb8c852462438c180856d0ace48dc2738351073e150489288bf1dc21c540f7826912522a0a6b4c1c32af114c61dc8530817f075405f4d3f95ae4e8469f86af1ad2528c7704d69a53e2de26abcf7b2aa934feada935f0a5a16ac94683ec99e7454c9d24cef99524c8a676d37f23ee094a674c1ab016e062a333c66719d1329e9058436991b04bc88e4c8999de03aa2e7c5110a1a173a63fc06518d300cca524c3b8b8a16420e2c331038930e60af92968b97176c069925887bb172c3b386ef0f260f740614c3598760dd2601c3c707652fc67d48c351f612dc62bc8226876700b41d99308959f33cc67549b5936a43fa4f6c6a70cd126d64da91c721a526d61e283c31de903a6905921501d2054a4d3d1e71cf5261613c8d6e9087134c0ce482196f6229c1fa8b70903b2e041fa88aa8ed7006400e80708e8f010c059429f853e083230fc9d1139e12b4471418783a2021c0c34547809e329a228c3c72b5d0ac615893371de10ac67a38ebf0302428211dc947166a2e9440d8bb283bf57147b3416f82fe3b52037ccf11f6101ae6f48b9d1c59019603282b1048a05bc0378141028607f44d3843901ad019e7d5815280cb05bc035806700ca077c158812f020a08eca8c42b182de01ac033806503be036a11dd0b5032505be032854700ca05460ef884281bf361c140849a8143126c222955680cb028403281df0d1a165c06f806f1aad037e0ef919f0141032e08e949081430284065824500de15b2065c06503be1144050806503be511c5e88150814308ec05040c989b24c3426e40a182de01bc05080c90562037c065416b854a187c97440df825e0a1c0f891ee819703240b7806700de0284158806500d60904065914f025e03cc0ef946101be20840b5807f1bb20f345948b7d09522072158c24104de01940ef824502a60de409194610516107ca8b9367286241a2065c1df038e054c08390b48193090405081df02de01ac0648cc100de01940ef815302420ac4091811d048a4aac28880eb2a8a4d9cad840c9819205ba052c4db258d028605082cb058e08ec122816f028201bc035806700ae01943a3817102d6032ca7882c509a20292065cb91048a134478280cb226a5262052c9cf165628a449f9367172e2b240e9876a814309040b781df04760914037813500ca0b3406481cf02d6028405294d929e22af4480cfa121451d1e0b781df026a4c2a0b7c06503be05bc228d44702ad05be03281df288e054411d82410e8e0a248df803525e24b243c5850d08a20394a9c91c10e6e1a1c2cb89d3157a05ba3a3c06506e91bae358866c8ccf30e4aa14451a80a484c052441399da539c9ee435fa6ce581407b958a86372fc49a48362819719c4b0140a59202028ea1982f32ae102868a293fd23290196032806f23420294032806f03be46dc06594470142028c9769243237a481cafc40a7a12a3e7c10c8e3e814b090403280a5048a)) (q (ReplayFast.packedGroup 6 0x14bc2b3481799b60534063828304de205c0698825210a339683294f2904b031c141814d19b6205c069826f104a3f4c64cc3c729e5209606380d320ca149c03280c7005609bc16580ff0de61bdc89887e1199232648b148178056400c8088fc3173a205c4b888250af257fc9d9876d0eee05dc80686570b7644c437484dd19924e5411480b5254d336e063828304de336c293866319ca464c6b2802b02fe2e746764d659d3657fc67ac3b91d3d33963318ce51d261fec7474ce58cc6149c015817f0b963f145ce8ce19bfe141ca974cdb818e0a0c66d8fc71fda3a5c0bf87bc99b7031c141826f19b63b54751802f2915336e0bf807519b240742958383077640aa66cc17f0056034c2ed82d1239204023fdc52b005e4cf21d7d0231d4601dc0bf83af0705095612a8e9b203a404c7e2802b076a05fc293866319d909562ed82551fda3f8474985270cc60ed46b2940a84ab464c12a90ba8dbb14ac06985db279d19de6cb8595a91a088a03cc0651dc20534163803305060a24165814700f21f0c11e859500d24be406d869b09a22f0a2cacee100ae01c47f793870ced01e6165814703e23b840a682c70066031c141828904de091c03c876b29c64ab45bc86890b2901e61148ee100d2384c97c80db0d361344a808fd500f20da4af887d700561b7419f92330eda003c0699131044a3f0a36ecf9d2106400c7e990790a6a1b7203cc36d0a7e4ab4066896d1f3a41dc7e9907b00f241e23ebceb51d863a6475f8c0524be4e22364c16d004118de70e87bd1c2d18a671d87bd1c5116560a681470b2d10a63648cc487b7148c214438584520832063c0c705123a0414483db070a031c7ae8e071efe148c78e844d80ea15947b544298cca10fc9fc43db829a0e140638289050609bc7bc8f2f1efe3d742ed862b189247540168e80870b0a2406383db1ebe14b41c2923b1e0e01042b6856b0a5e16547bc8f5d0a563dac7408c370eda1afc1a6844723410f6e71a83858512031c1418f2f1e9a16547bc83851ebe31fc7ae8e070a5634743b6873907b60a343eb8f1c87b73dac63f8e071eba445c78380390d163a021c2c385018e0a241418f2f0b2a3de413783db1ee6109c2248cf5299e3c1c146842887b70d0c1c293a1018e0a2466d8cd905063cbc2ca8f790aa63d742958c490ff6015c163928f259e3c1c7b583db06720e8c1d283b71ec233847be43db8a56176c0f6826f055e1db43b986bf0d261f54362917926e6294c1ed8447089a18a431b87cb1ae61c6411147fb8b2a0dba1c2c289018e0a0c2ca8f790a5a09bc27392370ace3c1c29785431ebe3d747b5852b18920e1461b8e80870b3cbc67a8f730082176c7a6876d0ee61afc3ea8385069a18247b084470cca4e6c7be464b87463b84325849111dd165614480c71eba0a2406390b51d0205342958e071ebe3dac01d868a818f149c79086630ff636b41e3802d018e0f5e74184fe818f1fec6d6802d078e149c19e85bb05123c8433187fb1b5a00b41e385270eda1dc435f87e1012216542818e6d19ca1fec144826f1e42198c1eb8dad1bfe10bc063852d09ce159c2a18f191e1e3c546fc803b069a111c9cd4e6d84de0a24790866307ae1fec6d68dff029a10e478b4dff8a4e182492f88169b5b0a243fd826f1e420a0c7378e790772094c73647fb85121fec73a4ce59e26171478d47fb85123c84141826f1ea60f04786400b817a009436d86e900ba002c8b543d785120a0c2ed8f230a0e0a242938f210cc60a0c2ed8e6f173a0f5c2ca40c785123c8433185270506126c06385070bb616547378f2307af1f9401687750679031e144849b1e42198c293826f018e18243ff87fb0eea1f842ca85771cee205c7a840c78512126c790828304de031c79282531e21031e06382891e42198c24d85271a161f943ba83d7029a36b21ebcd0b0fca1dd421c852718c630dc73e40c785123c84331849b0a4e0a0c73a8f231ea23d4c89581ed065e15dc06383d722ce1f947a7852f0dce33946ff814d18fe450c78085351eb53c367918f0d04a7198c293857904a61f745fed1310e72176c5fe4f199e3210fc7864f218512149c79f8e73005a0f1c19e876d28460b1c1418f210bb607b47a294311e964a3c63f8eff1e821a4c2bc8f0aa8630a242938f3f1ce600b41e3833d24731dc43f092391e15508e14494231e7d1a4e1968692a8470a247398f0b1bfa01d429385651e894fe6304925f10294fde7038e2d0f7a39528e2d1c509d9378e6d592d506e11cce6f18732a6ff16841184da38d52368a9add5eb245d4d3e28b921b04214d2657184da91b3019446c534780fa454c1ce533d81a6176ca1142558502034c2ed8254a66f0a0c8c842678386099a5dec029177930e62568c38a61b0c34a5f45478d32151a985c1e12be5104e23b841285bb1a5416e49218d2e24821d3c04b074d3e5e0238f96a61301fcaf24c7f86d231fa64bcd892b312c5658a8c968b2314a42c84431878e10c2133c1b504cd4b8e00d930c8bd344ec9ad42dd8bd20b72171c54305c50976971825c9097212c538838921ca158ca0049bb93761b1297bc3f707e62e1a978c51d071a551a79ccca919711a0e18386a30c2a1a0a477c39f2bb20e6246ec8dd1392267c17988ee9d5f5634ae58eaf02fe3ce2968cbab0d562cc2964cb8f172e2cac19a893e98eb) (q (ReplayFast.packedGroup 6 0x25242678bac89ff009c2918663074633b47f185c528f634f20d3c1510f9a1d3c0068079018e0a0c71d8e4d1c56198c2e281a70fba1ce44c282d10c6d069e1d184fe82a31d3c03c8e55218a003414481a7127e054445580bd1da9069e3a787e7210a199400685f7128e1d3c13780c707460034141901d01a6069c2678baa8fcf1f34291874f001a01e4063828304de395480e802708121f9c866481795ae13344a147e7a10a3fb42f382d1123e2b5c58247cd8e9e024c86c874f012601e472980931b661d3c00683a3018e0a0c144826f055e205c21e908321863b4c372d01b0bb6198c6ba85271a7a1b7c37286e90e721f543f392a31ac2180c8e684ff05aa185435486330ae61f3240bc0c7004e149c3a7800d01260a0c137901b0b96198c841474f818e00341d1914b0eee1bf4222826f01f9151e13785f4801b151c157826f05120a0c06380790126003236ec21910d90036af883a30e9e205c602876d0eee1dcc3b887390dfa1f543f08823001a00bc22286dd068e17143318531a47a14c2006c00d037a3a62006c0bd074611140064823904606f4714482382fe37dc22285f4902f578c66687fb037a401a3fdc7730faa1ddc37e876d0e7205fc3eb8e9e8e9f38143a795c121291d3eaf887fd0eda1ddc3b987390dfa1ba43ea874f02fe3a843ebc4450db91d3e80790ab1d8635fc22285db01a635844c291cf0c2a294c41382db0cba1d3a0c0c181030605fc77c41819d8a060485447a781a64e322a3c54705063a6c2a38eb5051248442a38eb5074609bc3fd479b874614d410c89350cc6171497d8d5c8c5317140f686288a8f024caf883a300f2031c141826f005605fc49a8e3b2006421484180bd03da034c2ed85c520a63e742a390770c5314cc7e9832d22d1151e88b9105051a0f543cd44e98ab227621a3d01102fe3a8a0e1c1c30306060476141c3a9be429a049c0930a5a150c2b5826f05120a0c0638079012642d41a384d103864e841e980f5259e47cc9d384d9282611fc248907d037a4022248c0d50f4d0d1e0e182430126070c2a190b50a5a01e414182892b660f4c9d090f9068d03d601580f4868f338c78292cf2825070e049852d09d1069e9e6833b21ad03d6013802f1bdd024e0e1849108d60a0c29687d70aa60abc07a81a7264e0f4c1e684c106ee4b3c5ca8b97171e1a8c96187b9100a024c1638ac8834f05dc23582450aa60f4c1e68b9127421584a0984d9071a103428e85ed059618346588c1b13de36945a940f58386124414480c70fae0d1c2a3862907a60a240638079068e03d40bb83a3050609bca098657088a24d440b817f2a021b2471d81a71fa5205e75a8ed51d361fee1298e928c53124422d8d9c8a8f0d1c0bb8547259e0f4c1e693b52735151e23e93a12b010d1e71b817f2a59070e3eb81c3133a4c9c9678947129217dc49f41c3892211ac1448283018e01e429681c30fae09142a9826f05960b1c9d3814b068e24b442f894711c624540ea86151b490d1e9d393a10ac20f4c1e6941309b20d1c1c6840d0a3a17b42a3823d164618a4ab195a68c53540431493830dc248a448b89ee89230a2403c852d0fae0dbc9da8f3706de15ac2a093b506de426c44492dd23d20f4c1e687c307da1244988801f2b122e423ebc1c30a5a01e4141828909ce159ca3b92370ada150403282cb277e0f4c1e691c502724e6c07887d683b7076c0ca47d783de51fa364c5270a5642120e1c1c300fe0f320e1c1c10a5a070c28b851b0f0e0fb42d585668387070c0e0852d00f21d6c3c38b430a2a0c042b5836f058e11e49064079859601e20b1d0af1fbe2abc763407980f20b1c01980c705060a240a68065026a051c3fd81631e0a13443eb867700d2205c1b4911701b61b242f3824720da20944119327087a318c4ad817f2785209621e8c28902f05343fd816305123c1406387d709a201e414194e726c64d7c40b8347098e130459148178512031c0a681630fae1fec78294e726c64d7c01981470cee205c49384d919764d6c4124927a50a4b3c343882589ce355a40bc289018e05340b187d70ff63c14019814706da19de03294a529ce49c20b1c7fb028e04d4032814d00f20b1c0198057018e0a0c144826f055e205c49380690d92058c4b389691262239c43185590ced058e03282af05120a0c06382c700f2053409a81470ff600cc1378817124e01a4364824700ae058c412929310e627cc4e089f113ca1aac69d416380ca091c034814d07460da488b906d079a058c01080cd12da31c465089350c56574249acecb02fe41ea364d2cf079a4d6c49a84d9071e1b22412c23d2526209444e8b5716aa55b45a24825904a232460f95d11b422faa412c8250ec61c6c5468222924f015c49f8b2b139e2e5456488250ec61c6c10e822303ee4d9c11e8a28904b074c9de4817874652dc9d380db00d20124a738463157a31c481694f28ff70f4c03c45f58cc6149c8eb4163828e04d403e807f18b2249c9b1410982c612644ae905880f301e414185e9029a00cc06382890bea1f5c1658147021201f403f93628faf035c21d81fc821313447828109004201248fa94e7033a44d2084cf0502121a6c3eb848b2692087a3ebd3bb136917d60a681f1018e0a0c1378cdb102e3ad47628e991d2200bc29587fb03da176c2bc90652766515c2dd87d70bea) (ReplayFast.packedGroup 6 0x9c069828903f2023c84183ad216a134493e81010dea1b5455c8062875b09bc063805f00f20a0c1d280f520ee07e401380d300760cb47e9867d0dbe34f483d408f84de031c02f807905061b241d280f50bb6009c832907b0b8a414c7ce8629011e41da0fcd06504de031c02f8283074a03d40fc893480c70a3403141f984de031c02f807905060e9407a83ad2106009c0698289017a0ebc268907f01fe34c437a828d0daa018e031805d03f200dca698f9c875f0a0c03c80bd04de031c02f83a501ea0eb4841802701a642d483b832d00760174369867d1fa50eb613780c700be01e414186c9074a03d42ed907b017a171490483ff1f3a1e54314873920ee1f646b043a580be031c137908501a63392141c05f018e06f475a40f581a6326203cc079050638ec063826f00be034ca7980f5050601e4867428381ea031c02f807905050d262948a16850709bc2ed8663050611148c98a530ffe1dd48a583b91c410a0e2ed80d31c3a0b44a048dee81eb01e47128079018e3954222805f1c9209bc66c8df6817300bc222842881270b44076407b8a06156a035c02b02fe172a02fc079018e0a0c137809300be38a40358e2a80bf017c063802701260a0c801807b02fe3a6a02fc0c7004e0a0c049852700be14b403c826f055e111419f87730f6602e407a8349216a11c480543499a3e348422280270a4e0cfc3b686bf0aa6401401d917906924ddc7c485a30a0a14e4a2b84290cba196491d8d8f08d60dba07ac0c70506111401380930a4e0cfc3b680b90ee21f843b987d50d7e09bc33184290a0a03d49bb8e9d069b0f1c2fa40f584de031c14180930cc611140138527067e1dcc3ea805f0a5a42d42a185670b7614c481390c90506031c22280930a4e0cfc13787fa8173111c0638445004e024c293833f0ee61f5413780b901ea198c6a48183069a09bc14180c7088a10a42eb80930a4e0cfc3b887e1205240949cd8d0b20410d36293833f0ee21f843b987d5077217d207ac283018e111401380930a4e0cfc3bb86e91d32401c8e78fc28173031c049826f0a4e03d2049c05f0aa60a0c03c80c704de0abc8088e2d1a5a34bc0138093206242d480e901f0a56111419f803b0eda1afc1d2834d088e02e21d2c4450a0a14e429b945708521a8c32d8d8e81730a0c13780c7202201e4716901d017240d41a38445004e14ac19f87770dfa40448a3924b205e033499a83ae81731114295818317e5024e141901d0a56031c141826f068e4322035c4450cc637a40358ce080f7198c2938e9b1b7e33b47e2405f8506003403c80c704de017c338807b012640648019015088619941de40938a4e02e48198093201d02e6222802f0a4e0cfc3b987d50172401c94683a4817311140178527067e1dcc3ea866301260e9481440938786024a03dd037202238b481590350a46009c0c1842d205e40741db807a80bf0a0c02f901d00be0a0c03c901b1c5640542e290031f8a15e42c787e50dce473c74d405f80be0a0c0638445001a02e48158b7307763a8a05ccb73173a33d202fc0c7088a14ac017800d04de3dbc3b687770ee61e7c37e87d50172017a1d2c5c50a6102e606a9465082245d48a3405f818e0a0c7b7876d0d7e01e41b88375088a003402f90371c5a40ac81780b90676408c38683a51f1a08644ee433ba66a007c3bc405f818e0a0c03c837506e21114017800d00be403c71490070772171436e8bc5292e3e2202fcf6f0ee21f843b987d5088a09bc3318a530bae151c1dc83ad204a3354810400d84de031c1d1805f0a560cec0068093888a30143b987d50ee21f842fa400d8506031c03c8093001a017c19d81bd1c520e8c807802f06e2401c2e286dd1f1236ac1148fc323f63a6219dc28306760a24a80433b8746017c29580c7180a1dcc3ea87770dfa1db439c828304de1f5c1a380f5888a2fca05cc44708b24de480f407b888a0cec066866507b601ec25f405f80be129c33880c708860a2405c8665030606744b5407b88fe175c210405f812601ec02f9083018e024c0bf8ed280bf01ec07a805e860b10f4013933c81eb031c0bf80791bde0c1400680930f360dc46eb8e8680bf01ec182800d012601e406380f51c76017c75a4305a10a0b4e144921081db4bbc4c2407b80f602e60638eb50126420c84280791c7603d4006805f86e241ec2e280bd00be3e74047cdab045247ec7e9407b818e01e407a80932be200341d1828304de023c74d8ed31bde3b546438ed10cc610242e58ecd087a3b3c1e683711d9611642e2807b266a4e6c02f801d269e3a1a047c0c700f200340498283051209bc05c93f721ae40741e680d301ea57c41d1837506e2431405e82d30cae03b404741a78e722612076c0d72426122c22c841b266a146c00f80ed034e325a169c0d708124334245845908364cd428d801f01da0e840d3c3e5252102e6063807901ea024caf883a305060a2413782af0cc602e46bb8e532036172c861843d0dc905462bb8077239a47dc3bf40b9812657c41d180c700f203d43318ced09fe3872006c26f018e00343a784cf034e054483d86e11d6901ee069802701f202e42ed80d303da171433180270a461bcc37b86f50df61ce43f086c30ffe26142c68603060a0b5416882d30a0614242bb85730c4a189c6ae87d100b201ec35e44cf82a2198c00683d3102e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x549508fed1bca023c80e8cd922e601ca047cfed03d64214adb8e5527c63ec401c8a1f00bf4334909833101aa361201dc06b002200349018019002e2f44950803b18ce37dc7128e4900ea017c73495ed0a56111466c83831c5a0e8c72b892111aa330c93c8e6080bf01d41e284410a560e0a01dc05f216a00349018019007624849b5806b0022005c2968065011e0c4c1218239064a0c8c2739477190632241678a5927ce56a4aba83a30172452c14082fb0eed02e676286c91fba111403a8382811f017c006806500764dac901801500324f8c2968921216a005c5e882cd017253bc23d841f018e139c1809477048e3744135906d03824d7c52c83a105ca480404783d31ccd031e2e885d30ac2187464140b980be003401d936b240600642968921216a01ac00880230ada53749da91e90c9614ac222914b0eee1bf407d80fd001e0a041c18ec48077003490180150a5a483c05c856d29ba00ea05cc52d00be031c2b3800d25424ea49018015241e0c04abd8325196e1504a3b84e700ca42d40358011002e2f4405c80ed0ce20d449e081012b522c74266844512c904069888b431dc2240c43080bd125103b62968567001a4a849d49203002a483c180957b064a32dca3b80110032005c5e880ed24a211eca5e808f1eaa2592076c1db253a561a063c05f0a5a00349018015241e01ac0088bd1048655ec89d847b01724e84a82950100ea23fc0ce9549074614ac1d940b98f7a3a8a02fc05f17a254045e88c4900d60044295807985022fca02fc00d24060064490806b088a14ac05c805f001a2f449508889065600449018023002e01e47de8ff9214a07a401c807505020e0c6c283a3136a331c06a88d5198643da03cc4450a5643246b692a50502427c1d180df00f2443205cc06b00223bd4762852b0502432203cc8d5198501ae00692a117a23d742958f1d1d02381c2268f5c802300345e892a10022381c740806b017a3daa035cbd100223c745e88011001a3a047ae92a11c0e480c011805f1e0e00e436b83bb1ed5017e0069203002a14b4907403b848655ea008c00d2406006400a852d241e00442b6908f263a537412182cd0242419ca6c4011801a14b40c08bd1002244049018015241e017c032803b02ee0064950806b275251dc03c8239064a11ec1648479297a224405e8ec51daa3bbc14080938a5651ba047c47b2a9213641e68387168501e629685670a82139ca3b800d24060054907806500320b346e881c108f61c54900959e80d714b40069203002e090c2e885d327420b3423d954909b20f341c38b4300c70e34a2d405fa4b63e9a01dc00d2542017a008c00d2406008c5e8803b0492540413c80112421017e9368e48807700ec0069203003200545e8852d254210f402f817f24220a041a38df71a3a14ac9f1876d246651bc898800f1dde067c8c885eb05320b3c74b8a59044e108c2b8917d12f1017e00692030032005495083471c92421476286c927c63e9c01c868b212d00ee77a817f21490036031803b00d60034169403b80d6003404580c700f2009c02f80d304de00ec85790b521a6209c69886f5051a1b5488b8ed51f6200e486280bd00b900ee03c803b065a01ac00680c7004e017c06981ed1daa379435e86df218a02f4044407381263fb2035c06304de031c02f8079004e0046222852b27a1003602f85db00c6031c13786630172017c03180c7001a1ffc373808b0a5a01ac2dd801100f23a4c0478fe2801b09bc063805f00c6022c296806b0b76004403c85270cc60c1401385530bb6034c0f6800d055e182430184450d52159c18092370a5e150c0768d63020201cc2b985bf0b3e3ecc89490ac8203149c16a85750e1501ce07685270bb607b407a8c3d0e7a142c2bb8fdf007607b407a8c3d0e7e1e04365834b26ee01cc1ea8613073a357c6c740f5860e18546c740ed865a3f7a008c52705a215e44c2873b0e4e2dc400885670a5e1c2a035c06300be09bc035857917fa03d2035c26f018e017c03c852700c6198c013806b088a4cf2035c0d704de031c02f8079004e018c0768527001a3fa47498d4302a201ac7f28fe10916040426b84db09de371465d8f7a8203122c045800d051207949af8109039e13c41a884d481db198c29384430306172a045c05f00c6031c03c826f2be203b40b1817d011633647f6408b81da09bc063800d00be01e403195f102fa43643d390d302c605fc01380d303da0a249e692131bca069c857810108b242ec19790c50e1a3b8405e8fb1011600e4a0b41a784de57c40b1817d1bca05fc01380d303da0cb401d897d0d8d05f60b1817f01a6111492541638bb6009c0698efb1daa11141ed924b067e02e40be876d0cbe29f40d340edabe2017c2ed806300f2031c137866301da01ac05c8ecf0f4e3b4a035c66302fe01ac17f91d1087a3f9a076c0630cc6017c063826f01da058c0bf82ff23a23faa0b1c6630bb602e476940ed80c6198caf8805f0bb601e400680c704de058c05c8e9305a215e45fe80ed0fba163c2e2893482c7198c01380d302fe350c03582ff23a2110c7f28fe902c63f840a8c3b502a1058e2ed81ed091604040b181f9088e4cd420d801f0a360e7a0fcc533065a1b049bc80730ef61c3c1cf410188b20cea07ac7dd0b1d023e0bf8d3c80c709bc063805f00f20a0c1d280f50bb6) (ReplayFast.packedGroup 6 0x1fc424492730cf618fc31e8b1b261a41b4a5d81f513ea01b42ac84ed0b8e14f428f916681932d64356832125660abc15c8ce3108e219c570407780ee03246758b54819301dc05c83f519d62d1405c807719d62cac942868708f603245ab84b30c72057c04f81e3264e52dc339837725861efc3da8709102633ec5a780d719c6211ca8790c681af1a940e88ce9031217e433480f314da16fc1bc80d6819301dc05c80c907ea03b46328ceb16a101de05c81d1013e078c00083a30ec61d9c3af87ad0e8a1c1c03b80c907ea03b49498c650ce616dc1a18b8f16a230541c58de108f633ec86e830305ee129c6038ce90c2617e4549952906f22b6415c811905261b3c22b85e1279203740ae87a481db01945f2881d09823782064cc130982031e6f08b9280ef1d843f487670eba1c1c3af80650002057c31c84b3258245fc1bb86732ba21a8c03b885116aa2fa418182f707b247fc3e5861122c901de20084b303a201941fa881d10922d1423d928505ee33dc343881b25fe33a401580d523f20cd403b811717c502e699394b700ca218c46488cb0192230c0699321113a4f4c06380b881a7019445540b980ca232c05c88628193019446384c118ca378440e40b980ca02e2063c4b30c72057c0e987670ec21c1c3ae87e919ee062c960848713da17e406a8678813f4c9ca5b80650746032443188cb118e20bc43f80c70b420f5404f881d2642378444e93d3094e130467588c30ece1d7c19a881b0e0e468c67b822f046200ac067803d2675032699394b700020e8c06493211bc24a1425384c10d420364069896912ce24c447a896b12c60fd40ea85a10c7225641aa89610c26239c3e582c31a09034e06c92850d0e1a8400081d101a62d646108a411846305c1fa80ed25660c8467188470572543c57040ed97da0d54607861302be168404c81d10ece1d7c3ae81b323461f2c8ec86410d9a12144fa844b0ab23692069c1d101b24a1434286870d4200040698c1316a228e460a83f519d602642d08be50ec61d7c1aa8745180e184c2fc936115262c4ca878ad90572046414986cf04924bf2069c1d101b24a14350847b03c6057c31c80d310a228f45aa809905ee206c67592ff19f20cd405e87630ece03cc089871b0eba054c9608487055e45944f8821d0a6a088a06cc3030612288a069c3f50c72074494286870d4200040698a3f146a288c1aa82f719d64bfc51b875f0b7e36a2069c63902be074404c85a101a6338c42382f72a1e2d1455f835509c62d3a069c09902be07440698beb10aa2d5c1aa92b310364bfc67c8335181a1d9c04280cf022e1d7403b92c081a7168404c863902be074423d81e301a61c043af818919d617e40798b4514da0d541bc8b4f01af138c55f40d38b42026431c91a30f6a1b3c3e591d910224b0424386130c2a4e4401e80d90f12046a064d327296e01945cb8a29127e2e5441f8b93013216840e886a3103a0fd4632947d171e057c31c80c916564b24acd92b310364bfc67c87670ebe0214067875d23464b04408803d00ed03265ca86a318c22e34271931b1591031e9938065117a232c63288c30c72031c46083551155031e03288c710fe168418493271196232435194b710c6000430987cb0ebe22ac99080b999d6227203bc32f00ee0df2047c525186d022e0458c6d0d1a1a543368911061a0c3c1888c8118f632ac63b866305a225ca045c08f01ae14ac34686950cda2444186830f061602e46ef8d590116350410b82b3285a04346b4408b81164e5a05cc3c7017234649d68d55239a198c3ee95ff2262334c9be914d1a5102e61e3802d06220c2c05c8d010cc6019412385bb07ad02e61e3802d0af230ec05c80b51a9a4c5205cc579078e00b4188830b048e16ec2c8408f80ca24440fa808f06160c44123805101720dac3b58bc925420c3418793b504da0a2a05cc08f122207d40e4868d03761a64188830b00ca165c123805118fe4a8423380b9122207d402880330d1a06ec2cb80d703921a5418681cb061e0c2c0a98069021a54a491780c91646323c1e989a51a6502e655e81fc811f0c3c185800d059902262bc859080e73cdc2d6861b2a8101be356953480d709cc9b9405fa2a60fa201dc03b00d6499c76a8fed210a0abc0068011007601ac039808f203a464405c82d7219a17647ae80d5242605dc0f590d900ea00ac688805f0de61bdc37d87110f3e1b8c3ff840f0112337c04b90d3029a395402c80bb00de1d244c740b9a4262982047c073210a3fb4168806b02ee00ec7ae80d31daa01d401580f90de644c439c8c31044d01ae01d8f5d1fda4214006806b00e6023c80e82d102de23f2047c06b00e600ec7ae801121b200348c890cd01aa484c047809501fe18ac37990d30e22053472a806f26d101ce01d95b7210901ae52c82cf00763d74842801121b20034291828100d601cc80e808f012a18ac869814d0272395450f90cd01aa10b42ec80ff21ae1bcc37d87110ffe182432b806f059a090cac590e709b101be146829700dd023e01d8f5d00563b52039c985281a1ce401387f91caa4e240a690d280d7179c909403b8022003401d90d9028a4dec869403b801a46f4842801121b209dc80e803f0b9e3ec401d93190282395410c8a9e8077003407180350221004601d800d17a24214adb8ed500d6004490180230032)) (q (ReplayFast.packedGroup 6 0xdac98941d980da01a47d5915e837f001421e909883333dc45368a6105d62a6a06fc1d90332037a0cac47b29b1037e1db80df06ba11ec23b80650ed6107410994b7037e07640eb8195234a3b82109c1d901be52dc109847b2aee15745b943b781be084c23d856c86bb4a7c06f847b03b245b400694d884e307546d242138a161ad41ae85d52baa16a4a5b8cb301be11ec0df827128020edc0ec80df08f652dc0eb842304260142285c1d703b21ad41ae85d5048652dc65980df08f606fc1389401076e4a7c0a681371ae2542c9328ee1134a2be47c78b2905d62dfa211cee1001a37221aec1d903ae499465980df08f61ad4a6e93b5253e195417d931c84e316ac64591c307da53749ba424ba0da2f020dfc0df08f6075c23b81bf0a1613bc94f84c5000e09c40ec9266837f037c285847708f64b2c26294b703ae4a7c277835d20da076403281c102ce09c402481bf155611041f1850f04562f2c9d541bf83b206fc0eb80df08f6142c2778477253e13140b382710092053c15794b725960d7483681c108460fe47708bc10456311c2b695770aba092a2a3c691163a1c5a1aec35d06b60c440b391e08a1706740ecc0df03b20644a5b847b021a17746e441d9a96e037c23d810b020a04341d7915303b213142a38fab00fa142a2a3c01b0736142e7708dc883b3019406f810502160ebc6e9880f03b2091a20ad2a90829104e00a801b2bb9037e06f92cf082647121daccc7076a0f1c21390b28827142c06f8069191a104a285cc8501bd126e0ea94b088274b3c032814104ab477412340f9a74e059492c40df8a8e00cc0eb85470aea050403292c724ca0abc262929f296e01c418794a50116010c209808f001a4a8428785111e0a41641ec80df04860b249b38d8b0495037e032915116e64a8424d8cc71b0e037c28580f904a915d62a381d70aea071c0218153021601c22bac547258e15d42b98d128aeb005400d811f0326457a2b9c10b025e0402033c1d7038e010c05580668ab73ed4030454d821a53622a3d0f9021a4a7ca6c435d800e0d7229ec687248d14e61b2807706d6014229bc53714524b3c51d4537978228a49908a3a8a6712fc0d2424b84962a02298c6a52681120e54b8483183d14260a694950a12146410b852f8a5e0eec1e38fba8a5f3a341dc8e888a47070485c8aab0a361d6a285c50f07460f245558d8a8a132fc410b85188a0b21844a583f512a5022e045867689ff022c9b144ed8116182a267c08b24390a8604582a0899b022c46a44bf81164cfa24bc08b132512160458d6e88e3022c644445d8116422a226c08b2881112e0458ebc8887022ca9c444181164f82216c08b08b9108e04587a08823022c865440981162f520c9c08b03250ffe0458be087d7022c88a43e981163e4a046c08b01190f7604594a684e3022c13843db811652f21ecc08b2b590f5e04595ba81cf022c07343c3811650821dec08b27dd0ede04583ea875f022c9d243ad81163ae21d2c08b28850e0e045938a809f022c02740078116001a1bec08b25310d2e0458496868f022c588433b81164a4219ac08b25150cbe0458c82865b022c2f14311811649d2187c08b24e10c360458cc08617022c89643058116453a17dc08b196d0b8e04591e885af022c92e42d581164932169c08b227d0a66045869e839f022c0e74293846a5212144c08b28490a0e35a8d7a84632e0445583f316e508be63c91aa843b480c00a904e8413304c6108b551036259a0fec00d065107e604585b90bc5072e0e394388393005c89741bb80621e2a0d3c1d50b3e026c1ee8d96831704346894183aaca26920c0c54d041105f6045810502160644679416fa2f6441a0b1c08b0276243208dc1d103a6019444c41018116075c9ac40ff8686511207ec1e3226d03e6291862b087a48cc9308bf3019a195c0bb802100d25012076c5af18d503761f283cc81b3075c06d40d785020f1c3318ce08007000c11340b9801a173c0f9409f801a0a2a047c00d255501de2d592932b7d001679f8f4d000a3d2c7a2808f1ce500167a68f45013e37f400292db04523c2c73980418a521c8a002c09f1bfa3d34294832b1dfe569405c8c7f1ce63d040168f0b008215e419e85910eda1ddc35f867d0dd21b1403b800481733d2c7a28e731e9a023e91c808e813f3d342948e73078e1ff43bb86e91e8a473c785407787ea3d12000d32700ee4b3c5cb8077047a078c03b930309824b3c5c78077013e036405c81e32606129c3e18477259e1ad42dd806500020e8c06b85d50b3222ac0e88b2b172a1a8c31c82f719d64c043b3875f0eba1f2c961917f0c261844426916481af02e404f80770f8611dc2359327296e01942a980d711922304439889d27a6518a06bc077259e2e5403b87c308ee4b3c06b86131719035e05c81d10aa6027c03b87c308d64b3c4e78da5165503262d582e3191502e603b92cf296e24fa04fc24300ef01dc11c809e80ef02e404f9327296e01dc4b48967126225ac35183f503aa24fc4ac8de1250a319433984a70d0a258c1bb80c906420b0c47340c992d61d9c3ae92c124e6056c172892280ef02e404f81e3264e52dc1d181d100ee2d6461088571846216435683f5172e2fb46f0847b250a33ec9498c650ce602c42db84a70d0e1a146078343182e0ddc309815f01921d8c3b387650eba) (ReplayFast.packedGroup 6 0x37649a8868080cf02340978141021a0194075803f240e042c06f8243091e01a40ec850b00ce4d4445f8f3a811b04349038129011a0dd4247408d821a04a40eb8243021607cc2869207020a04c41b9911f02ce47140464373821a481c1b9804d02cd0dce00d8131021604340f9850f05a6064c197c1692506055e1d583d10d0104a6075803f020a042c08681291ba6055c09882cd2282168a0abc10b021a07cc286920703ae055c8cd811f02ce0dd41b04129821604340f9850d03ae019412381290b260142094c065048e0434075803f240e0b340b38dab02521d642ea416786e65362075c10d00ca03ac0b39207048e5284962416782ce04341648cb482cf0cbc075c167020a042c08681d71ba64b1416f92eb0c9a03aa197c167020a042c08681d703e62b4c2868cb5065e110c8c247d9a36646123ebc52b1805094e13b82528fa3146ca7d83bc8f9f0e2c1e647cda672316c32f41a787e2069a3e5c6a921811b7601486dc8d2707a434947bd84fa3c7a133c1c104cd1e9e00b92e28f4b14b491b40d1848a03423d0c2391b551e6e0f59168843f0e8c10f47958d6650fa3c6c2c31a891e2e21c92448f13149461d444182d211023c0c313187d1dee1dc8c2e8ef311ac8d0442d83a233a20b5c12102d50a2621682888e9f095c15247499f4241821c3c387015d1cfe20e87968e7708cc1d6473999ce4b2c028422f845e41b2248c43309211c8e39c8a030e460e04a5c473994064b944eb472393ae280c06f873914064b94391473994061ad494289d68cef284c33b91ea8e47275c5018a071416271c47682f700ca21e467592f50ece2784383875d1bc21c8c25389f313fe1cce8bf843319ed1c8e2608c6511e227a2387c1e128a1060e0c1899685630ac405a470d833a02d2369c19d0da51c2e94f8abc8a63162c29847098cbe10ec31246f7812a2cd417989468cb70c7c958865a8deb552cab391e28de71584a9b46e5aad6197a371d3e5189210f47ae4449806652aa207c5d9084e112420746e180ca23122b3d1530042159c38b46df897e54a22d6c5ad0b5216acaae93ea8daf4b54a3685d48dab4d442b3c07f039d0bee29682fb0acd1b4e69380b48da3158c034920e8d9f2f9c5e140a588f6037c05246c7866e322c9c340d18b5a16ac8ae40bb817603422a4cdab0a920fb2360c09f2af51a7e032935c8d333164a7c4081a4ee020234ac24305991a361c495a885bb0b74171468b8d163472304c06529c5019e03385728a9b15340328155036a0c3a2a6c033006a0552247c48f0a9a344a247d5d323ba1824247856d1201123e0f083290d0e4774247460983c20ca434384670c124774a4f8abd0cbe2eac4e98943175a0aec1788acb2a1e2bfa304d1dd293e29e45d682f912851536a4f854c891f2af4233c1230c12119a22cc995137a268c46889b086b71164a08848f26da01341d7425d88b2067ca07926318e60d6c1c9825c8d171ddc36d8bbc8d071b4440a467f833a380c05a4679a6be040233bc06900da4c1a334caab039d19866588932865f1a1c3478697258a0cba32fc65f20a110468c784108cbf41bc294915720ba3ab48218fcf186e00b486a43b7876e1faa32ec52921d5196e35586a71889196672290a70436411232ac2652a7e09a2325c3250d75190601580271bd90ade43595c9056d18f684b8661212518de006920284c3098404f46278c4e331a15bc87911460adc449462b879a3b8405a45738ae60362314d4951d563f34831904d00ea34fa313c62b17ae4ce2312cf331ce200b479e8f311ce23c242948625078e4352312c529067a3ccc1dc8f348ad3175c26e40098c56002214ac1f7102219fc14a454b8a8615a2282ceaf01690a9e8aa83630a960a9a25ec66321e102d631280b5129e2554313895511ca55cc4a984bd016a253c30994d5101a1da428284bd1b2e2c2a313c46d129912f625e8505925e189c4a844bd8a0a255205ac93b12a212f405a46278d724a1449d40b592aa24bc4a884770f8602d4282c2c311c902d62828cdd00ae019443080b50c4e252a282c5050c4f0d5449d450580ca21844a982af1b2e1d943f8894b0a0a4a5447240b5813602d46bc8954816b0f5405a85050c4b2544967893a836b06d4687418b801a062a30ecbc32b8e2f6a30dc41f1b9a067a305c1e102422f3a304c0650246466c8fc8153009245440d245e387863c122f0c3ed038e119a2ebcac309b1172e0f192ea85330a642e581548b9f43fc98845cb848a4e843b585ca85333714086810f020e32ec35782451a2a0a643238db500a204ec8a88175099d172e1458cbb245e55947d645c38b86172c47082ed135d172e17988de8b73005400d801d099d168e098911c878b0f1434140f5878a03d2068c3c501a1165e1e28a6483670f140d9458f878a1b3a2c6c3c50fa115d61e287ce8a5f4d54ab0450b82160402027c04f04211396090810089c34eec62593f5087e3dd224bcbad128612e45c8448d83c24d4a243c0df231d116e17d856a882300c403843c5992236dc2088daf0cc20f146b144119b6e10446d3852709ca353c331912b1b2a2fbc6b18d25078e09dc1298d0c8823358c01683c729d90cb619684112442116c2468298878b13844f583c5087e520a211c07d092d0f7e11c926a876f1e343da83df0cf6121a1aec73310210bae2978bf08427))) (q (q (ReplayFast.packedGroup 6 0x91c9498301073908868dd81830d0e4a12071d2a10c6e032a02fc56d0a5a023c8e9928f00be3b84032836b2542062c2ee830128ee34ac6de84dc80bf019402f88bf066e0da41b5929325b601b40d680e300be019419b81ad06462b5445f8369252628cc0fb836b00ae154c11087190e864d142388bcd193a048c65292b488e3019402f833700da18da191c05f00ca0cdc45f836925260dac19191251972187432f432380ca017c19b836906d632e40d6861d0b450646191847080bf017c0348b7880bf019445c8191254200cc89e81070dbe017c03380b500ae07445ec8bb713be32b45ed4191832216e6019863683234a842dc8065236e172c123852d0a7e064411b45cba54200cc2dc86d3202e334426e45b986d615b22d1c5a300ca22fc19b83692526181403680e3917e4a4c15782470b722b5409092350c16144c07195bc8b730aec93745a3a17e42447728ff121da00b432e431d863a23ac06f8a00863b28042e589b90b7227e4391861313e211b40bb85a31f820c7415789ab024218d44fe87ab01e648b44ea46358e4627c46dd85f714110c7639185a3138a1aac0bb85cb1f8226e42dc89f913e2019443b81d1063a17dc3b38a090eba36ec6c689fc8b9718d450485cb0e4518d69978a008b731c8c2dc8a090b9717dc4f845b983ca28022d1c6b9250a27522c7c9dd05862f1a181cb3505ee251a170c0150036081488d41138b4614f42dc8b37173e2c145d989490c2611b40af85cb280a0c0c5d8811300de095e16189d88227100c3b187670ebe1eb43ae91a30c2e114c61c8ad1035e044c31a82c704ae1d3c17081f526fe28c2181d4051766184c59b830300ca22d40ea823d2aa228c41618271277a02642a9858f0ebd172e59b8bb30d56252403288b502be11b4309830303aa172c5d8823d13b228c498782710bfa02643af855314fe163e2c794012a1e046456845cb88da184c0ea878d13b116e629e85b900ca313c67f85f70f7e2cd445987690d4e0bdc987453d88ee14f46ce45b98bee251a2d1c38129b1164e11e92d88a8f00cc0a495cd295514c62ee90b91dc1146679486b30cd9142e6d58076899f5484613441180ce1042265c16b26c912be31d9185246a1834124874d0b19121636a83cc85ab073c16a91ee888711e420f44418ba648da1b9c0e300ce0442197c5db04ee198c5294279801a02e400a93e884e737bcaf39188842312ec8bb40ed81da1d6a0f2c47715c5076e65d8a7083b31ef483841a38dea31d20d0c1d1010e14c20cdd1eb250e172a0c7cceb031e4b0a0c9c06722d906460f8923682130b1c7fd40a181be0284537800d00ce079490b8c8501be2cc2050c067274e075c93280df16a604240ce84d3167a06441a8826f21c609f413b80a11e0a1e5c0a6819304ca0a5c6b389c2832713f46e140a184de02820c8c0050866111413f95e920fa4cdc81c410981be2d4c2ff8b68814304249fe80a082fb1ebc3778453035e068c06141678976068417b933282cb244c6f9951f1cd10436a6e923b0cdd03ae08682cb05920abc075806703ae48c412180df00ca059c0ce935f0992134c93292590896053423c848502fa0dc488b8165032238dc7008d67017a1c8c43d899a8323304454a4165925202545838165133505f6180852d06ca560c6e3416586e2445c11c809502ca359c05394290a6e283454b86631a71059e08682cb059203ac03381d72462090c06f806502ce053423c819d24ca076c9af90e32a92112c0b4841d06a21acc33683df0882151c77088bf1252266c6b38a8082cf03ac07cc06701f1059652d888b142a1cbc5584129a4ae112a086c0eb00ce075c265916c81d7019c075810d0516019c03281d701d645b419486870c124614932848f01be31cc01994a5263d043603380eb22da123c09b81d706521a1c11c810d29ca0aaa086c1d701d60ca4344806500ce45b412180df021a04a449484490d3d04a606f8a78821b1dac32a40eb80ce067407584d305965362085c105000a09dc796410584f20a0480740eb83ae0b2c033935f0592499422582430ada037c03283371252562c28c8a74811b0acc32f4067821604340f985110a1e143403280eb007e481c08280df00ce12bc56b8671197648840c8808d028a050416991f922a60e9c9a38737048622fc8e28ee10e163c9a046c10d00ce19c40c8810b03e6144403284af244232ec6e28ad70a1a03ac01f810501be075c3e392e9011a0acc8fc85b9099e197c108861d28fe376425f805080cf042c08681f30a22143c08281d700ce050c0998145025206440c9808d06521a140b284c9268e46d477094552a9d059603381290266064c06f84d502ca4d447d5416581be04a426a83a3021604340f985112442075c03381450a1a38340c8844302fa050c28792072be203ac01f817700360e840b281672bea07640cd8e311c9638ac70e8e4f04fa299a0eccdeb1bce266c1398de88337387c1d941679cd6394c7118df500ea1f5a0b2d5f102ca1df4af88de7004a059c03a83b32bee54749c2901a82cf30047e841658efa379c10c821b1f220ecc03a8f808253042c08681f30a1e075c0cd8165065d02360a28143021604340f9850d03ae01940c88e0d08863d1a033c10b021a03ac08281d7011a04bc0338129020201a4a6c4129828200fc6e9816b056605040e084cf00fa) (ReplayFast.packedGroup 6 0x44a05fd4e9250102a61578ae5017e02a459a94610fc608f4a00950f15d2091444b8121055e28847048099166e18ec06b8655058a24b4394815d0b2e1c0448e85f71652000459840d7a80218248c240bfa8c21f8c90d8121055e07c479b810d148650042ea8d9f230a1ad43048655058a035c4e940a981522eac05482c313a502a606f80650152518415787e30e7a08ec16189d911c6554467587670e0e1bbc18f89cb0976021c216818d017e03cc385431f8bee000211dc1d501be2ecc18189470d4e0c7c3b387070eba08ec5be8001097219a43998ba48cd301941418c65257d08ee5d986a703aa037c181831f0ece1c1c4a38087123a08ec8b78b028153518415786b1253e019409094cb03c64ae499384a709861cf43ab8b7d07ee0fcc5d78b89238602a4a6e93750cd11d5e35582c31396238c1fb808713aa514c6a889b08e7b21bc16188b28e574a2455e472983a2075449647259c0202f471b4713939a21bc47195511396021c75b4473887211ca388c85f112e22d40c788ac8df701941874221a5260882360c6d50741160e55e847d0cbd15d630a8574885f11142178f62853f0a7c782814d1c0209142dd85831336221c6b380111c6e02f40158cbf0721160e1218f0509fa1b04166829b216a160c98f46c19e0a05346b386c08b07090c7aa85d30ba215849d08563059a054414d84cd0b06193c6a944fd89fa199a14fc23d053e1be42ae429f84863c140a686c1047a154c6b3829f292e199c92480df08f63824a0246c19e0a1b044cd847b13291b062fe872289fb09dc27e871c8ccf54b40024665847a1e92318cc29087230aa301c6290c4912f68768ff104a6409a228c02d0c610ed6abb906087331144a8e419983324994423437387320e6c287947485ff135c9e084dc85fb501c5b742d1899e361c2b942b98cce0ed4a2c42759cbe15ca128c28706e506f633284bc82a3147416b86c081af38fc10d9094817351747198e11042e396a015cecb218a41ec7f180b91ea600ac49a81bd202a05646a1866302a242f406b8cec837b02e47a989351d9600ac7f1907b218a09d49be872b0df64f1205cd0c51fc615e483d8ecb006a056433180b90c6e480c826826f050e40549be82d10bb62ff439487570ff21cf417e86030572094205cc035218a3f8c83d8ecb218606f4826800d237e144417f9015017226b401f8fa9051a0b3c76e87250e2633c40a08e4c85ff198c13b82d10bb60bfca048177164d06f686190c520f6198c0ac8fe30af209f431681bd202a08062ed8bfd192906f6861862d20f609f4143809481af42c45f785dc8177111406b403b855e00ec7fa90f31ed607ac03a80bb1f7609e40de902a81773dbc3b786c30eda1c44222832b004a086401c82010d06448c3ef86bd013202ea3acc3f326551d36103825926991d064478087106224b2372c41100ca00c4038804719a21dac6e2947e82eb1dac187915102e9168e15982cd0dc910f663185a3087a3d4a38ed5e904ee1c7238fca1103ee295a38ec2811e451bd653c872d06ca4a4a314c6291d5605fc81f467b847a18120e6ccbd039a1f4a185c59f061519d604d85cd8b3e46649664505875e041c0ba44838b02174c17182a30fa112061df850480c33ecc030430b8d52173214ac05117ee1952126cca7086e0394270404b8036012c0ba83ae841314b491d41fba5aa142c00d8b42835717747aa85728353464439b40c7818e19ec24140c78dea06a46058c1f063a0aec33d8c210e3a19d44b38b5519d61d8c3a28065118e1d7c9a281fb163e1d843f4874b0ece1c1c06382f70d46214c0d58a59162e18ec48e82db164a09348c3879a83570c7437a8c1f057606a4605867b18421c7433a896716aa33ac3b18745268a07ec3b3875d00ca0bdc46381d110a2304c10492c322fe120404391648353306460f831d0dea19ec61086a30cea259c03288c703c611dc1c08b55018e0bdc67587630ece1d7c3a2870723461c7c0438573000206a467c80f3001a4aea0d4c2bb035606a40ad8d79052a0c2c02b957d0a6d1c7e9e5818d035603cc969805726a51bd637a871d8702306237acadd183e19ec61086a30cea259c5aa80c70dea514c104916f162d1c2e02b8cfc8deb19ec61080c70cea259c5aa8c1f15ba1a8c03288c703a2021c37a8a43162d1bd667587610fd21d7c3a587670e0e0bdc31d8acf05b6348c64d91871ac21d048b140c7894e031c60c467b98321ac49428b928ceb037c60c466f8492490232ec0670339195603392168c6b19d433d85cc8b9713842ee85728903063c8bf848125fd036603380d88b4710e4631458fa5ee20822b9cb730a932f0c2a493211675152603288b70626163c5e192cf03c611ec5e2956f048e506c5da85b701622b8c96380a50ce6234c2498393009e34aa0cbc067032d11c6034806d0ae5118603384608647078c23b9352809f08cc975804e81e3047407842218416012c2a440a9819253a2037c0671a25017e2b6836b00be46ec032824700de02a494286890f4a08da037c7a5006618dc032856d06d6017c8dd8369048e4a4c02b855306463b8411085a304461c7c38e86ef0eca01bc59f8b39113218a408d91ae80df01bc45d85cb177101be03784708b97531c0ea93bd17bd168e18e89db10e2531c4df447181be02d2191c56d06d20dac02f91bb00ca)) (q (ReplayFast.packedGroup 6 0x251c17b903e80e70f4c035cbef0799012e19282cb05924cb201dc0090e9100be11e8605247500a60de863c803b090c05440098b76000c00e8009005200ac01683c70056164428185791fe63f3431683b08053002400e823d20c6090c01495d7015100a600e8009212e418c0149427273900a60198009003a08f4121906321e6382401494270e46085c7dd804701b100a684b90f300523eec10b94270e4500a69b28a43284e42da004c029003a43cc001802b005a08f42dd802f1f2e05040a68fbb21da1b8c29a8008805f000c014801d1fea01d484b94a1245e090c879802b02b200342dd8e5d005e0ecc36e81771f7623fc13c927e805f00740148e5d212e52849178243001a000c1d18ee1005e07cc287803b00e6019c47f402f8052425c0158159006a3dac880844500f100a6001802b078e056401685bb00523f5c19e915922c100a61e38f84803b14b4014801d233e16ec001801100560f1c31b802317a2022478980bb1fad007611e852d0b76000c2b0801d001a00445e886370df200ac01183c70b2215c42e885d30486054200ec23d0052014400e92070a5a158414395b3005240f40838035259e142c90292d5074e46e48aa808129ee482c9ef806700960ebc1c684930a6215240d18976803b00a40aa847900a21be490292d5272646e400e920b05161bcc1378159005611e4967852d005e110424181df079a53f2014c23d0052050c2e985d10a5a023c950824325b61f0c0c5829900d601a42b086770dbe3b841e685730d3613747a4406b80524a840a187c3050e174c2e8852d18fe53743959091062a12f2014c5d325b64a84296808f00660914145802906d604940a4845b24320c3a014c5d30a5a023c95085d107ba0a2c96d8c7f006609148db875b087a09bc0ac802b005e116c8a8802916863b842b9402f8b76000c37985712a123dac8808bf28053091422d91510ed64c4c2e7865304d9003e1e68572800701ac7758e950af23aec75580291d96024c0078e79221e464c331827d0a023a7c3fc87ff007e44c43ba82cf00063312007c0931d763a547758eab1d9600a47748525005e09ec19f923317e61db43b9800f22621f545b8910f05e21402049cebb1d2a3bac69a85e70af23aac76580291dd2149488784450cc609f473c803f04023a7a035cecb00d6111421c8e79028a3b92035c00d00523ba47658e951d7601ac16780931db206442f4807304f2143c28d85811d12023c5428df1051a1a0a0c8c06b059e3bac2bc8ecb00523ba429283a306824732049ceeb1d96198c1a4407394b2019400685e904f20dcc1cf937520da3db49ec91c30d220644123406b9dd615e40f5800d1d9600a477485250656464c74f8279232200fc7448ee31cf214d42ec91cb1a9100a67658029001a2f4431b80111cf2005c00c844500d63aec74a91930cc615e474f952f04d209941d18ee10a36570a035c02917a239e403582811d7501ae1468ecb00522f4473c8637002e0044006806b1d3e0a6c03985070bb23b8c04a85ef2a5e0e8c2ee8ee1099a330a039cecb00522f4473c84450c6e008c0088ebb0cc610a2035c4451b7100a60398ee31d5600a473c827f1d961114295806b0a8a14b41d38093240a1be46d591b90a3a1d6c2b88eeb1d762fcc331952f1a4e0e8c770848b2abd024e332806b9d1200a473c8eab0a5a07341468093024a37c403590a11dad04962968212812707346e68ecb1d5600a473c8e8901263a7c13f852b005e3b94345862f1be223349508ee3024a096c90541cd9d5600a473c8e890a5a07346f8803318fe3aec12085d91dc63b2c7558e890126269c74f42419dae019413f8ecb088a14ac017878b1dca0dac0a48eeb061e198c6d88a531dce1fe43ff86930eea15dc8a58ed90746148a0e6cecb1d5600a473c80931d3e14b410a868b00e63b9477181cd1dae150c1b2825c839b111429591b10fa5024e13f8dc080e73aac0148e7904fe024c765406b842a0732014ceab1d9609046f8806b1dca00a469a843f1dce0d6c76b80731d121b6474f82870c3501ce903828700523b2c755806b1dca10fc7738d350a5a1e9403985d3065900a67558ecb048237c401492071d760a1c74f828f0ffe1dd4662428f9d960cbc775406b848237c4765852b1a3a10e431787730faa481c03582871d3d090676592a1028609bc1438ee51d3e10e43178607051e0a349478e8882cf2ea49fd80651162021c189824105220bcc1748a7b1602290ca30816709350a4612093fb00ca22c404392e702cf026c0b38b868483019445883a30b1e059e18e81e327f62ebc18982c3178202c40b3815b25264bac7d7416780ca22c404381d302ce2ec406384b728a64cbc580423b810e1d620f3c23b175e09044588ba313aa0fa45d8929f03ce25145bd91dd0472074418f84b1055e28b41c0931b018e29ec56680f70ade07dc0c38b010e0a1d14337829087d30fa41c08a7a87d317fc063431f82ba057c5808a59174508ee06394e1176217dc5d7418d81be1aac18988e304761a3cafd86470c92274457e861f1362517c67c818d01ee1d7c4ca874b275e512211dc5f70dd627620c6c1d31a8d04363a783e881fb0434a30818d01fa078c09082af050e07c491a82050d3254a2086c6090219063686f89d2821b518403280a9055e461434b876b0066374c6e840d79a6e) (q (ReplayFast.packedGroup 6 0xf471485db0a4e14b40f68e3b005a1e2c0c08e430a76152c71e40cf9c7e02de01085c51c9100f601e8287006a38fc9018e491c7600841dc8ded005a1e242bc8e1a807b38ec6298005049237b47248e3f1c760ee48a587770dd21db489884450656315470d8971298647b4aff8cc9272a05ec0bc82d9016e1d4c3a881b30e6a033c9bf803d0cf9062e21c94c283030cac9138d4a82cf059433f4153847a0e0a096cdc51b3e01442a2852d2079049e8c78070820b0af415f872281ff27bc60d8b5304e2231207dc087127d039e09080930ca9035606a88b481b3075419087670eba36ec6a884a901b22be440f8b7681b31d7437780d9127a2504681891e81b3075411d808728a62bea02ec6af2b1e01740ea831301520c843b188050ece036427d805d170a01740ea831301520c843af80bf1722274c8d186af0cd62e841e984d31286366453c823d041248bc515868f0b4a559456540d98aa61bbc004824501b24c9c06f823101ce286c4a38b7d04762e22073cb8307e62dd206ccbab1722286c5cd405d83aa0c4c05483210ec6201435785ab238648bc323805d01921de406c8e3507d90366a6e855303724dd499280d91756184c5cd405d83aa0c4c05483210ec6201407386af238648bc34785ab062602a4091855304120aac02e8e350bc1039e35791c303aa0c4c05483210ec6201491786710c921a3c2a985ab276a03ec163805d0bc2049c8fc8409013d017623b80e700ba2eaa07dc6af23860c4c91786490d1e0b3411e8209298a04b40d48b91028a0a7a073c46b08ee03663198baa81ab035406c8283175903665d38bad01aa26744a480d9095a2e5a06cc0d5133a00240ea831301520c843b3875d0ec61eb45d980010f8611ac23b8b9f103e100c07f811281ab035406f8bac81ab2dfc4a480d5096e2e5a06acb7f1292021ca298b0514b207545bf831301520c843b386ef129208ec5c580d509f62eb206acbad29d253749da80c926ea14b471a875a80d72dfc5be85f716e5017630a8aca808354ac18c81d5116500e65d48041128a00e4599816716f62ebc06385f7264e2ec2020c0df175100e60f38ba8804f01949374021a156420c84a852907723b0c01085bb186e1dc43f091631fb5008684190950772009c76180330a520084032803918d218248a8876b21123e943c28c37211a1db435f86c507aa20849ae83d30982477464f947e8073420c01c90a3212a14a40108ec3186e1dcc3d993a308e500e60138033212a420c1dc852900420d9c84480391fb615e4761802d08a230dc3c2859107ea1db484686bf0d8a3e9402392d926ca53940a484cb030201f41504039a12a420c1148fdb00823b0a013d0831fb614a484a83b91c8e1ff43bb86e9239e3b0a010cec3212a00848df90830a3e3f6c03a856501b1008684180051d86008484e90ab078e47c48078445004e03cc1e981c30e19009e03585728043009c7239095210642ac1dc8039208e023c286914b0eda1e7c8c18447006610cc06a9103020a053409a81472146103c2b99089079a01241b186d500420f940734039a10603548ca40279d86009c84183bb2129009e06a9083232a411c8a5876d0eee1b6c37e802708660cc4a7980fb020a09e47d281e900721af402e80831d8504a69d1872281b3050472340938126525403940938126075c0339264812701bc049823d29c9024e04981d700ce01bc122823f056604848c281530fb21a1c3b5836b25ad024e0eb806700de091406c8121246a46140a987d90d0e1dac073915d06d6470a039c06f00e6024c06cc2430565024e049806d00d2019c03784e529ea50048c2823329c9024e03981d700ce01bc040809304860acc09091552579024e03381d724ca09143b5806f04ca09ac09087d90a2e164a039c0d9039a077c039865d0992024c09b82450ed6075c033806f0102160c0ec80ef19de09a409485170bca072a039c3d3010201bc122876b00ce2a543cb83cd00e62a949da818a83bf09148a880670066457a0e6c067039a46dc23841cd80d201b409b80670cf103660338c8501022de2037c06f0c1201bc023806d01b101be0378067190901be122876b00ce075c93281f100de4cc40e6406f832201ba0e6d3b504da027a0c8c2450ed6050c304808103224aac28894011c12274c8c2850904d2062caa7419183e2050c145803300e2010c1228c69010250040c8875b037b058c05f41918bd64c7a092c6af0cd5046684d8582817f05bc004408183224b3c0408009048a02fc9da876b0f86050c23b862524160494a358572817f53a40c886b50baa16a414985a70b325754a0092cf010209148a880bf230a36244538a2716fa2dd456395070c2604641ae4191a59e0072040d2cf048a1f0c04083a300121ad4770831708460e7457595950a1e116a0b1c2431662274c5d582c302c608f40c881bc82c7090c59889d317560b0ca6e93b50b0609148a88dc71b261dac0e6814302c64f74a738dd5079507366c981cd0a5a43920e6c12308d201cc14541bd84862cc44e98bab0586500411e93650b0607340de818a839b050c09d8466837b0f4c1e68bef1e062e420c8d401048a454409091850a26011c1078d9f0a2a325c67785828317500412282430ed60024974828b056604940a8c1d914f10496141800125761cfa049c245010316ac2244079966a) (ReplayFast.packedGroup 6 0x4048fe84dc820316ac6cf810881c70474a008a710b56367c03692cf00f64374071836707ca04042b48109a3fa177430e82b081c7038c00f94010b56367c12192cf00f643741b6814d012647f452f85dd03061202071c01f047a50042d5806d21ba4b649b2850d02124aaa005c0bd00161e741fe407b81c61ad4357806723fa038c35a86af00f6019c26e407b8b56437407186b50d5e17741a486b706621a1c538833f00f50d2603381a2867f019c5358b23020e4c1c250857322a60ebca08843680f7177400485bb1d82420485485d30a5600b419e926900421dbc82287890d8618b403d433180ce043c8fe84dd0bba1a02071c5ab0baa0b7419893df00620da409d80e321fd0cc62d58bd10ba9008e1d1847908f6052c16e8243029a00242dd93a10ba6174400686370022006401183db053e1b840cc803d017a3ad4a618e9080cb019430682e286333b849cd85dc84e70cc413983c11ca90b760a18145026604fc0288545063202bc03b850b0a7202c439c8053222e316431091552a520b7218cc143028a01442a2813f0266019c0798349020e043c19f8f5929ba4ed41d7815b06b614c405f8fbf016a4c0c23b82430236129c90a835d073e213c34d81890e061d8405480b502360c64594439f80ce14146a884da86bb151400d903a86b70f3436a87868693050c0a280510a8a019c8c7903a86830ebc09f813300ce0f341e986d50926141219fc14300ce051409f847b08f214e40288545021e041c7ac83af067e0024096824306820f34ad183d28683137459181a3057e411219fc00902e63544a0884d9043e0f4c2b9842b057e174c0fe433795564d1c1d7433184e60eec8c44315846a2f0215ec5730d3602d454180f7000905460ea8150835311341d240ff862a0af41f881a880cb019407f40d580ca0352020c06500810cbe0328710865b019437a431f80ca1d0218bc0652b090c56032858e861f019436342f780ca1982174c06522b909560328254857f019422f42bd80ca208215bc06528fd0aae0328746854b0194aef42a180ca1b3a14dc06517f50a66032833685230194a6d428f80ca3942146c065298109fe03283fe84f701941f7426d80ca0ada134c06511ad09960328c2484bf0194ac9425d80ca2ffa12dc0650e590946032895a848f01948cb41ad80ca06b2122c06522a109060329138847f0194658423180ca52b210bc06510b5084e03293e6841f019495f420180ca4a6a059c065016507fe032882c83db019441541e980ca22120f3c0651115077e032888683a7019443441cd80ca22520e5c0651101070e032889a837b019445a41b380ca229a0d4c06511510646032887c831b0194457418180ca23220bdc065113905e6032887482eb0194441416f80ca22320b1c06510b905460328864824f0194450411980ca228a067c0651149022e032889e80e3556c1b294ee808b074c32d40438042086c01e403ba07241247e48ccb1d4900de01b803303e61444032876b0c1200ec9858269011601140a691dd02a100ee019803703e61444038804300ca1dac0678045029a022c30481911ba21a5c8c282b304d20764ac595b0806f0114067814d032200cc0388037008a019463480cf029a022c304803b23ba274c28481270d3e3e84a818118824f0194022814d0a8d046601590db1ed23ee40ac8c050a76366a01dc119007601940938723139e26f4437818d28c1049e08c808b008a053401d80df006601c4021814900ca0c3c8a88c690c12091ca408dd103e216c44e785b52806097c0ba87871b76124c3894119808a00ec06f803300e2010c0a48065061e454406786090a12091ca408dd103e216c42da825f02ea36ec3c3806a807700cc038804300ca033c022814d0c12091ca4081f10b621a7c40394610075033e022814d00664a84296856d0ad616a40408065001252ac0b1816e808b022c019806518d21dac02292a103e614440678119024e0b3465c95890f86037c9b38ae3108e0082093c11901be00cc0388043019e13fc02280650ed645440bc4119806601c402180cf09fe01140f9850f00ca1dac8a886090232049c07581798f2a5362093d4810f0e14c45bc41198066033c02281f30a220194634808b048601c4021814700ca1dac1668cb92b122af454a8f2b07b23544a6c40cf808a4a840328c690116153424781e3019e123c08c40cf8c120194a40869f0fc6180a022c03300e2010c022806501161824006854d091e078c0678247290207c42d8869f1576518430140cf811600342a681e3019e123c0328c69023350040548118819f0034032876b18d200cc2b690ff0379022e20881430282123c09d806700ca04bc0198609050e07c4038830f054a010c0678dd10ada091c34b869125c216d40ba85ed0932022c1e883ab09ea2694abb8f66819f0504040860900ca04bc14382a518d2033c0a1848f006651840a18141091e04ec033812f0b06125c23185e701160b1482240cf80ce00cc09381410286182403281f118d21b9481e82991976154205bc03504a100f67248ded1c3638fc1e0803d0a4e458c3f28775186e38ea01ece3f016e033c002803d1c5205e47078ded0c8238ec72486c91c360cac7b7857900ea07fc3b641798b761e92067c5bb019e14b40bc92371c1d05e62dd80cf1c92386c2bc8ded006a480c1378bd11c5e))))) (q (q (q (ReplayFast.packedGroup 6 0xec7e48ea520920214044402f847a296412185bb0ba606e40048ca3005e00dc037808106d60afc5919495007e197c7e48ea5209200b40c5402f847a06e4296823d00a21514902934b05c600bc15182dd05150b0e5ed82c313bd03163848074812f025c0624317860e024a138cc1b13de2d4c37082710c26302217fc5f906910b4e11e8212835306a411b42a7a5a2035459b42858d6a1752059c07d01650936050893282cb078c0b2422d854e445a0dfca95124a06fa113c26f0765071e07582fe831301f418b407582e600fe7e5802b20ae15e47539495207201d4293803f0b8a41549508253239a3ff43f282870dce1dfc312403fa0723f2c2bc807522c61f743f291310dce089c9be877f059e3ff401f862482e738e470c949b031205cc31241899bd638c405d803c82e702dc71382530079059609080ab029d04be07584dd0459046e3d08370821b059410d83be81ff07443f940d9859208e492940ab800e05148dd8007008e02ac0a280df20ca2b8ca0240ab801a001a023c00701be011c05582cb0ada55dc010869b265e2c3a055c007008e051407991bb01be078c06c82850155036605a8a7516fa057c5bb84f72a9902ae1f480b5007206cc77b86ad19f1011e00381450f85001e0038dc923ba3e62003c04719ba078c06f810f020e001c09980ab09de04bc06c83370afe145428d83bd0baa188c08680ff21720ebc96f91dd0749043628a857f2b7a0e4c965810c81b304bc0238cdd01be046ca7482431dc20fa42b9801d03662dd45be806b0d56036208dcee1025e477419f80ff02360ed2097c00705ba15b2055c0ab0702047e00e811b81fa2f02074cbd3079215ca055c107008e33741df80ab083a36ec03540ab877e10ac2b94007a58e011c06f819b19ba46ec57184db28c25254003404783c600c437d8143248e03840a0812f0062078c34480472b7a01242b340478d721ac434380310102078c06f80ff09ea000c85c84db02e202ac023904b230a0c7a055c6b1006205c402480aa800f001c0f184f701571f0c035836d00be0dba003d2470d0e1a14344811f000e0d4c96380e902360fec38b841f038e329405580af2a5235f208dc57309260f941ca848b05a654a44cb8c4c81d3047c9638573248e1ad419f848b1e09001e00383610236145c28681e30ae63c142f180e9011e4b7208dc00706c2145c08f92470d0a15cc90a824d09f216cc249839505a654a434e8c4c800f491c35080df016a046c0f183e9002a006c024800721ea1e0c0ad8173055e03cc34d83210ece1c1c0c48285894e4b1a08fc1e309ee01ac96392470d6a1a1c35080df016a046c1f484a7023e0abc19087670e0e0a1461a83630a1a023a142c0df016a046c0f1841307b20fbc142869a87df104c6ee8006823f442c0f1918507de017c8f2811f24a90fbe2b993d70a2e26940748c4c87d30f7459443e3829a02021eec7f72ad10f6e03e84fe87b3078c2438412879729bc53683cb25ca29a21e5d17314e50eee754805087730afc00443b395de0b9c17989228477074411d43b191b22f72064c00b01910e960048bc0873f090c2b6439780ce4e9a1c4c40d25e10da66c195b886bb019c5284351801a16e41a8435b847a0aaa1a8c35b00ce10541ae835101be075c033920300460674918801514bd0d7603380df03ae0c045e083510d7614b4332947726be157a1adc3070ad90d268b98c1a867f19cc5e04331847a02ca183c00d0cba037c18384d31b9d0c1e033935f274e037c05f865d1082019c9d380df017e16ac32e94dd1b3e4fc217bc3070ae908fe1f194ba82a308fc0a882f6864f500c90a842a81ff03fc01c42fba86e2a6216bc6a90b8d0ac61038bc0853f107c90a809e84c7507c317948e84c341ac316862f21f908b62ee86d28443445c110421d86ce4a4a0e1d26b00a1039e16380e683734a8410e418387e2070a0b3c42f005504ae2dc800909ce14b4004803706d614fc8db87a502560024921412b801200dc1b5852d0a7e31fc8db83ed2542017c14594190752150418087a505f6487c193918509d903b60048e5900be43ba071c62d0c4901ee005800904ca325c23740118022024caed40118ac611e411e812b002201440348369193a4efc29994c8802311e411e822d0ac605540da8369193a2eec3288c7305164aaa005c00b2742060a005c00b0306158c2d590dd241d002e0c180ed01c6090c967807b0b5643741ea80510c6e005c008800d001216ec52f8167033a1774a38800b03463b020c1c0e3047a575c1ba85ab21ba378c6cf80ed04864b3c03d9549033a17740d189df001a556476f40ed81c6090c967807b0b56437442580ed047a0dd4aeb8de3029604e4a5085ab1b3e00248fe81770cf24d7c66b81ef066a0a7caf886e1033227bc72080051ada5472076c0e300f603b429c815481db158c2d590dd241e003407180ed0a36158c12185ab2af604062e982d681db158c03d86f301da1a341b292dc81c7090c03d85ab00da038c2b186d106d2476c64595bd29ea04041c486f304c20b34131957a8203038c9d0807b01c60dac967810109ba172a080c0e306d603e2071d40114e216ac6cf806d259e01ec86e80e3287656f48a994bb072e0d9c1fc92f3072a13fc26a80930211038e2d5940114e201b4967807b21ba038c38b83e703720d9c06d85ab1b3e) (ReplayFast.packedGroup 6 0x2d4c60d93bd0ece1e4c11e95a080bb0054a0082af230a51ca004c007003a0f4c1e6801528020044a0984d913de01741c7800906ea3c14036806924d254a4297808c80130044003801d07a6504c00a940108de27bc391800900c6050c032c55d0c5a1e5a031c015003a002c1dd4009800e00244f7801107a6504c0a681450e4a05e202ec007003a0f3400883d309b20e3c1c68015280201eca33405184663bb2011c23d0101005600a801d000e4b3c008806b07a50056003801d002a158c2b08388802b0054003801d0016146c011814100d204d40368147079a15f436a84ff00760e8420c80d1020203c2011c01500a20224011851b003a001c96785630022002c1e9941309d6017461a4023803a0054011800680a3146c00a8007003a002c028813902961b041e640518a3600742b1800b00a20e8400d801f0ba617441a384eb1869014600e8007259e00441e7864309b100bea0892210c324efa00ac01d259e154c00383cd07a6090c017846b05ba11e400a806309160142031c243005e11ac00e800705ba11e400a85d10ba60f4c9678553002213641f595eb0f2e019200ac5d10ba6001c00e83d3079a4b3c2b0856300220054031806ba7421362031c40d00c501463cb8270805f08f400e800727be01a41e6800b01664d6c00e806d000e0f4c1e692cf0ac2158c008941309b20e3c206838d092650ec76d82e30de60c142f2816c802b007496793b080230054008824306a10056003801d00220f3400583d3099200bc1ba837103ae118409c86d518660e8400a850f001a07ca017c007003a00441e6800b03ae01a423881350daa0cc2008c007003a002c1d1807300a200bc1b88011221500be00383a300e60a5200ec243047a01bc035801d00fa00bc003847d21d218840fd82e280df01ac037807d0152197a037c07d005e11ac11e849e80d708f401b801d00fa4814028401d803a090c049823d00fa01ac18b824500ee00bc0038583280238241e691fd2826136424982ab075a47e2035c01d00fa01ac028823d03de082c00d835d00fa01dc00e812d048600bc26c8a5928c20b140374093805e4ec200ec07700fa00bc00e858300d602f407390e9000e525c2ef84c7012502f600e807d005e001c2c191551b9a188479c91f9070e03ba049c07d1b9a00bc0038093195207742eb4093805e504c9914089824a001a040c2ab09fd01f6006806a80ef0f4c003406b80d600bc003807729ba4ed44ab852d24064fcc91d824300320b8c39b83d3229209ac1a88d5109b101de7048243005e29e401782ff054d01ae34a8037047a070a02ec0150c6d00be35a8007005e470c9da8c6500122674993824300021f0c23b83e305ba032420d83771c0238dc05e832e805f1ad400392b9094e0a0c02e87c308ee13cc99380090002090c4ce801d00d600bc2fb8b3500822e92035cbb3166e1aac06a405d800e1ad42ea8599294200244ce93270486000414187c308ee4ae418884a7015200bc02e87990083044c1678161058a1efc3b4804080bb2cd459b892d165e2cb435180d6805f1e642018c6e800f00bc770805d259e2f6c03b80071c11017602e806a80ef2f74038c5f70ae5017600386af2386090c1f480bf00ba1aac5be405da59e090c1f4805d036500fe77981451cfd001e01f92cf007e02ac01b80090ba61744003802f00e23b840a5857300ee0a247008e37017a06ca03bc02f007e00dc19180c9000e0034169920280e31f0c01fc03f17a2001a01fc5d30ba2001c017800d0a5a3b841218071019200fc05f819d0ac231f415e40718ba6001c0069203002a08f436b8009005e01c471a830e80e301c434a403f800e00349018015007e00bc06491e5017e0dbc9d09548807f16e4003c24300fa5284a0080770102024c0a8802f007e18ac02b83e9000e002c00482bf04d201d49de87670e0e022415083670cbe01a40368057018a10ec21a861d249e11bc58480e51f2a0442044c05700ea0db40a18625088a0a8203ec0770102024c0a88007001600241328057007e0fa42a983b904d216549de4077800e014403e800b00124b3c15f807680fb19ec1ba4077800e4b3c028800b001211e488582a106e22fdc16e86552806174ca7e403f801200bc3e24007805e00fc05780bf006e001c0b2922303c6054a01fc03700a100be017800b006e00fc028949700fa01dc017407d805e470c01f802f001653a435b80a91d1500fe006802f001600fca7485ab1b3e090c183955920ca2de201fc02f0016090c9da94dd263a38d4006852d0c6e15142a088ef2af600648a482e280770f6ca1d402f805e003411e803b00fa084ca17839c807700bc006837301120e7428791bd00760cec9848493035500ee3e1802f001a02241ce850f06e6193c121803b0372065c00691bd22e2068ca38803e837302fc017800d01120e7428781f3002a0dcc121803b0916470461a4089805e003401d801700fe480c19d83750f8602fa01dc08f0a1e0e747df83da805f00bc1cd803b0102024c25f808909ae1202044c24301020ee201dc02f047a557c028402f807600bc02885ad292e0dc4044410d821a0f220c5c9df0d36010a044c285017d01be03790388077296401d406f8b763f247529049149e3e1201fc5bb1e924e047ec90811eae42a201dc0810486002415f80930b76525401f80b50d36)) (q (ReplayFast.packedGroup 6 0x7e6e2800d006618dc00880c7001e0c940119285152a27bc60d8559021500760a3813500d2023c288850d001a00cc50f82d5074e007400f8cbb1b8a4f0439b401f803a002407c800f003e0c9402f82390066051c0348135011e144416a81c1001203e40068c5102ae00ec05984170211007e047850d0066051c03481350a220b541d3800d143e002431b8247059a0c6c1b6401d8066051c0348135011e144416a841b0842007c004808f0a1a0e9c006955b038200cc31b82cd04724ca40404011801e00cc00484e11e0a0074047800d0a1a144403480f9026a051c16a81c1074e004420d84212ab6007c2d18239199e076c0404011801e00242688f050bce00740068033011e144407c850d00d204d40a382d5074e4cdc008801f00ca0b248398eec80cb002478284e101f2168c1928ca300bf4a14a094011811e14341d38f0100663c1428886370c62179c00684d12b12374caad8063064a328c3be80110ab217f4121401d801e002400e84d100ae031413e8f051cf6027c95093990c61007600480f900d2003c01991b71e0a179c268812124f648b4149801d03e2287c03292e8803b182c0318f0524f6081c0da84e103e60a2c90d874d17de005426e400f828204ec0338069016e00cc004805725f2017c0e492a102224aac18681a52be20384286850f074e48d4007806d047241b400e82b307420e7403a8c4d18be0e8c19c80c7108e1db40108fc9209241042ab81c480db0c34915827e801f02dc0a0923500ce00cc08880e100d207240d280090276003c8dd949f06521a1403684a5199d003e00482b3189a3764007405f80d200cc0a08009017a018ca88830502e21b7c05b92f900ce032c1e680cd00be136c65d8dc50d62099c168869b0c4e0ae458c40cd87a20eac34d8f490ae5032e03480330282002405e80632a220c140b886df016e07c4a7c816500ce015c06684d712de04b47099029019603b2066c0690dbe0f3205ec0690dbe002405b803325f2050409d8067237608e4a4f81fd09961a1403683cd2bc101b601984a307a20eac255805f04c22c347d140658d0e32ec89988fe801311ec0a6806d00120874031949f01d647f2004c47b029204dc23c8143029a01b41d1836b079a0f4c36a81132876033400480f100ca02f2004d5f10056000c8f3842f1ab61dcc3b887d50fc2036c137827d0042002400240dba4663dac1a6800480db06ac077814d025e0d9c0a1806d026e01a40a4847b004e15cc096821d037a065c160862501ee036c05a41bd825a06f41018063293e03ac26e848084070aec56a41bd82d6144c12c95bc835703bc0a6812f06ce0daca4a850900da11ec013812d05260b0410e82212b7a065c12c84ca81df04bc23d80ee825f0534001802b025e0e9411481bd20c6352c3b69131035506f61b3812f074a4a4c1b581bd08f6080c298873b0a11080e16183e8837b0dac39181bd08f6277a0dec00300560f1ca1341ab99923f32097d49f025d05b635987c723ba50aa097c14308f604ba091d2930749044e245939b266a146c30040cba0be080c7db405d822603c2024c1ab017901060aa810f21e900c61328b370062095c5d9403184d6099459b8bad01be25240de80391b2e1d8c3b387ad0e0e09c402e816d16fe2ecc0008c65174e12b46e58a7f00622e7c23684030c26113c1a180408063078c23b81231ad6337495d853d01960124018856684e3099459b81bd0072365c3b287f10ece1d745d680df129209c4a0d83330c6a2e2c518827b18ca19cc5d38377172e057c256848884f709c41328b37037a00e46cb8763100a09ac3568bad01564aec5cf8b9714362eca135c1bd04ca2cdc01c82af04e2506c5c580a904d628c413d82c7218d09ee1328bad01be50140104271976613a401c426b84ca09a6114806284cb462c1c08bac84bb01bca5980ce8227044c25c815284b7521c06342559362238c1768994800f001c1af4251800e0c52127c0070561092e00383a8808b001c0224039800e00e2123c00704950916003832c8487001c38f4241800e192a063c007018d017e003805e847b001c18e4231800e0952109c007076107e600381f8841f001c3d24201800e47120fdc0072485077600392968387001c15b41b9800e3e820d9c0072c0906b600393668357001c15241a3800e0a6a0cec0070531065e003828e82db001c1464165800e09ea0b0c0070f01054e003825c825b001c7784129800e096a092c007276d044e00382508203001c27340f1800e091a077c0070359039e003824081cb001c18040d7800e08c206ac00728ed034600394148193001c34f4027800e009a05fc007041d02f600382008153001c2b64093800e1aea046c00716d502260038aa880fb001c5b2407b800e292a03bc007156101ce0038a4480df001c5b6406b800e3102031c0071781017600382908047315c35982c906f900762e18128802b3ca4a75401185de0252005c52922b62002004d127207d001e00380151c11001e121801d259e00740048011000e0f4ca098015280211bc1e684d909260e3c005802300c60d6c1d64023803a0024008800707a600541e684d909260e3c005814d06760dc4026833080130044003801d07a6504c00a83cd09b2124c1c7800900160dd41b6824f00ba008c00e8007002a0db41a183cd06ee00440a8800b189a) (q (ReplayFast.packedGroup 6 0x33c06f893903a22d6423d92850d4211b404a8b4d04ba026c65685cd005643b402d837b0b790256022801d07d2023c5ac8b6f08da184c2ac8de109822d8c94286890d0e1a8406f893908f643740278803010218cc2fe8ac5055e00bc8c2819b015e1b7cac8404f880611b43d487b5288a20a41a1837707cd007e2fb8b44803b011400e83a30149007600e801f03c611ec06f8045012a4a149638689012e0fdc1d280b10ce6234c249804f03f5025e06785f702f5025604a83f703050256354808f0ab2025c04a858b097617243f687e9193629640e6805715d9025e49c85f71261025606780571699007e022806f018e17dc00f408f8e46270c02289c90bee270203bc34f024501d601b8e1480e3076404f802e80cb0f940c4405f84221fd440c92ae80af08ec3789294805f017c8b98057008a00bc1e591bb08f600c202fc057005e0f2c8dd847b14ed00be04a8057008a00bc03b9173018d00be03a805f00ca075402b8045005e01c45508355151e167c6c8899e80e301d404b9371011e01c467587670eba015c02f847b250a378434384c1017617dc8bf8bf5152102ee8b98a92811f025c02f806500ae162c97a808f12120d54482408f805e025c03281d50626015c022859f119e364446e407580ae011403a80770bee031a03ac09700be019402b80750bee241c97a85731bc213045498069031d01d603280751b2e00bc02b8045153611b46ed899e80eb015c047917300e902ce200914480bf017c02b406580ca015a04bc0df00ad023ea9989988113016404b40818c2a0aec2ac94d480db19ac2638ab280d30ddc1e6405780d20f2c02b9533133501a604481df133601a402b802f012a08e450785a101321f2c3fa87eb0dde468ca0e406983be0744075890a80af02240ef899b14f2015c017802b000601a41e583a51b2e08a43b387650f261fc403683c71a962a0c3b683cd22620ddc6648475151602c4469824b012a15647f9406d811200bc4cd9317012901a6044802f03be08e41648081141d015e044802f03be015c0b9806d141e168403483cb03aa365c422875f2346204410c899a80d301b4507806900ae022401781df133608ac040ca550e5e0252036c23900ae01a40aa846b011200bc0ef83cb1b2e266c6ed809480d3077c04480690796365c3b287f1012a1aa453c802f133615646ed918d252a283c5458cfb0af501a604480950d52019c53c8057005e0784a2a8a9d0c26266c2ac806908d618cc40487f1061646345458a0f01621172034c99b00ae0254044802f03be460452a872f0472283a02bc00f14f100be04a802f00ae019602281e722e607a202bc1df005f015c017819706fe04a2017c05700ca2a540948a7919f6283c1a78479193a52244cd9253005e1e8c52a406587ea015c0cb812915462a7403281d50af62a54034831307ee01b448584ad1052207c1bb86cd0ce6283c8ef9533185901b654a8067108645cc55640698806184c3dc87bb0f7e1eb439a876908a6185ca228161035e0d0ca99929313764dfc50740658796015c54e8aa3032e1aa42bd8a95080645cc55686b315ae315c4858a63095a26cc2cc85a10b7e17041f58a0f21ee091487d4057808a536402b806d01be01a46328065008a0fd4000808122e62a9a040c04503aa1aa48b98833121e2a84309840308da01d49de87630ece17c42fd87ad100a1d7422994450c6630e408b85550c7e44a203ac0452a66267a034c04507ea01a2036d3210795019602283f500ca01a654785f7151101961aa805f808a536202bc09507ee01140388a86806f003c01b40058042001c0024047a2521152022d32715c61ac4942804500ae079495c80ab0986011a02bc0c7008a1ac402b83f7250a034a02bc0450d624a7c001928501f6034a023c5dd1dc213c40238319066a146c9ba40479c6e10c401583c1242501163588045250a3722022c6b10cda4cbc99380450ae64a7c1c081e5250a1a6ca8980470ccd011677086b10cda19146e284df264e36ec575937507da07c4006822f0461007e5b3801d94b22bd4046811900222d0400e8937034236ec5b7401d82320234008929f05fa2dbc5a083f716ae12d426290f0802313046f08b34801f00240078011003a03e400f868901aa4a1460d95f1018e015c3e693a304c601140bf88e70ab2017c13e862f17e6434202fc0bb00e9011631280e300bd007e0078011003a00248db80f9018e007c469824b008a00cc3e693a304c617141e08573000225940bf862500bf18bc7bb4033818e060460d83f7006501169ff8003005606044b48085010e1ec47b2401f801e004400e8009236e03e40638057003e0db41a1803b27fe06044b480ff17d500ee06380f104be00ce0008572803f083c09581fb264203c200ec147001203e40198637001a0abc00880c7001e015c00e801f0472182c06c85370efa168401d802104461c6438d91a30e861fbc022911905ae198c5704045818e16840c094cd15bd00ee0638559012a060456f8c2312d207440fb82f90fb617147d3401f801203e4063819900421df42ac818116ae308c4b4804525ea1d9c60d85730eba378426083cd06ee565a00ec01d0012023c28680330c6e32ec8fc801f007609e412393568077007c0348033238e002400e80f9001a18dc008800f0cae2b8c0df82270e3a042c494877b2a01) (ReplayFast.packedGroup 6 0x33fc29b404d804e014c23d804d005a050c00e8067021e041caf084d719a229640318dd3075e2ad4770818a80a70134013801d00a611ec02d8cd12bc1016e11e80630002277c0bc81a713ce02c43398ab5075d014e0a2801d050e009c23d804d005a050c00e805b00c657840c98dc500a608cc058812d0171014e26b801d03e2018c0a181fb06e2014c11691170ce60e4ca7b405b804e11ec026801d02da578202ccc1b04b61c8456d405780ae25d415d891880af015c1788ae70576310a02bcab71641013e0b9944b009e086483a900104a63f42027cf9b1f0e094c7c0404d804e0074083810f027e04cc0a2802d028602dc1e68371090a08fc8708b43009a49fc1a0402d828a00ae107802708f6040405b801d03e2077401a802706ca050c1378067020e11e490a94fb01aa070cade8cd1038e13641d1847f009200ac0018159005a0cf43b6879f008e3ffc5cc93c920b5011e0ac802b005a0cf43b887730faa1ddc36d804f008e00f47cf821500c1013e72e8fbb042a156a023c7e1005600b404883910be9009e02380a9004e00740338cd109b200c44a181b900420bc452c8afe808f00e40a280270286129c00e846b01e6018c000806725be05441d7815b01fa05cca26818d128606e45d587670f821c1c41e4027804e011400e803100ce05141c08063252603f406b85f7017e01e2013c14523ba018c23b8af2803b00740228194803b009c02b804f028a011c00e850d0a2a145c2a78807134200bc23e835901924442013c057009e07040138067231e07240238479079a0f940328113168630cc11c91ad18be024a02bc04f0382009c033918f0392011c02b847922420f949c7836280af013c03381c9008e015c1f2938f1a0d015e02781c100ce4484013404f827e019c22e402780ce011c0a1802f028a04fc02c836507a6177405a8573004e000c02782f3030a0fa472c905f21de527c10d89e2809f013c68d402780ae00bc2fe802680b30f4c2ee8b7900af11ec1e980aa808f050c023920706e1015639185fd13dd011e023813f028a013e033918f006a02dc22e92f904660e9c4c8926a808f02dc903804f028a050c0338063293e345c57b80472951013e9038143028a08e491a8067006a013c16f93d50382038402a404f805e028c22c8047a89e008200ec0dd27b5004e017810b1b8a315c1be400d801a00ba008c6a507ee162c25d805e80030004093801103a20932008c001049a00045b3801d011e2d4c09380130022011c91f804f16924a543fa879318ba0d0c9df86870d1e17dc3368b68809f00045a98b67008e01a491f4047800200740478b670ab22d4c41c8127002600440378b5b0c26013c1ea80571b464c5c3e586350b361674512805910161ebc377875d011230e45af92b707ba1624043817d018610140d7804680b30004047801d16ce004c0088b5300de2d6c02b87cb144a368c2ce859b262e05dc0688559107620e40408a1b15820abc16085f70bf617c40178b6922ce486c33883a319760a7c26b918505c2083c5eb83952a52157202bc61301a2156409387ef0fea201438386ef0eba020450d8ac1058217dc0178b69148619c457884a702ba207c5af806d07ba021c060818702fa016c248404f8c2603442ac883b1072049c5a4804f0136015c94a867500b601641f487ef0fea1eb43778793080e030c62e85f70bf617c4041834516d21b2c33886ff098e0dec5af406f80022d9c093801d0022023c23c806f0fde1fd4402879301022b04a448cb914ba2d22037c01100022d9c047801d00264a5403b8b4880d3004c03b8010809f049c0508b4902a232b200ec00100f9004e000807d000200440478b6700260abc9d882c1024200bc91280630002023c160802f024e0fdc1f481a3252619cc0f885ae802700041268b6701a2023c2ac81a30022018c67d8b5b0026286c5a940138002068c09383f707d233ec5ad92b716be16dc401804f16a50046598800180022cd40008045006217dc59540018002023406380450bee01ba000c095003a0fa40088001250a1a2486e847b03c617fc01780630ce60e2ca948379218d00060bd801d07d200446328355012a023c06f8001126220dc41a8b4f16a22d5c01583a5024607443098159067219cc1a1877706ee4b0c00187b90f76020c04287ad0dda022400981150816115a008c47b012a00445a285f716950046008809507ea05ec2fb8118803f00dc1ba40118022007c01b836e803f00741f483a5221600dc61a801b015a16c46c44011803a0fa46578095003e00445b08119169624dc31c83f5013612cc034878e803f00741f4808f003e022c26083d28117022c04b8b46803f027400f8094813b167c04a8639011e156400e83e9195e1a9404b81ff02c607b404f82d70b0e161405287bb0f7e1d743db87910eaa0bdc0b78cb9228a0d0c057860f0c221f2439383cd06ee0f84649809d044a0b6c2f381cc815f167c2c681b100d20f82052c01d07d232bc0b180950c72023c2ac86a522fe10048a2816f04da03d4213817a813f18e43fa87f10eba0f148bf80b302dd025e2ac83f506161fd43c98c5d068614f204ac01d07d2011404780cf01be3784942847b1272129c260868716de2d8c0af809516ba0d548fc93bf169a0974200834301360edc94a4095811e011400e83e916de15646f084c116c6)))) (q (q (ReplayFast.packedGroup 6 0x82a004cea5004a3a947e480212092293c81c8cc90a424e7a000c0130002001c0174001800a007c004847b002607c403193b9000204cc05b83af27624504a7c807f2a510006002801f0012018c9dc81f108f6004c00085b106d24ec2000c01f001200149118063277207bc0f8819308f6004c11a936f14860814127921b0a3a006c01180010d3600542ee9113278d008e021906513bd006e102874d00e1000600084252859004e011802f000a003c0c98001003e11ac23d801d003618a400980c712ca0bcc8844023800a003c0c98001003e11ac23d815102c2008c0268bbf0ce200cc1e98212806728140358ddb1885008e002801f04de1894a4a862908f601c4009844313de00cc063855920d1004e03884430f2d001e0828000800b00dc01a80eb001a09bc01a82c907be00f4192800b0072007400282c904de371462b801304ee008c12a800700f23bf201cc035001a09bc16483df007a011432b800b00720c9402880f3026246fc6518cbb18ae1444910846500a6095455e8e65007e06cc2ac82ed160500fe01f90d11cc63b247fb40538042133c0d64051806a0034164803d00160c94022826f0372004a014c3d3033a00a201ec00d04de002ca6c4035806a002c00680df000206e401082f505ce00c498c8afe806b00f409e800d04de07240059607006a02dc22e8063059a32ec028403d8016003401e826f172206e401085fd0ded00f6006800b04de0114a028004807706e4010400b806e00ec075800a80770dd423d800d04de11e4005801d03ae0e5c8718169083a0dc401e8247007500f6137801d235200f427e89ee807b09bc00e8279021613f412d400b801a0dd401e847b00a609bc00e806d00ee110c6b3896500160be460e8dc5004500f6006837500da018c836847b04de0b3400e813906e201a4221803b807a00ec6b380e6807b059c02a8b15014d002eaf8800d007a008474294ff07323e0ca8e8025199a32fc0f585790656002c3b685570be501de085807704ee0a041568079843237ea03bc03d04322fe2039c00104de0bd417993ed024a085c46e855920da506c4af406d801a01b41ba811b029609bc1288063059a08cc14b829d040a073c137801d0e3a018c23d8151055e129c00081610ece1d74039865724822494629950100ee0ddc249913509fa554a03bcd871faa16f2039c24109b212540d4406d823609e4006837508f609bc00e826f0ce2042ca3882fb18363d0c0634069a60a02b418d406184e6462202fc0370401016e11c801080a708e4015404180c600ae990802b0022281402082c900ca0484164823d0d4a05e404c80eb11d216840f08309036e0ca44db8687095e0aa40fa824926fe1cc416c404182f208f450280eb11d21a940e880990b4207844d491a70596014c4fd8a59136e535c0ae804080a708f4352817903a202642d0863902be0106271800f28aa27da015c0eb26421acca4f8cd1059223a40158ca313f500ae4f7817903a226a4017856f18ae26da008c01100a5006e32f801d0c490046020801b0056018c03d8175148e037c47c801105f2017a020c02b149a0114523402b8056064401581cb2642018a015c06300560184031804501be23ec1c085f9005d00ae00d804100c600ac35c805b00220e04034405b808a016a034c02f00c61ae402282f900b74a14518402b80c6006c020802b010e05dc034802f00b61acc1d1942a80b705dc524805b002101a6031801b008233441658a490b163aca015c1770082006c03182af05820aec0178cd123ba292450c8011036e00aa020c06300724c84039402b943a0bc447b401b80c6014c075801b059600bc0158041028205141ba88f300d2008417c8031008a28aa02dca4905f223da020c53700c6006c165802f05920104782819f1e5610e438e404180a6006c0a685370056018c165802f064a0b240f080eb00b60f7c6b38e7b021601a499084790082145c28881f90a3247f2034ca2f0ab200e2020c5370836482c1e1866b05d201dc94291fc8057018c00d82cb005e0c9416480eb00b60e7c08093210056051423c853729f6035431b83cd07a657f41be8019069613f2015c0370202018c0f0802b25ba12342f185368057006c03182cb240d006e03181e100b601a403680a9005600dc020919d00361f3c61a402b80c60784194868500d20404054805b001200ac115806e805700ac1e9406f80e253d491182e509d901b6034806303c20194036801d00e200dc0a781011b0101b601b8069240e0552034c06900da01bc031801f091d01de2ff8a3080df01bc0178063293e28bc2fc8a3080df007403181e100a60024911853700e20e0c0cf8f0280db00dc03680630702527c075805b00a607bc6f3806f1a124bb476d87a711ee13647018eaf06ae086c4bd406f850e013c03a8c01008615e466491310fba4732036c06303c20e04034805326ca08341c1851723d6488c026853714560176a2a92151cbe2f4c10d832680af054c02e8bbf00ae1962034c06303c2048403283290d0e0aa401b82870455019603280370455019600e918102d603ac0dd406181d623da02dca3300c61ae49428a2680a7262c02980df11b5014e029805b0001017e1c0802e80b7262c35c928512fd014e18983a5131601144c68ceb0ece1d740e9823d25ea26041fa898312fe0d5463289871312) (ReplayFast.packedGroup 4 0x11ac005810100b60b2423c847b0082012c90584fd1836031c3548058801700dc0008bd100020d440068001055e54f407281010242439c0058365041e14b448d80d527e6005c00c8269048e07ec38a81c124022964172801126221364255821f210d002e96e820f01aa07ea000c03d00ce00dc000803d003a0dd2000c0010016477401e81e10046016c01583290d0e1a240099185003e0094027804300ea3004331825315ce07dc7c5821b1c1500961d181c70219004e000800b03c20ca434486850d0e016c0159455007a005400d802323ba018c00f8d1700660e1400980250a2e0f5c8f59215009a12741bb80652976017402b803480cb03a4086821b04e9018e000805b00160784194868728aa00f401191dd003e00cc1c280250a2e47ac90a804d00a32efc2158c1c807b003c01e800100b6002c02a81e124464bb40a7811d00e24d0c028864d05c900f601b800100160784194805b005652bc91180250d42055423591dd007a110c7818058802301cc008402b845200aa02ac26f04520192020c22900810076137801c805f047c017405380224ee4017405184de112a01fc26f240d00f6145802e807309bc15a40358452040a019d449005d00961148382804733440174021846e004200fc287005d006e083802e802b043c01740138452)) (q (ReplayFast.packedGroup 3 0x64c002800b000e527c02d91dd00aa00ec01c82c11255002e29693b50412246c01f931300e200649a14005806e000c000802f293e477424780310e1e009c0144003800a02a4000c037001e000c01f80008007003402d80130002002c08091dd001e0784a4f801b002a00aca2a832924161a24107824b0a8656f40088049008e000a009c00100160034125854302024774007949f00364944905836f005a0142008c061042a0baa007c00102020034005800103c208ac194868500dd003600780010016083c006803f01aa09a49768020801b002c000820f01aa07ec1348052801700045e8800d1236035400c805f0002) (q (ReplayFast.packedGroup 1 0x141348009008a06e483a8eb1000e3f42004c269000202a401b8003032600140b9803100120c0c2fb959a800f00dc0b991fb20c1001601b80030002) (ReplayFast.packedGroup 0 0x401b8003000a001ca4f91dd091e00c43878027177d001e00080a90006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32023 : (runProg 6 (evenMask 217) (s32023,get4 s32023 0) p32023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h36 h48 h58 h76 h82 h84 h86 h88 h98 h104 h106 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,Z7575,(R u1 Z3 1)⟩,⟨Z940,(R (R Z5307 u48 48) u84 84),Z940,Z940⟩,⟨Z2083,(R Z5835 u124 124),Z2083,Z2083⟩,⟨(R u58 Z2986 58),Z6742,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4809 u48 48),(R (R Z7693 u94 94) u98 98),(R (R Z244 u70 70) u85 85)⟩,⟨(R u58 Z1307 58),(R Z5552 u106 106),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2300,(R (R Z6058 u70 70) u94 94),Z2300,Z2300⟩,⟨(R u63 Z3244 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z484,(R Z5105 u36 36),(R Z7846 u118 118),Z484⟩,⟨Z1553,(R Z5669 u36 36),Z1553,Z1553⟩,⟨(R u49 Z2511 49),(R (R Z6306 u85 85) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,(R Z7058 u98 98),Z3451,Z3451⟩⟩,⟨⟨Z689,(R Z5213 u84 84),Z689,Z689⟩,⟨Z1893,(R (R Z5761 u36 36) u106 106),Z1893,Z1893⟩,⟨(R u113 Z2743 113),Z6572,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3649,(R Z7295 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3882,(R Z7605 u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z995 u24 24),(R Z5454 u36 36),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2134 u106 106),(R Z5851 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3063 127),(R (R Z6786 u85 85) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4855 u48 48),(R Z7723 u94 94),(R u79 Z328 79)⟩,⟨Z1381,Z5576,Z1381,Z1381⟩,⟨Z2344,(R Z6086 u70 70),Z2344,Z2344⟩,⟨Z3264,(R Z6968 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5129,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1631 u24 24),(R (R Z5703 u48 48) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2542 49),(R Z6407 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3515,(R Z7096 u94 94),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z726 15),(R Z5236 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1923,(R (R Z5779 u36 36) u48 48),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z6620,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3699,(R Z7348 u94 94),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4596 u106 106),(R Z7637 u94 94),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5493 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2154,(R Z5870 u48 48),Z2154,Z2154⟩,⟨(R u63 Z3140 63),(R Z6833 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4883 u106 106),(R (R Z7750 u98 98) u104 104),(R Z376 u24 24)⟩,⟨Z1409,(R Z5604 u48 48),Z1409,Z1409⟩,⟨Z2376,Z6136,Z2376,Z2376⟩,⟨Z3319,(R (R Z6988 u70 70) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z605 76),(R Z5152 u36 36),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1737,(R Z5723 u124 124),Z1737,Z1737⟩,⟨(R u113 Z2622 113),(R Z6486 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3561,(R Z7119 u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5261 u84 84) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1940,(R Z5797 u106 106),Z1940,Z1940⟩,⟨Z2865,Z6660,Z2865,Z2865⟩,⟨Z3745,(R Z7395 u118 118),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4759,(R Z7670 u104 104),(R (R Z165 u12 12) u36 36)⟩,⟨Z1271,(R Z5525 u106 106),Z1271,Z1271⟩,⟨Z2236,Z6015,Z2236,Z2236⟩,⟨(R u58 Z3194 58),(R Z6872 u118 118),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5062 u84 84),(R Z7810 u118 118),(R u65 Z437 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5637 u106 106),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6242,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3373,(R (R Z7014 u70 70) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z634 15),(R Z5172 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1815,(R Z5745 u124 124),Z1815,Z1815⟩,⟨Z2679,(R Z6540 u98 98),Z2679,Z2679⟩,⟨Z3615,(R Z7150 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5283 u84 84) u124 124),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2003,(R Z5816 u124 124),Z2003,Z2003⟩,⟨(R u49 Z2932 49),(R Z6703 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3813,(R (R Z7445 u85 85) u98 98),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R Z7582 u94 94),(R u1 Z7 1)⟩,⟨Z963,(R Z5311 u84 84),Z963,Z963⟩,⟨Z2095,(R (R Z5839 u48 48) u106 106),Z2095,Z2095⟩,⟨(R u58 Z2990 58),(R Z6764 u85 85),(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4824 u124 124),(R Z7702 u94 94),(R Z268 u22 22)⟩,⟨(R u82 Z1328 82),(R Z5559 u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2319,(R (R Z6064 u70 70) u98 98),Z2319,Z2319⟩,⟨(R u127 Z3250 127),(R (R Z6925 u70 70) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z491,Z5109,Z491,Z491⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5676 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2519 49),(R (R Z6312 u85 85) u98 98),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3458,(R Z7070 u85 85),Z3458,Z3458⟩⟩,⟨⟨Z694,(R Z5217 u84 84),Z694,Z694⟩,⟨Z1900,(R (R Z5766 u36 36) u124 124),Z1900,Z1900⟩,⟨Z2765,Z6587,Z2765,Z2765⟩,⟨Z3665,(R Z7321 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R Z7614 u104 104),(R u1 Z39 1)⟩,⟨Z1129,(R (R Z5466 u36 36) u106 106),Z1129,Z1129⟩,⟨Z2141,Z5856,Z2141,Z2141⟩,⟨(R u58 Z3083 58),(R Z6807 u94 94),(R u58 Z3083 58),(R u58 Z3083 58)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4860 u36 36),(R (R Z7728 u94 94) u118 118),(R u79 Z340 79)⟩,⟨Z1390,(R Z5581 u48 48),Z1390,Z1390⟩,⟨Z2353,(R Z6092 u70 70),Z2353,Z2353⟩,⟨(R u63 Z3269 63),(R Z6974 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5136 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1655 u94 94),(R Z5708 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2547 49),Z6438,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3522,Z7101,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5243 u48 48) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1928,(R (R Z5783 u36 36) u48 48),Z1928,Z1928⟩,⟨(R u127 Z2837 127),(R Z6632 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3716,(R (R Z7355 u98 98) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4621 u106 106),(R (R Z7641 u94 94) u118 118),(R u65 Z118 65)⟩,⟨Z1235,(R Z5505 u48 48),Z1235,Z1235⟩,⟨Z2191,(R Z5915 u98 98),Z2191,Z2191⟩,⟨(R u127 Z3154 127),(R (R Z6837 u94 94) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4887 u106 106) u124 124),(R Z7755 u98 98),(R u88 Z385 88)⟩,⟨(R u76 Z1426 76),(R (R Z5610 u36 36) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2383,Z6148,Z2383,Z2383⟩,⟨Z3324,(R (R Z6993 u70 70) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z609 76),(R Z5156 u36 36),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1787 u36 36),(R Z5728 u48 48),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,(R Z7124 u94 94),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z752 79),(R Z5267 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1944,(R Z5801 u106 106),Z1944,Z1944⟩,⟨(R Z2882 u24 24),(R Z6668 u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3765,(R (R Z7423 u85 85) u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4769 u84 84),Z7675,(R u76 Z176 76)⟩,⟨(R Z1285 u81 81),(R Z5532 u36 36),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2241,(R Z6023 u118 118),Z2241,Z2241⟩,⟨Z3201,(R Z6879 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5069 u48 48) u84 84),(R (R Z7821 u104 104) u118 118),(R u65 Z447 65)⟩,⟨Z1503,(R Z5653 u36 36),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6255 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3380,(R (R Z7019 u70 70) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5176 u106 106) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1854,(R Z5749 u48 48),Z1854,Z1854⟩,⟨(R Z2696 u84 84),(R Z6547 u98 98),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3619,(R Z7155 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5290 u84 84) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),(R Z5820 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6718 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3823,(R (R Z7449 u85 85) u98 98),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R (R Z7586 u94 94) u118 118),(R u1 Z14 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z5428,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2108,(R (R Z5843 u48 48) u106 106),Z2108,Z2108⟩,⟨(R u63 Z3023 63),(R Z6772 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4834 u48 48),(R (R Z7713 u94 94) u104 104),(R Z272 u22 22)⟩,⟨Z1363,(R Z5566 u106 106),Z1363,Z1363⟩,⟨Z2329,(R (R Z6075 u70 70) u104 104),Z2329,Z2329⟩,⟨(R u127 Z3254 127),(R (R (R Z6935 u70 70) u85 85) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z510 u106 106),Z5115,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5686,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6328 u85 85),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,(R Z7074 u85 85),Z3498,Z3498⟩⟩,⟨⟨Z704,(R Z5223 u84 84),Z704,Z704⟩,⟨Z1907,(R (R (R Z5770 u36 36) u48 48) u106 106),Z1907,Z1907⟩,⟨(R Z2776 u22 22),(R Z6595 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3684,(R Z7333 u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4416 u124 124),(R Z7625 u118 118),(R u65 Z63 65)⟩,⟨(R Z1154 u24 24),(R Z5472 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,(R Z5860 u124 124),Z2145,Z2145⟩,⟨Z3091,(R Z6819 u98 98),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z346 79),(R Z4865 u36 36),(R (R Z7741 u98 98) u104 104),(R u79 Z346 79)⟩,⟨Z1395,Z5585,Z1395,Z1395⟩,⟨Z2357,Z6106,Z2357,Z2357⟩,⟨(R u127 Z3293 127),(R Z6979 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5141 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5713 u36 36) u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),(R Z6444 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3538,(R Z7107 u94 94),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5248 u36 36) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1932,(R Z5787 u36 36),Z1932,Z1932⟩,⟨(R u127 Z2847 127),(R Z6640 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3726,(R (R Z7360 u98 98) u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4661 u106 106),(R Z7647 u98 98),(R u65 Z129 65)⟩,⟨Z1257,(R Z5511 u36 36),Z1257,Z1257⟩,⟨Z2211,Z5960,Z2211,Z2211⟩,⟨(R u127 Z3165 127),(R Z6844 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4893,(R Z7760 u98 98),(R u1 Z411 1)⟩,⟨Z1452,(R Z5616 u36 36),Z1452,Z1452⟩,⟨Z2390,Z6156,Z2390,Z2390⟩,⟨Z3328,(R (R Z6997 u70 70) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z613 76),(R Z5161 u48 48),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1797,(R Z5733 u106 106),Z1797,Z1797⟩,⟨Z2645,(R Z6511 u94 94),Z2645,Z2645⟩,⟨Z3594,(R Z7129 u98 98),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5272 u36 36) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R Z5805 u124 124),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u88 Z2892 88),(R Z6682 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3773,(R Z7431 u85 85),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4775 u84 84),Z7682,(R Z190 u84 84)⟩,⟨Z1289,(R Z5540 u124 124),Z1289,Z1289⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z6032 u70 70),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),(R Z6889 u70 70),(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨Z455,Z5090,(R (R Z7828 u104 104) u118 118),Z455⟩,⟨Z1510,(R Z5659 u48 48),Z1510,Z1510⟩,⟨Z2493,Z6276,Z2493,Z2493⟩,⟨Z3399,(R Z7027 u70 70),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z659 79),Z5186,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5753 u36 36),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2700,(R Z6555 u98 98),Z2700,Z2700⟩,⟨Z3635,Z7160,Z3635,Z3635⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R (R Z5295 u84 84) u106 106),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z2033,(R Z5826 u124 124),Z2033,Z2033⟩,⟨(R u58 Z2968 58),(R (R Z6724 u70 70) u104 104),(R u58 Z2968 58),(R u58 Z2968 58)⟩,⟨Z3829,(R (R Z7469 u85 85) u104 104),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R Z7593 u98 98),(R u65 Z21 65)⟩,⟨Z980,(R Z5439 u48 48),Z980,Z980⟩,⟨Z2128,(R (R Z5847 u48 48) u106 106),Z2128,Z2128⟩,⟨(R u127 Z3056 127),(R Z6781 u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4850,(R Z7718 u94 94),(R u15 Z308 15)⟩,⟨Z1370,(R (R Z5570 u106 106) u124 124),Z1370,Z1370⟩,⟨Z2339,(R Z6080 u70 70),Z2339,Z2339⟩,⟨(R u127 Z3259 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5123 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1627 u24 24),(R (R Z5691 u106 106) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2532 113),(R Z6338 u85 85),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3508,(R Z7078 u85 85),Z3508,Z3508⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5228 u84 84) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1918,(R Z5774 u36 36),Z1918,Z1918⟩,⟨Z2806,Z6608,Z2806,Z2806⟩,⟨Z3691,Z7340,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4537 u48 48),(R (R Z7633 u94 94) u98 98),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5489 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u58 Z2150 58),(R (R Z5864 u48 48) u124 124),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u63 Z3127 63),(R Z6827 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z360,(R Z4872 u48 48),(R Z7745 u98 98),Z360⟩,⟨Z1401,Z5597,Z1401,Z1401⟩,⟨Z2367,(R Z6128 u94 94),Z2367,Z2367⟩,⟨(R u127 Z3300 127),(R (R Z6984 u70 70) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u76 Z601 76),Z5147,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1733 u36 36),Z5717,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2608 49),(R Z6456 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3553,Z7114,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z744 79),(R Z5255 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1936,Z5793,Z1936,Z1936⟩,⟨Z2855,(R (R Z6648 u104 104) u118 118),Z2855,Z2855⟩,⟨Z3737,(R Z7380 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z147,(R Z4671 u106 106),(R Z7665 u118 118),Z147⟩,⟨Z1264,(R Z5519 u124 124),Z1264,Z1264⟩,⟨Z2217,Z5995,Z2217,Z2217⟩,⟨(R u58 Z3182 58),(R Z6865 u104 104),(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4900 u48 48),(R (R Z7766 u98 98) u118 118),(R u1 Z421 1)⟩,⟨Z1470,(R Z5633 u106 106),Z1470,Z1470⟩,⟨(R Z2397 u106 106),(R Z6161 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3357,(R (R Z7009 u70 70) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z617 76),(R Z5165 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1808,(R Z5737 u106 106),Z1808,Z1808⟩,⟨Z2665,(R (R Z6526 u94 94) u118 118),Z2665,Z2665⟩,⟨Z3602,(R Z7133 u98 98),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5276 u36 36) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1980,(R Z5811 u48 48),Z1980,Z1980⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6692,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩,⟨Z3794,(R (R Z7440 u85 85) u94 94),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4782 u84 84) u124 124),(R (R Z7689 u94 94) u98 98),(R u1 Z213 1)⟩,⟨(R u58 Z1298 58),(R (R Z5547 u36 36) u48 48),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨(R u76 Z2277 76),(R (R Z6044 u70 70) u85 85),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3235 63),(R (R Z6894 u70 70) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z5100 u124 124),Z7837,(R Z480 u12 12)⟩,⟨Z1519,(R Z5663 u36 36),Z1519,Z1519⟩,⟨(R Z2504 u104 104),(R Z6286 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3417,(R (R Z7032 u70 70) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z676,Z5191,Z676,Z676⟩,⟨Z1873,(R (R Z5757 u36 36) u48 48),Z1873,Z1873⟩,⟨(R u49 Z2707 49),(R Z6560 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,(R Z7165 u118 118),Z3642,Z3642⟩⟩,⟨⟨Z925,(R Z5300 u84 84),Z925,Z925⟩,⟨(R (R Z2051 u36 36) u48 48),Z5831,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u58 Z2978 58),(R Z6733 u85 85),(R u58 Z2978 58),(R u58 Z2978 58)⟩,⟨Z3842,(R (R Z7481 u85 85) u118 118),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R (R Z7578 u94 94) u98 98),(R u1 Z4 1)⟩,⟨Z941,(R (R (R Z5308 u48 48) u84 84) u124 124),Z941,Z941⟩,⟨Z2084,Z5836,Z2084,Z2084⟩,⟨(R u58 Z2987 58),Z6744,(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨Z249,(R Z4811 u124 124),(R (R Z7694 u94 94) u98 98),Z249⟩,⟨(R u82 Z1316 82),(R Z5555 u48 48),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2303,(R (R Z6060 u70 70) u94 94),Z2303,Z2303⟩,⟨(R u63 Z3247 63),(R Z6920 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z485 u12 12),Z5106,(R Z7849 u118 118),(R Z485 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5670 u36 36) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z6308 u85 85) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,Z7062,Z3452,Z3452⟩⟩,⟨⟨Z690,(R Z5214 u84 84),Z690,Z690⟩,⟨Z1894,(R Z5762 u36 36),Z1894,Z1894⟩,⟨(R (R Z2750 u85 85) u118 118),Z6579,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3651,(R (R Z7296 u85 85) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R Z7610 u118 118),Z35⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5457 u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2135,(R (R Z5852 u106 106) u124 124),Z2135,Z2135⟩,⟨(R Z3068 u124 124),(R Z6790 u85 85),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4857 u124 124),(R Z7724 u94 94),(R u79 Z331 79)⟩,⟨Z1382,(R Z5577 u48 48),Z1382,Z1382⟩,⟨Z2345,(R Z6087 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3265 63),(R (R Z6969 u70 70) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5131 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u88 Z1649 88),(R Z5704 u48 48),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z6410 u98 98),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3517,(R Z7097 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5237 u36 36) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1924,(R Z5780 u36 36),Z1924,Z1924⟩,⟨(R u63 Z2823 63),(R Z6623 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3703,(R Z7349 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4608 u48 48),(R Z7638 u94 94),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5499 u48 48),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u58 Z2155 58),(R (R Z5871 u48 48) u124 124),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u127 Z3151 127),(R Z6834 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4884 u106 106),(R (R Z7751 u98 98) u104 104),(R Z377 u24 24)⟩,⟨Z1412,(R Z5606 u124 124),Z1412,Z1412⟩,⟨Z2377,Z6140,Z2377,Z2377⟩,⟨Z3320,(R (R Z6989 u70 70) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z5153 u36 36) u48 48),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1765,Z5724,Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z6488 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3572,(R Z7120 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5264 u48 48) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1941,(R (R Z5798 u48 48) u106 106),Z1941,Z1941⟩,⟨Z2870,Z6663,Z2870,Z2870⟩,⟨Z3746,(R (R Z7412 u85 85) u94 94),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4761 u106 106),(R (R Z7671 u104 104) u118 118),(R (R Z166 u12 12) u36 36)⟩,⟨Z1277,(R Z5528 u48 48),Z1277,Z1277⟩,⟨Z2237,Z6019,Z2237,Z2237⟩,⟨(R u58 Z3195 58),Z6875,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5063 u36 36) u84 84),(R Z7813 u118 118),(R u65 Z440 65)⟩,⟨(R Z1496 u94 94),(R Z5643 u48 48),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6246,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3375,(R (R Z7016 u70 70) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z645 79),(R Z5173 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1817,Z5746,Z1817,Z1817⟩,⟨Z2685,(R (R Z6543 u98 98) u104 104),Z2685,Z2685⟩,⟨Z3616,(R Z7152 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5284 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2015,(R Z5817 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R Z6704 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3814,(R (R (R Z7446 u85 85) u98 98) u104 104),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R Z7583 u94 94),(R u1 Z8 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5312 u84 84) u124 124),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2096,(R Z5840 u106 106),Z2096,Z2096⟩,⟨(R u58 Z2991 58),Z6766,(R u58 Z2991 58),(R u58 Z2991 58)⟩⟩,⟨⟨Z269,Z4825,(R Z7708 u94 94),Z269⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5562 u48 48),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2326,(R Z6067 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3251 127),(R Z6929 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z5111 u48 48),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5677,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6320 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R Z7071 u85 85) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z695,(R (R Z5218 u48 48) u84 84),Z695,Z695⟩,⟨Z1901,(R Z5767 u36 36),Z1901,Z1901⟩,⟨Z2767,Z6588,Z2767,Z2767⟩,⟨Z3668,Z7329,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4005,(R (R Z7616 u104 104) u118 118),(R u1 Z40 1)⟩,⟨Z1141,(R (R Z5469 u36 36) u48 48),Z1141,Z1141⟩,⟨(R u58 Z2142 58),(R Z5857 u48 48),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u58 Z3085 58),(R Z6808 u98 98),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4861 u36 36) u106 106),(R (R Z7730 u94 94) u118 118),(R u79 Z341 79)⟩,⟨Z1392,(R (R Z5582 u48 48) u124 124),Z1392,Z1392⟩,⟨Z2354,(R (R Z6094 u70 70) u118 118),Z2354,Z2354⟩,⟨(R u63 Z3271 63),(R (R Z6975 u70 70) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),Z5137,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5710 u36 36) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6440,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3524,Z7102,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z732 15),(R Z5244 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1929,(R (R (R Z5784 u36 36) u48 48) u124 124),Z1929,Z1929⟩,⟨(R u127 Z2840 127),(R Z6636 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3718,(R Z7356 u98 98),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4636 u48 48),(R Z7644 u98 98),(R u65 Z126 65)⟩,⟨Z1236,(R Z5506 u124 124),Z1236,Z1236⟩,⟨Z2193,Z5939,Z2193,Z2193⟩,⟨(R u127 Z3162 127),(R Z6840 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4888 u106 106),(R Z7756 u98 98),(R (R Z401 u70 70) u104 104)⟩,⟨(R u76 Z1432 76),(R (R Z5613 u36 36) u48 48),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2384,Z6150,Z2384,Z2384⟩,⟨Z3325,(R (R (R Z6994 u70 70) u98 98) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z610 76),Z5157,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1788 u36 36),(R Z5730 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6504 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3589,(R Z7125 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5268 u36 36) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5802,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R Z2883 u24 24),Z6675,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3767,(R (R Z7424 u85 85) u98 98),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4771 u84 84),Z7678,(R u76 Z178 76)⟩,⟨(R Z1286 u81 81),Z5533,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2242,(R Z6024 u118 118),Z2242,Z2242⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6881 u118 118),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5070 u84 84),(R Z7824 u104 104),(R u65 Z449 65)⟩,⟨Z1504,Z5654,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6256 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3392,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z656 79),(R Z5177 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1864,(R Z5750 u124 124),Z1864,Z1864⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6548 u98 98),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3620,(R (R Z7156 u104 104) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5291 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),(R (R Z5821 u106 106) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6719 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3826,(R (R Z7450 u85 85) u98 98),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R Z7589 u98 98),(R u1 Z18 1)⟩,⟨(R Z969 u81 81),(R Z5429 u124 124),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2109,(R Z5844 u106 106),Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z6775,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4836 u124 124),(R (R Z7714 u94 94) u104 104),(R Z273 u22 22)⟩,⟨Z1364,(R Z5567 u106 106),Z1364,Z1364⟩,⟨Z2330,(R (R Z6076 u70 70) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3255 127),(R (R (R Z6936 u70 70) u85 85) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z512,Z5116,Z512,Z512⟩,⟨Z1606,(R Z5688 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2528 113),(R Z6330 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,(R (R Z7075 u85 85) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z710,(R Z5224 u84 84),Z710,Z710⟩,⟨Z1911,(R (R Z5771 u36 36) u106 106),Z1911,Z1911⟩,⟨(R Z2777 u22 22),(R Z6596 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3686,(R Z7336 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4417,Z7627,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u88 Z1161 88),(R Z5477 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u58 Z2146 58),Z5861,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3096,(R Z6822 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z349,(R (R Z4866 u36 36) u124 124),(R Z7742 u98 98),Z349⟩,⟨Z1396,(R Z5586 u124 124),Z1396,Z1396⟩,⟨Z2358,Z6108,Z2358,Z2358⟩,⟨(R u127 Z3294 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z5144 u48 48),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5714 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6450 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3539,(R Z7108 u98 98),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z741 15),(R Z5249 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1933,(R (R Z5788 u36 36) u124 124),Z1933,Z1933⟩,⟨(R u127 Z2849 127),(R Z6643 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3729,(R Z7363 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4663 u106 106),(R Z7648 u98 98),(R u65 Z130 65)⟩,⟨Z1259,(R Z5514 u106 106),Z1259,Z1259⟩,⟨Z2212,Z5982,Z2212,Z2212⟩,⟨(R u127 Z3166 127),(R Z6845 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4894 u48 48),(R (R Z7761 u98 98) u118 118),(R u1 Z414 1)⟩,⟨Z1453,(R Z5618 u106 106),Z1453,Z1453⟩,⟨Z2394,Z6158,Z2394,Z2394⟩,⟨Z3351,(R (R Z6998 u70 70) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z614 76),Z5162,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1798,(R (R Z5734 u48 48) u106 106),Z1798,Z1798⟩,⟨Z2647,(R Z6514 u94 94),Z2647,Z2647⟩,⟨Z3595,(R (R Z7130 u98 98) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5273 u36 36) u48 48) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),Z5806,(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u88 Z2903 88),(R Z6683 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3774,(R (R (R Z7434 u85 85) u94 94) u98 98),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4777 u84 84) u106 106),(R Z7683 u118 118),Z194⟩,⟨(R u58 Z1292 58),Z5541,(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z6038 u70 70),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R Z6890 u70 70) u94 94),(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨Z459,(R Z5092 u36 36),(R (R Z7830 u104 104) u118 118),Z459⟩,⟨Z1512,Z5660,Z1512,Z1512⟩,⟨(R Z2501 u104 104),Z6280,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3412,(R Z7028 u70 70),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z660 79),(R Z5187 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1868 u98 98),(R (R Z5754 u36 36) u106 106),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2701 49),(R Z6556 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3637,(R Z7161 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R (R Z5296 u84 84) u106 106) u124 124),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2034,Z5827,Z2034,Z2034⟩,⟨(R u58 Z2972 58),(R Z6727 u70 70),(R u58 Z2972 58),(R u58 Z2972 58)⟩,⟨Z3830,(R (R Z7471 u85 85) u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R Z7594 u98 98),(R u65 Z24 65)⟩,⟨Z990,Z5443,Z990,Z990⟩,⟨(R Z2130 u106 106),(R (R (R Z5848 u48 48) u106 106) u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3057 127),(R (R Z6782 u85 85) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4851,(R Z7719 u94 94),(R u15 Z309 15)⟩,⟨Z1371,(R Z5571 u106 106),Z1371,Z1371⟩,⟨Z2340,(R Z6082 u70 70),Z2340,Z2340⟩,⟨(R u127 Z3260 127),(R (R Z6961 u70 70) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z536 u12 12),Z5126,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1628 u24 24),(R Z5692 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),(R Z6340 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3510,(R Z7079 u85 85),Z3510,Z3510⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5231 u48 48) u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1919,(R (R Z5775 u36 36) u48 48),Z1919,Z1919⟩,⟨(R u63 Z2808 63),Z6612,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3694,(R Z7341 u118 118),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4539 u48 48),(R Z7634 u94 94),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5490 u48 48) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2151,(R Z5865 u48 48),Z2151,Z2151⟩,⟨(R u63 Z3128 63),(R (R Z6829 u94 94) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z364,Z4873,(R (R Z7746 u98 98) u118 118),Z364⟩,⟨Z1403,(R Z5598 u36 36),Z1403,Z1403⟩,⟨Z2368,(R Z6130 u98 98),Z2368,Z2368⟩,⟨(R Z3316 u124 124),(R (R (R Z6985 u70 70) u94 94) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u76 Z602 76),(R Z5148 u36 36),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1734 u36 36),(R Z5718 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6466 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,Z7115,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z745 79),(R Z5257 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1937,(R Z5794 u124 124),Z1937,Z1937⟩,⟨Z2859,Z6654,Z2859,Z2859⟩,⟨Z3738,(R (R Z7381 u104 104) u118 118),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z153,Z4754,(R Z7667 u104 104),Z153⟩,⟨Z1265,Z5520,Z1265,Z1265⟩,⟨Z2218,Z6007,Z2218,Z2218⟩,⟨(R u58 Z3184 58),(R Z6866 u104 104),(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨(R u1 Z423 1),(R Z5058 u84 84),(R Z7779 u104 104),(R u1 Z423 1)⟩,⟨Z1471,(R (R Z5634 u48 48) u106 106),Z1471,Z1471⟩,⟨(R Z2399 u106 106),(R Z6163 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3359,(R Z7011 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z618,(R Z5168 u48 48),Z618,Z618⟩,⟨Z1812,(R Z5739 u48 48),Z1812,Z1812⟩,⟨(R Z2668 u36 36),(R Z6535 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3604,(R Z7134 u98 98),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z787 79),(R Z5277 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1983,(R (R Z5812 u48 48) u124 124),Z1983,Z1983⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6695 u118 118),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩,⟨Z3799,(R (R Z7441 u85 85) u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z218,(R Z4783 u84 84),(R (R (R Z7690 u94 94) u98 98) u104 104),Z218⟩,⟨Z1300,(R Z5548 u36 36),Z1300,Z1300⟩,⟨(R u76 Z2286 76),(R Z6050 u70 70),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3238 63),(R Z6895 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z481 u12 12),Z5101,(R Z7840 u118 118),(R Z481 u12 12)⟩,⟨(R Z1521 u22 22),(R Z5664 u36 36),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2505 u104 104),(R Z6288 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3418,(R (R Z7034 u70 70) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z682,(R Z5192 u124 124),Z682,Z682⟩,⟨Z1885,(R Z5758 u36 36),Z1885,Z1885⟩,⟨(R u49 Z2712 49),(R (R Z6562 u98 98) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3644,Z7167,Z3644,Z3644⟩⟩,⟨⟨Z926,(R (R Z5303 u48 48) u84 84),Z926,Z926⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5832 u48 48),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u58 Z2979 58),Z6735,(R u58 Z2979 58),(R u58 Z2979 58)⟩,⟨Z3845,(R Z7567 u94 94),Z3845,Z3845⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R Z7579 u94 94),(R u1 Z5 1)⟩,⟨Z960,(R (R Z5309 u48 48) u84 84),Z960,Z960⟩,⟨Z2086,(R Z5837 u124 124),Z2086,Z2086⟩,⟨(R u58 Z2988 58),Z6745,(R u58 Z2988 58),(R u58 Z2988 58)⟩⟩,⟨⟨Z258,(R Z4819 u106 106),(R (R (R Z7695 u94 94) u98 98) u118 118),Z258⟩,⟨Z1317,(R Z5557 u124 124),Z1317,Z1317⟩,⟨Z2317,(R (R Z6062 u70 70) u98 98),Z2317,Z2317⟩,⟨(R u127 Z3248 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z486 76),Z5107,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5671 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z6310 u85 85) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3454,Z7063,Z3454,Z3454⟩⟩,⟨⟨Z691,(R (R Z5215 u84 84) u106 106),Z691,Z691⟩,⟨Z1896,(R (R Z5764 u36 36) u48 48),Z1896,Z1896⟩,⟨Z2755,Z6580,Z2755,Z2755⟩,⟨Z3661,(R Z7304 u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R Z7612 u104 104),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),(R Z5460 u48 48),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2138,(R Z5853 u48 48),Z2138,Z2138⟩,⟨(R u58 Z3073 58),(R (R Z6791 u85 85) u118 118),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u79 Z334 79),Z4858,(R (R Z7725 u94 94) u118 118),(R u79 Z334 79)⟩,⟨Z1388,(R Z5579 u124 124),Z1388,Z1388⟩,⟨Z2347,(R Z6088 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R (R Z6971 u70 70) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5134 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u88 Z1650 88),Z5706,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2544 49),(R Z6423 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3519,Z7099,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z728 15),(R Z5238 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1925,(R (R Z5781 u36 36) u124 124),Z1925,Z1925⟩,⟨(R u63 Z2826 63),(R Z6624 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3704,(R Z7350 u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4616 u124 124),(R Z7639 u94 94),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5503 u48 48),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u58 Z2156 58),(R Z5872 u124 124),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u127 Z3152 127),(R Z6835 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4885 u48 48) u106 106),(R (R (R Z7752 u98 98) u104 104) u118 118),(R Z378 u24 24)⟩,⟨Z1421,Z5607,Z1421,Z1421⟩,⟨Z2378,(R Z6144 u104 104),Z2378,Z2378⟩,⟨Z3321,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z607 76),(R Z5154 u36 36),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1782,(R Z5725 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2624 113),(R (R Z6494 u94 94) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3575,(R (R Z7121 u94 94) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z750 79),(R Z5265 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1942,(R Z5799 u106 106),Z1942,Z1942⟩,⟨Z2871,Z6664,Z2871,Z2871⟩,⟨Z3756,(R (R Z7413 u85 85) u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4764 u48 48),Z7673,(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1282 u81 81),(R Z5530 u124 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2238,Z6020,Z2238,Z2238⟩,⟨(R u58 Z3196 58),(R Z6876 u118 118),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5064 u84 84),(R Z7815 u118 118),(R u65 Z441 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5648 u48 48) u124 124),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6250 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3376,(R (R Z7017 u70 70) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5174 u48 48) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1852,(R Z5747 u48 48),Z1852,Z1852⟩,⟨(R Z2694 u124 124),(R (R Z6544 u98 98) u104 104),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3617,(R Z7153 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5285 u84 84) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2016,(R Z5818 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R Z6713 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3816,(R (R Z7447 u85 85) u98 98),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R Z7584 u94 94),(R u1 Z9 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5424 u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2104,(R (R Z5841 u106 106) u124 124),Z2104,Z2104⟩,⟨Z3018,Z6767,Z3018,Z3018⟩⟩,⟨⟨(R Z270 u22 22),Z4827,(R Z7709 u94 94),(R Z270 u22 22)⟩,⟨Z1341,(R Z5564 u124 124),Z1341,Z1341⟩,⟨Z2327,(R Z6068 u70 70),Z2327,Z2327⟩,⟨(R u127 Z3252 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z5113 u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5678 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6323 u85 85) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,(R (R Z7072 u85 85) u98 98),Z3463,Z3463⟩⟩,⟨⟨Z696,(R Z5221 u84 84),Z696,Z696⟩,⟨Z1905,(R (R Z5768 u36 36) u106 106),Z1905,Z1905⟩,⟨Z2774,Z6591,Z2774,Z2774⟩,⟨Z3680,(R Z7330 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4007,Z7618,(R u1 Z42 1)⟩,⟨Z1142,(R Z5470 u36 36),Z1142,Z1142⟩,⟨Z2143,(R (R Z5858 u48 48) u124 124),Z2143,Z2143⟩,⟨(R u58 Z3086 58),(R Z6816 u118 118),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4863 u36 36),(R (R Z7734 u98 98) u104 104),(R u79 Z343 79)⟩,⟨Z1393,(R Z5583 u48 48),Z1393,Z1393⟩,⟨Z2355,(R (R Z6095 u70 70) u118 118),Z2355,Z2355⟩,⟨(R u63 Z3273 63),(R Z6977 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5138 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5711 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6441 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3525,Z7104,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5245 u84 84) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1930,(R (R Z5785 u36 36) u48 48),Z1930,Z1930⟩,⟨(R u127 Z2841 127),(R Z6638 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3719,(R Z7357 u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4649 u106 106),(R (R Z7645 u98 98) u104 104),(R u65 Z127 65)⟩,⟨Z1248,(R Z5508 u124 124),Z1248,Z1248⟩,⟨Z2197,Z5943,Z2197,Z2197⟩,⟨(R u127 Z3163 127),(R (R Z6841 u98 98) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,(R Z4890 u48 48),(R (R Z7757 u98 98) u118 118),Z406⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5614 u36 36),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2388,Z6152,Z2388,Z2388⟩,⟨Z3326,(R (R Z6995 u70 70) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z611 76),(R Z5158 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1789 u36 36),Z5731,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z6506 u94 94) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,(R (R Z7126 u94 94) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5269 u36 36) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R Z5803 u48 48),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R Z2884 u24 24),Z6676,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3769,(R (R Z7427 u85 85) u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4773 u84 84),Z7679,(R u76 Z182 76)⟩,⟨(R Z1287 u81 81),(R Z5535 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2245,(R Z6030 u70 70),Z2245,Z2245⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R Z6886 u70 70) u85 85),(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5071 u84 84) u124 124),(R (R Z7825 u104 104) u118 118),(R u65 Z450 65)⟩,⟨Z1506,Z5655,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6264,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,(R Z7022 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),(R Z5179 u48 48),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5751,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6551 u98 98),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3632,Z7158,Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5292 u84 84) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2028 u104 104),(R Z5822 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2961 u122 122),(R (R Z6720 u70 70) u94 94),(R Z2961 u122 122),(R Z2961 u122 122)⟩,⟨Z3827,(R (R (R Z7451 u85 85) u98 98) u118 118),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R (R Z7590 u98 98) u104 104),(R u65 Z19 65)⟩,⟨Z978,Z5430,Z978,Z978⟩,⟨Z2121,(R (R Z5845 u106 106) u124 124),Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z6777 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z300,Z4838,(R (R Z7715 u94 94) u104 104),Z300⟩,⟨Z1366,(R (R Z5568 u48 48) u106 106),Z1366,Z1366⟩,⟨Z2331,(R Z6078 u70 70),Z2331,Z2331⟩,⟨(R u127 Z3256 127),(R (R (R Z6939 u70 70) u85 85) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z5117 u36 36),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1618,(R (R Z5689 u48 48) u106 106),Z1618,Z1618⟩,⟨(R u113 Z2530 113),(R Z6332 u85 85),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,(R Z7076 u85 85),Z3505,Z3505⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5225 u36 36) u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1912,(R (R (R Z5772 u36 36) u106 106) u124 124),Z1912,Z1912⟩,⟨(R Z2778 u22 22),(R Z6603 u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3689,Z7338,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4525 u106 106),(R Z7628 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 Z1162 88),(R Z5481 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2147,(R Z5862 u124 124),Z2147,Z2147⟩,⟨Z3124,Z6824,Z3124,Z3124⟩⟩,⟨⟨Z353,(R Z4867 u36 36),(R Z7743 u98 98),Z353⟩,⟨Z1398,Z5587,Z1398,Z1398⟩,⟨Z2365,(R Z6112 u85 85),Z2365,Z2365⟩,⟨(R u127 Z3298 127),(R (R (R Z6982 u70 70) u94 94) u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u76 Z599 76),Z5145,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5715 u36 36) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6454 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,(R Z7111 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5251 u84 84) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1934,(R Z5789 u106 106),Z1934,Z1934⟩,⟨(R u127 Z2850 127),(R Z6644 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3733,(R Z7368 u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4665 u106 106) u124 124),(R Z7649 u98 98),Z139⟩,⟨Z1260,(R Z5517 u48 48),Z1260,Z1260⟩,⟨Z2214,(R Z5985 u94 94),Z2214,Z2214⟩,⟨Z3175,(R (R Z6846 u98 98) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),(R Z4898 u48 48),(R Z7763 u98 98),(R u1 Z415 1)⟩,⟨Z1454,(R Z5621 u48 48),Z1454,Z1454⟩,⟨(R Z2395 u106 106),Z6159,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3352,(R (R (R Z6999 u70 70) u98 98) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z615 76),(R Z5163 u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1799,(R Z5735 u106 106),Z1799,Z1799⟩,⟨Z2652,(R Z6522 u94 94),Z2652,Z2652⟩,⟨Z3596,(R Z7131 u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5274 u36 36) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,(R Z5807 u48 48),Z1977,Z1977⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6684 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3787,(R (R Z7436 u85 85) u94 94),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4780 u48 48) u84 84),(R Z7685 u118 118),(R u1 Z200 1)⟩,⟨Z1294,(R Z5542 u36 36),Z1294,Z1294⟩,⟨Z2273,(R Z6040 u70 70),Z2273,Z2273⟩,⟨(R u63 Z3232 63),(R (R Z6891 u70 70) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z477,(R Z5095 u106 106),Z7833,Z477⟩,⟨Z1513,(R Z5661 u124 124),Z1513,Z1513⟩,⟨(R Z2502 u104 104),Z6282,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3413,(R (R Z7029 u70 70) u118 118),Z3413,Z3413⟩⟩,⟨⟨Z669,(R (R Z5188 u48 48) u124 124),Z669,Z669⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5755 u36 36),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u49 Z2705 49),(R Z6557 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3639,Z7163,Z3639,Z3639⟩⟩,⟨⟨Z917,(R (R Z5297 u84 84) u106 106),Z917,Z917⟩,⟨Z2040,(R Z5828 u48 48),Z2040,Z2040⟩,⟨(R u58 Z2976 58),(R Z6728 u70 70),(R u58 Z2976 58),(R u58 Z2976 58)⟩,⟨Z3831,(R (R (R Z7472 u85 85) u104 104) u118 118),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R (R Z7595 u98 98) u118 118),(R u65 Z25 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5450 u48 48),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z2131 u106 106),(R (R Z5849 u48 48) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3061 127),(R (R Z6783 u85 85) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4852 u106 106),(R Z7720 u94 94),(R u15 Z315 15)⟩,⟨Z1375,(R Z5573 u48 48),Z1375,Z1375⟩,⟨Z2342,(R Z6083 u70 70),Z2342,Z2342⟩,⟨(R u127 Z3261 127),(R Z6962 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5127,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1629,(R Z5694 u48 48),Z1629,Z1629⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6344 u85 85) u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3512,(R (R Z7080 u85 85) u118 118),Z3512,Z3512⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5233 u84 84) u124 124),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1920,(R (R Z5777 u36 36) u124 124),Z1920,Z1920⟩,⟨(R u63 Z2811 63),Z6616,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3696,(R (R Z7343 u94 94) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4556 u36 36),(R Z7635 u94 94),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5491 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u58 Z2152 58),(R Z5866 u124 124),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u63 Z3136 63),(R Z6830 u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z366,(R Z4876 u106 106),(R (R Z7748 u98 98) u104 104),Z366⟩,⟨Z1405,Z5599,Z1405,Z1405⟩,⟨(R Z2369 u48 48),(R Z6131 u98 98),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3317,(R (R Z6986 u70 70) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z603 76),(R Z5149 u36 36),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1735 u36 36),(R Z5721 u48 48),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2619,Z6476,Z2619,Z2619⟩,⟨Z3559,(R Z7116 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5258 u36 36) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1938,Z5795,Z1938,Z1938⟩,⟨Z2860,Z6655,Z2860,Z2860⟩,⟨Z3739,(R Z7390 u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4757,(R Z7668 u104 104),(R (R Z163 u12 12) u36 36)⟩,⟨Z1267,Z5521,Z1267,Z1267⟩,⟨Z2219,Z6008,Z2219,Z2219⟩,⟨(R u58 Z3188 58),(R (R Z6867 u104 104) u118 118),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5059 u84 84),(R Z7800 u104 104),(R u1 Z426 1)⟩,⟨Z1492,(R Z5635 u106 106),Z1492,Z1492⟩,⟨(R Z2400 u106 106),(R Z6164 u118 118),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3363,(R Z7012 u70 70),Z3363,Z3363⟩⟩,⟨⟨(R u15 Z621 15),(R Z5170 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1813,Z5742,Z1813,Z1813⟩,⟨(R Z2670 u36 36),(R Z6536 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3613,(R (R Z7135 u98 98) u118 118),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5278 u84 84) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2001,(R Z5813 u48 48),Z2001,Z2001⟩,⟨(R u49 Z2927 49),(R Z6696 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3810,(R (R (R Z7442 u85 85) u94 94) u118 118),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4803 u36 36),(R (R Z7691 u94 94) u98 98),(R u65 Z233 65)⟩,⟨(R u58 Z1301 58),(R (R Z5549 u36 36) u124 124),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6054 u70 70),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u63 Z3239 63),(R Z6896 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z482 u12 12),Z5103,Z7843,(R Z482 u12 12)⟩,⟨(R Z1522 u22 22),(R Z5667 u36 36),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2509 49),(R Z6302 u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,Z7055,Z3420,Z3420⟩⟩,⟨⟨Z683,(R Z5210 u84 84),Z683,Z683⟩,⟨Z1886,(R (R Z5759 u36 36) u124 124),Z1886,Z1886⟩,⟨(R u49 Z2719 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3645,(R Z7168 u118 118),Z3645,Z3645⟩⟩,⟨⟨Z936,(R Z5304 u84 84),Z936,Z936⟩,⟨(R Z2053 u36 36),(R (R Z5833 u48 48) u124 124),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u58 Z2981 58),(R Z6737 u94 94),(R u58 Z2981 58),(R u58 Z2981 58)⟩,⟨Z3847,(R Z7568 u98 98),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R (R Z7581 u94 94) u104 104),(R u1 Z6 1)⟩,⟨Z961,(R (R Z5310 u84 84) u124 124),Z961,Z961⟩,⟨Z2087,(R Z5838 u106 106),Z2087,Z2087⟩,⟨(R u58 Z2989 58),(R Z6746 u118 118),(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨Z262,(R Z4822 u48 48),(R Z7701 u94 94),Z262⟩,⟨(R u82 Z1322 82),Z5558,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2318,(R (R Z6063 u70 70) u98 98),Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R (R Z6922 u70 70) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z488 76),(R Z5108 u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5673 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),(R (R Z6311 u85 85) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R Z7066 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z693,(R Z5216 u84 84),Z693,Z693⟩,⟨Z1899,(R Z5765 u36 36),Z1899,Z1899⟩,⟨Z2764,Z6584,Z2764,Z2764⟩,⟨Z3663,Z7320,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R Z7613 u104 104),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),(R Z5464 u36 36),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u58 Z2139 58),(R Z5855 u124 124),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u58 Z3082 58),Z6806,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4859 u36 36),(R Z7727 u94 94),(R u79 Z335 79)⟩,⟨Z1389,Z5580,Z1389,Z1389⟩,⟨Z2348,(R Z6091 u70 70),Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R (R Z6972 u70 70) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5135,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1652 88),(R Z5707 u124 124),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6430,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3521,(R Z7100 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5240 u84 84) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1927,(R Z5782 u36 36),Z1927,Z1927⟩,⟨(R u127 Z2834 127),(R Z6631 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3706,(R (R Z7351 u94 94) u118 118),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4620,(R Z7640 u94 94),(R u65 Z117 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5504 u48 48) u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2189,Z5882,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z6836 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4886 u106 106),(R Z7754 u98 98),(R Z379 u24 24)⟩,⟨(R u76 Z1423 76),(R Z5608 u36 36),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2382,Z6147,Z2382,Z2382⟩,⟨Z3323,(R (R Z6992 u70 70) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z5155 u36 36) u124 124),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1786 u36 36),Z5727,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z6495 u94 94) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3577,(R Z7123 u94 94),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5266 u84 84) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1943,(R (R Z5800 u106 106) u124 124),Z1943,Z1943⟩,⟨(R Z2881 u24 24),(R Z6667 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3763,(R (R Z7421 u85 85) u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4767,Z7674,(R u76 Z172 76)⟩,⟨(R Z1283 u81 81),Z5531,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2240,(R Z6022 u118 118),Z2240,Z2240⟩,⟨Z3197,Z6878,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5066 u84 84) u106 106),(R Z7819 u104 104),(R u65 Z446 65)⟩,⟨Z1501,(R Z5649 u48 48),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6254 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3378,(R (R Z7018 u70 70) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z647 79),(R Z5175 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1853,(R (R Z5748 u48 48) u124 124),Z1853,Z1853⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6546 u98 98),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3618,(R Z7154 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5288 u48 48) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2024 u104 104),(R (R Z5819 u48 48) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6715 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3817,(R (R Z7448 u85 85) u98 98),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R Z7585 u94 94),(R u1 Z12 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5427 u48 48),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2107,(R Z5842 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3019 63),(R Z6768 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4828 u36 36),(R (R Z7710 u94 94) u118 118),(R Z271 u22 22)⟩,⟨Z1343,Z5565,Z1343,Z1343⟩,⟨Z2328,(R (R Z6074 u70 70) u104 104),Z2328,Z2328⟩,⟨(R u127 Z3253 127),(R (R Z6933 u70 70) u85 85),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z499 76),Z5114,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5679,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z6324 u85 85) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z7073 u85 85),Z3465,Z3465⟩⟩,⟨⟨Z697,(R Z5222 u84 84),Z697,Z697⟩,⟨Z1906,(R (R Z5769 u36 36) u106 106),Z1906,Z1906⟩,⟨(R Z2775 u22 22),Z6592,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3682,(R Z7332 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4023 u106 106),(R Z7621 u118 118),(R u1 Z44 1)⟩,⟨(R Z1153 u24 24),(R (R Z5471 u36 36) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u58 Z2144 58),(R Z5859 u48 48),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u58 Z3087 58),(R Z6818 u94 94),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4864 u36 36) u48 48),(R (R Z7739 u98 98) u118 118),(R u79 Z344 79)⟩,⟨Z1394,(R Z5584 u124 124),Z1394,Z1394⟩,⟨Z2356,(R (R Z6096 u70 70) u118 118),Z2356,Z2356⟩,⟨(R u127 Z3292 127),(R Z6978 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u76 Z593 76),Z5139,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5712 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z6443 u118 118),Z2594,Z2594⟩,⟨Z3536,(R Z7105 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z735 15),(R Z5247 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,(R (R Z5786 u36 36) u124 124),Z1931,Z1931⟩,⟨(R u127 Z2846 127),(R Z6639 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3722,(R Z7358 u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4660 u48 48) u106 106),(R Z7646 u98 98),(R u65 Z128 65)⟩,⟨Z1256,Z5510,Z1256,Z1256⟩,⟨Z2210,(R Z5955 u70 70),Z2210,Z2210⟩,⟨(R u127 Z3164 127),(R Z6842 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4892 u124 124),(R Z7759 u98 98),(R u1 Z408 1)⟩,⟨Z1447,(R (R Z5615 u36 36) u124 124),Z1447,Z1447⟩,⟨Z2389,Z6155,Z2389,Z2389⟩,⟨Z3327,(R (R Z6996 u70 70) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z612 76),Z5159,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1796,(R Z5732 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2636 113),(R (R Z6507 u94 94) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,(R Z7128 u98 98),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5804,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R Z2885 u24 24),Z6679,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3771,(R Z7429 u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4774 u36 36) u84 84),(R Z7680 u118 118),(R u76 Z185 76)⟩,⟨Z1288,(R Z5538 u48 48),Z1288,Z1288⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6031 u70 70),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6888 u70 70),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5072 u84 84),(R Z7827 u104 104),(R u65 Z452 65)⟩,⟨Z1507,(R Z5656 u106 106),Z1507,Z1507⟩,⟨Z2492,Z6275,Z2492,Z2492⟩,⟨Z3397,(R (R Z7025 u70 70) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z658 79),(R Z5183 u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5752 u124 124),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6552 u98 98),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3633,Z7159,Z3633,Z3633⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R (R (R Z5294 u48 48) u84 84) u106 106),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z2029,(R Z5824 u48 48),Z2029,Z2029⟩,⟨(R u58 Z2966 58),(R (R Z6721 u70 70) u98 98),(R u58 Z2966 58),(R u58 Z2966 58)⟩,⟨Z3828,(R (R Z7468 u85 85) u104 104),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7592 u98 98),(R u65 Z20 65)⟩,⟨Z979,Z5431,Z979,Z979⟩,⟨Z2122,(R Z5846 u106 106),Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R Z6780 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4849 u36 36),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u15 Z305 15)⟩,⟨Z1369,(R Z5569 u106 106),Z1369,Z1369⟩,⟨Z2338,(R Z6079 u70 70),Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z5120 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1619,(R Z5690 u106 106),Z1619,Z1619⟩,⟨(R u113 Z2531 113),(R Z6336 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3506,(R Z7077 u85 85),Z3506,Z3506⟩⟩,⟨⟨(R Z719 u70 70),(R Z5226 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1913,(R (R Z5773 u36 36) u106 106),Z1913,Z1913⟩,⟨(R Z2779 u22 22),(R Z6604 u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3690,Z7339,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,(R Z4527 u106 106),(R Z7630 u118 118),Z88⟩,⟨(R Z1181 u85 85),(R Z5488 u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u58 Z2148 58),(R Z5863 u48 48),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u63 Z3126 63),Z6826,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z357,(R Z4869 u106 106),(R Z7744 u98 98),Z357⟩,⟨Z1399,(R Z5594 u48 48),Z1399,Z1399⟩,⟨Z2366,Z6120,Z2366,Z2366⟩,⟨(R u127 Z3299 127),(R (R Z6983 u70 70) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z5146 u124 124),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5716 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2606 49),(R Z6455 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3542,Z7112,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5254 u48 48) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1935,(R Z5792 u48 48),Z1935,Z1935⟩,⟨(R u127 Z2852 127),(R (R Z6647 u104 104) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3735,(R Z7379 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R Z4669 u106 106),(R (R Z7650 u98 98) u118 118),Z141⟩,⟨Z1262,Z5518,Z1262,Z1262⟩,⟨Z2215,(R Z5991 u98 98),Z2215,Z2215⟩,⟨Z3177,(R Z6861 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4899 u48 48) u124 124),(R (R Z7764 u98 98) u118 118),(R u1 Z420 1)⟩,⟨Z1455,(R Z5623 u124 124),Z1455,Z1455⟩,⟨(R Z2396 u106 106),Z6160,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3353,(R (R Z7002 u70 70) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z616 76),Z5164,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1800,(R (R Z5736 u106 106) u124 124),Z1800,Z1800⟩,⟨Z2654,(R Z6524 u94 94),Z2654,Z2654⟩,⟨Z3598,(R Z7132 u98 98),Z3598,Z3598⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z5275 u36 36) u84 84) u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1978,Z5808,Z1978,Z1978⟩,⟨Z2912,Z6691,Z2912,Z2912⟩,⟨Z3793,(R (R (R Z7437 u85 85) u94 94) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4781 u84 84),(R (R Z7688 u94 94) u98 98),(R u1 Z201 1)⟩,⟨(R u58 Z1295 58),(R (R Z5544 u36 36) u106 106),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨(R u76 Z2275 76),(R (R Z6042 u70 70) u85 85),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3234 63),(R Z6893 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z478,(R Z5098 u48 48),(R Z7835 u118 118),Z478⟩,⟨Z1516,Z5662,Z1516,Z1516⟩,⟨Z2503,Z6284,Z2503,Z2503⟩,⟨Z3415,(R Z7031 u70 70),Z3415,Z3415⟩⟩,⟨⟨Z671,(R Z5189 u48 48),Z671,Z671⟩,⟨Z1871,(R Z5756 u36 36),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z6559 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,Z7164,Z3641,Z3641⟩⟩,⟨⟨Z922,(R (R Z5299 u48 48) u84 84),Z922,Z922⟩,⟨Z2046,(R Z5830 u124 124),Z2046,Z2046⟩,⟨(R u58 Z2977 58),(R (R Z6729 u70 70) u118 118),(R u58 Z2977 58),(R u58 Z2977 58)⟩,⟨Z3832,(R Z7480 u85 85),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7603 u118 118),(R u65 Z28 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z5453,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z5850 u106 106) u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6785 u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4854,(R (R Z7721 u94 94) u118 118),(R u15 Z320 15)⟩,⟨Z1376,(R Z5575 u124 124),Z1376,Z1376⟩,⟨Z2343,(R Z6084 u70 70),Z2343,Z2343⟩,⟨(R u127 Z3263 127),(R (R Z6964 u70 70) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5128 u36 36),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1630 u24 24),(R Z5700 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,(R Z6405 u94 94),Z2541,Z2541⟩,⟨Z3514,Z7095,Z3514,Z3514⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5234 u84 84),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1922,(R Z5778 u36 36),Z1922,Z1922⟩,⟨(R u63 Z2814 63),Z6619,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,(R (R Z7346 u94 94) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4561 u36 36) u106 106),(R (R Z7636 u94 94) u104 104),(R u1 Z103 1)⟩,⟨(R u88 Z1217 88),(R (R Z5492 u106 106) u124 124),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u58 Z2153 58),(R (R Z5869 u48 48) u124 124),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u63 Z3138 63),(R (R Z6832 u94 94) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4879 u48 48),(R (R Z7749 u98 98) u104 104),(R Z374 u24 24)⟩,⟨Z1407,(R Z5601 u106 106),Z1407,Z1407⟩,⟨Z2373,(R Z6132 u98 98),Z2373,Z2373⟩,⟨Z3318,(R (R Z6987 u70 70) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z5150 u36 36) u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1736 u36 36),Z5722,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2621 113),Z6482,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3560,(R (R Z7118 u94 94) u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z747 79),(R Z5259 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1939,(R Z5796 u106 106),Z1939,Z1939⟩,⟨Z2862,Z6659,Z2862,Z2862⟩,⟨Z3741,Z7392,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4758 u36 36),(R Z7669 u104 104),(R Z164 u36 36)⟩,⟨Z1268,(R Z5522 u36 36),Z1268,Z1268⟩,⟨Z2229,Z6012,Z2229,Z2229⟩,⟨(R u58 Z3190 58),Z6870,(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5061 u84 84),(R (R Z7801 u104 104) u118 118),(R u65 Z434 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5636 u106 106) u124 124),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2401,(R Z6234 u85 85),Z2401,Z2401⟩,⟨Z3372,(R Z7013 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z622 15),Z5171,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1814,(R Z5743 u48 48),Z1814,Z1814⟩,⟨(R Z2671 u36 36),(R Z6537 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3614,(R Z7143 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5281 u48 48) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2002,(R Z5814 u124 124),Z2002,Z2002⟩,⟨(R u49 Z2930 49),(R Z6702 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3811,(R (R Z7444 u85 85) u98 98),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4806 u106 106),(R (R Z7692 u94 94) u98 98),(R u65 Z238 65)⟩,⟨(R u58 Z1304 58),(R Z5550 u36 36),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2295,(R Z6056 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3241 63),(R Z6898 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z483 u12 12),Z5104,(R Z7844 u118 118),(R Z483 u12 12)⟩,⟨(R Z1525 u22 22),(R (R Z5668 u36 36) u48 48),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2510 49),(R Z6304 u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3425,(R Z7057 u94 94),Z3425,Z3425⟩⟩,⟨⟨Z688,(R (R Z5212 u36 36) u84 84),Z688,Z688⟩,⟨Z1892,(R Z5760 u36 36),Z1892,Z1892⟩,⟨(R u113 Z2738 113),(R (R Z6564 u98 98) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3647,(R Z7170 u118 118),Z3647,Z3647⟩⟩,⟨⟨Z937,(R (R Z5305 u84 84) u124 124),Z937,Z937⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z5834 u48 48),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u58 Z2984 58),(R Z6738 u98 98),(R u58 Z2984 58),(R u58 Z2984 58)⟩,⟨Z3848,(R Z7571 u104 104),Z3848,Z3848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32023 ok32023)
