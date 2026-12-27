import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 9003056058540317540434) (lf 57349)) (node (lf 8117288054694580748428) (lf 7527082313574408159256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 9150503893848021368884) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 7453115184498247565320) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605869320014209030) (lf 3490135) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100067236438150) (lf 918820090991149084) (lf 100067236438150) (lf 100067236438150)) (node (lf 59928551710733) (lf 9298059838636526469184) (lf 59928551710733) (lf 59928551710733)) (node (lf 70926084186217) (lf 7231871351402665394188) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7600842263877932630150) (lf 1116999922052169780) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376486105234) (lf 8855446047466539712540) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 9076798001593970114710) (lf 9298167939321234718810) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 108861583835156) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 7896026197850478526480) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 1117004865827602472) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980386013) (lf 1004423674591936554) (lf 16980386013) (lf 16980386013)) (node (lf 1958079) (lf 891810590002561074) (lf 1958079) (lf 1958079)))) (node (node (node (lf 873778601320824964) (lf 3359031) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1826977) (lf 7084387477402337886232) (lf 1826977) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 9298239976024551850036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 6789167505832317108232) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5033271307) (lf 3162467) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 7600869292068403839004) (lf 102816082649227) (lf 102816082649227)) (node (lf 43435743043599) (lf 9298276011418640646208) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 7305739392490930634764) (lf 7718199347) (lf 7718199347))) (node (node (lf 1543675923) (lf 7895891089861657165840) (lf 1543675923) (lf 1543675923)) (node (lf 12148170901) (lf 819754091852234792) (lf 12148170901) (lf 12148170901)) (node (lf 15101141145) (lf 1004410478170505224) (lf 15101141145) (lf 15101141145)) (node (lf 17249018041) (lf 765703203366191142) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428900450345598984) (lf 8855355968876922372112) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840811) (lf 1117024657037197352) (lf 3959840811) (lf 3959840811)) (node (lf 1827035) (lf 12348547128) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 120958627840056) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 6509830169) (lf 7600959361861928157208) (lf 6509830169) (lf 6509830169)) (node (lf 13490512069) (lf 9150503894947532996662) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 107761266884616) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167521805) (lf 3482023) (lf 5167521805) (lf 5167521805)) (node (lf 11142328850567594852366) (lf 8264979100320919928860) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668770955282) (lf 9150566955237920948296) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681396) (lf 891789699281633292) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7748434236364146507923) (lf 9150287701274697891856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 1080963973643681832) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 14966423564) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 134151559610406) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416393353) (lf 7379400274593406222360) (lf 12416393353) (lf 12416393353)) (node (lf 3959857181) (lf 9298077843139431333934) (lf 3959857181) (lf 3959857181)) (node (lf 843843) (lf 14966898758) (lf 843843) (lf 843843)) (node (lf 3211529) (lf 120959433146436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 13356032135) (lf 13356032135)) (node (lf 417827) (lf 8265105198911463276568) (lf 417827) (lf 417827)) (node (lf 129206509478091) (lf 8855337977568157040698) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211047) (lf 9002956938666584981512) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973579) (lf 3187075) (lf 1140973579) (lf 1140973579)) (node (lf 16107700368) (lf 9298059818845317169180) (lf 16107700368) (lf 16107700368)) (node (lf 1810581) (lf 8265123241897275113548) (lf 1810581) (lf 1810581)) (node (lf 16980549861) (lf 7231871355800711905300) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190661) (lf 7527055287578597376016) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 1008911876090232872) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718491165) (lf 1004396186532397094) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 891806191956049962) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 981868287690604568) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 7379562419573154644020) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 884831) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 9003056051943247773766) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548869) (lf 3326251) (lf 1098999263142969436) (lf 548869)) (node (lf 990879889489035404) (lf 8855247886883911794712) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 9150512901047276126260) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 630578721870413832) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187370119) (lf 3490139) (lf 110511187370119) (lf 110511187370119)) (node (lf 1035927981531652230) (lf 1080949679992406044) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59929625468941) (lf 8265060184905422045248) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723052) (lf 747674511205515276) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10035172900632860393480) (lf 1135017065582231619) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 9298239962830412316700) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761433) (lf 9298276029010826690656) (lf 1761433) (lf 1761433)) (node (lf 66528306077753) (lf 120956211920916) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 8264979093723850162192) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 1117005965339246632) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103322218653) (lf 1004410480989077554) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067577) (lf 11946262578) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (node (lf 1826971) (lf 9150422813661565763608) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 7527136373262611120182) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803301) (lf 93467615510536) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403029131) (lf 3342691) (lf 10403029131) (lf 10403029131)) (node (lf 128655344124075) (lf 8855247889082935050268) (lf 128655344124075) (lf 128655344124075)) (node (lf 1071978770998051014) (lf 8265060189303468556360) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 828739304498331660) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570256915) (lf 9150269686876188377104) (lf 5570256915) (lf 5570256915)) (node (lf 16443187381) (lf 918833285130780712) (lf 16443187381) (lf 16443187381)) (node (lf 51133398278219) (lf 14966390792) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 828753598149492774) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094462601) (lf 9150548910053085855760) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109979) (lf 7527082325669036064814) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585337444088922204) (lf 122607895412792) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17248952513) (lf 990893080339775544) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 10805813401) (lf 9298059816646293913624) (lf 10805813401) (lf 10805813401)) (node (lf 13490495625) (lf 9150666024534118629430) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 882780301003620360) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787531) (lf 3178869) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040452267) (lf 7379562406379015110684) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 9298167929425630068808) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 909804097791148044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836931263069331474) (lf 837748699420753936) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135801968418983) (lf 900822184887795752) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1099000914021089292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 801734199408476202) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 8264843990133075312664) (lf 6107389979) (lf 6107389979)) (node (lf 8389091357) (lf 8264961099116549947444) (lf 8389091357) (lf 8389091357)) (node (lf 1892581) (lf 1099000917913403462) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 945863681135755332) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541129293831) (lf 3440975) (lf 22541129293831) (lf 22541129293831)) (node (lf 1867908) (lf 9298140881439586730008) (lf 1867908) (lf 1867908)) (node (lf 120410416439435) (lf 9150503897146556252218) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 9003056017858387312648) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 3359103) (lf 5301723147) (lf 5301723147)) (node (lf 92484965266054652776169490) (lf 8265060165114212745244) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443482309) (lf 8855446073854818779212) (lf 16443482309) (lf 16443482309)) (node (lf 9298276040563618513076) (lf 6789203541226405904404) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537312389) (lf 7379508356586416799760) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136281) (lf 918844280247222312) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492372788972978204) (lf 1004411579695415334) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2105595) (lf 134151828045866) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 1134990677302902808) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 9150449850652492824628) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 122609640243282) (lf 15638241477) (lf 15638241477)) (node (lf 3326235) (lf 134153975529546) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 221207) (lf 7084369463003828371480) (lf 221207) (lf 221207)) (node (lf 11953940559313576148996) (lf 9298122882434240004148) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642343) (lf 81372987424776) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 684626317392527492) (lf 3318163) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999369) (lf 6862972507520915324956) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713566560397) (lf 9150512907644345892928) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952553) (lf 8560054939110678544396) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971768328) (lf 6420151563962208682000) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64324987412501) (lf 900815587817930792) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711868617) (lf 1826879) (lf 16711868617) (lf 16711868617)) (node (lf 13872528070710259417144) (lf 8560235087493820203028) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 31337759301653) (lf 8855301925681393827856) (lf 31337759301653) (lf 31337759301653)) (node (lf 136901614280857) (lf 1135024762163740712) (lf 136901614280857) (lf 136901614280857)) (node (lf 139103053652125) (lf 1004418177570586674) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034785) (lf 9002956961756329164850) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 9463472261) (lf 9463472261)) (node (lf 1564815) (lf 7600923333064909127704) (lf 1564815) (lf 1564815)) (node (lf 8486466154191170060422) (lf 9298023804341949300790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 97865662087176) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 352269) (lf 7379517370382741323804) (lf 352269) (lf 352269)) (node (lf 8781650092016033906830) (lf 7896134315027861192776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 107761535320076) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 6641530507245635469328) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1080962874132037672) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 1099000913752653832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 8560172046994641551398) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715631349909) (lf 9298167898639304491024) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998078618) (lf 9150404811357684154414) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585337444088922144) (lf 13154902084) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3187075) (lf 7453376426261984362564) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 9597689991) (lf 9597689991)) (node (lf 10805780625) (lf 8265060162915189489688) (lf 10805780625) (lf 10805780625)) (node (lf 50033081294923) (lf 7600923351756606799930) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194661) (lf 9002902895471056437256) (lf 7584194661) (lf 7584194661))) (node (node (lf 112710479126669) (lf 3342709) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959233624260750) (lf 8855301932278463594524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728661) (lf 7896134317226884448332) (lf 1728661) (lf 1728661)) (node (lf 139104664576181) (lf 9396125708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86321931657363) (lf 927820693310341136) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 1080966172666970152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 1004403881905946644) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 7305793452179133595690) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550643867) (lf 783709901133512728) (lf 12550643867) (lf 12550643867)) (node (lf 1024065) (lf 7084387492795500675124) (lf 1024065) (lf 1024065)) (node (lf 1925351) (lf 122609103372362) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 9003002007648207601732) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133315338245) (lf 3227987) (lf 40133315338245) (lf 40133315338245)) (node (lf 30239724216359) (lf 9150666008041444212760) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058123378647646346) (lf 9298167921729048674362) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194287) (lf 6789068428839538032652) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 3539327) (lf 9731956871) (lf 9731956871)) (node (lf 100617462112403) (lf 7896134290838605381660) (lf 100617462112403) (lf 100617462112403)) (node (lf 1098999269451923604) (lf 9298239989218691383372) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986896983) (lf 101165002326036) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691192343) (lf 8043591143241168617488) (lf 3691192343) (lf 3691192343)) (node (lf 31339638497305) (lf 1080973869248479272) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103322218715) (lf 1004418176765280294) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 9003056036550084984874) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 7527055291976643887128) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526433) (lf 8265042163909842763828) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 134155384815724) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 14093746258) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 1597573) (lf 1597573)) (node (lf 1319067) (lf 8264961083723387158552) (lf 1319067) (lf 1319067)) (node (lf 8412634141899923931268) (lf 8855446060660679245876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642281) (lf 6272640657369000624136) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900803498022609030) (lf 3473761) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1333122668064743432) (lf 6862999529118679597084) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 112713499443340) (lf 9150593972437638709312) (lf 112713499443340) (lf 112713499443340)) (node (lf 7852679251) (lf 97865930522636) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715085) (lf 7084234350616960499728) (lf 10805715085) (lf 10805715085)) (node (lf 7852171285) (lf 1008901980485435432) (lf 7852171285) (lf 7852171285)) (node (lf 1843353) (lf 1004393985495842824) (lf 1843353) (lf 1843353)) (node (lf 16712114409) (lf 7231889380094826070054) (lf 16712114409) (lf 16712114409))) (node (node (lf 84626873552489231146975240) (lf 8855337954478412857360) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1116994424628740248) (lf 1135026961187029032) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 778331) (lf 1099000916571226162) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 882806689282687032) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 4362346525) (lf 8855301930079440338968) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 101164197019656) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 164933992267788) (lf 9297978754052024352796) (lf 164933992267788) (lf 164933992267788)) (node (lf 63228026183699) (lf 8855401035659521736776) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 9002893890470824935436) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 7379400270195359711248) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 900819985864507432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139035) (lf 1004403881369075724) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 111061815083046) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416393365) (lf 6641530511643681980440) (lf 12416393365) (lf 12416393365)) (node (lf 532539) (lf 7527172397661583638574) (lf 532539) (lf 532539)) (node (lf 843877) (lf 122608700719172) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 111063828348996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3490121) (lf 11208351879) (lf 11208351879)) (node (lf 15101075617) (lf 8265069170114444247064) (lf 15101075617) (lf 15101075617)) (node (lf 99740291179273090748661770) (lf 9298023806540972556346) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501005) (lf 127552476479496) (lf 8389501005) (lf 8389501005))) (node (node (lf 918820095555379338) (lf 3449251) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16174817425) (lf 8043681221830785957916) (lf 16174817425) (lf 16174817425)) (node (lf 14161584277) (lf 9150512914241415659596) (lf 14161584277) (lf 14161584277)) (node (lf 139104933028021) (lf 1044912086612508684) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537312403) (lf 1116971880478474256) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813353) (lf 918839882200645672) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 14966489108) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468946140) (lf 882798992701292586) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12550627467) (lf 864774695634141208) (lf 12550627467) (lf 12550627467)) (node (lf 1024029) (lf 8264979113515059462196) (lf 1024029) (lf 1024029)) (node (lf 1876069) (lf 14764728412) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 127556637229126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 819740897712603164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710789) (lf 7527172407557188288576) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 8559955859918876213260) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 918820090991108124) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 8265105201110486532124) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248573974) (lf 9298167932724164952142) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 107762072190996) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893331) (lf 9297969740255699828752) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023593) (lf 963882476215304232) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853149) (lf 1004403883382341674) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 107764085456946) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682645) (lf 6715425574329711493144) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 7600977391653600460852) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 6567671468958578475016) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 134155183489116) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3506473) (lf 1098993765584830546) (lf 90117)) (node (lf 990879889489084564) (lf 7600869289869380583448) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 9298077846437966217268) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 76974940848136) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760605869320014209028) (lf 3539287) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 126456052433063) (lf 927827290380107804) (lf 126456052433063) (lf 126456052433063)) (node (lf 59929625468997) (lf 7600977398250670227520) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323242088) (lf 7305658327697637818380) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 1135006070465789987) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322962) (lf 9150593952646429409308) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1843415) (lf 9298276025712291807322) (lf 1843415) (lf 1843415)) (node (lf 9150697582724241866934) (lf 8117477200926966628372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 9150404794865009737744) (lf 14429642899) (lf 14429642899)) (node (lf 101717107974297) (lf 1135019264605519912) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 122606955888682) (lf 15101304989) (lf 15101304989)) (node (lf 1827007) (lf 115460666966066) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 1269911) (lf 7527109335172172431384) (lf 1269911) (lf 1269911)) (node (lf 118211393167559) (lf 9298276004821570879540) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 7231889363602151653384) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 3228003) (lf 2885804043) (lf 2885804043)) (node (lf 129205167055019) (lf 7896017197248293535772) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339945998) (lf 7600977402648716738632) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 111830139851395719213236274) (lf 101164465455116) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1812111379) (lf 8043465042451602014224) (lf 1812111379) (lf 1812111379)) (node (lf 16443154611) (lf 837768490630152232) (lf 16443154611) (lf 16443154611)) (node (lf 16711753881) (lf 1004411577682149384) (lf 16711753881) (lf 16711753881)) (node (lf 16712016057) (lf 97867675353126) (lf 16712016057) (lf 16712016057))) (node (node (lf 10330428900450345582600) (lf 9150503874056812068880) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124557991190806554) (lf 1135039055815114792) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827031) (lf 14966784056) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 127555697705016) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 4362346513) (lf 8265042148516679974936) (lf 4362346513) (lf 4362346513)) (node (lf 15638012103) (lf 9298077847537477845046) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 7748515291257270468616) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167620109) (lf 3506545) (lf 5167620109) (lf 5167620109)) (node (lf 11142328850567594819598) (lf 8855274910680699322396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698602707) (lf 9298140907827865796680) (lf 14698602707) (lf 14698602707)) (node (lf 13724918087124272316468) (lf 9002902897670079692812) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1220629) (lf 9297861653864642740240) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 1116992771199516712) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 1004418175020449804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 1044926380263669798) (lf 2072701) (lf 2072701))) (node (node (lf 6789122479188201341064) (lf 7526974227183351070744) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389091381) (lf 7084369478396991160372) (lf 8389091381) (lf 8389091381)) (node (lf 843811) (lf 1004418178912763974) (lf 843811) (lf 843811)) (node (lf 3260681) (lf 127556503011396) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15369412741) (lf 9298122867041077215256) (lf 15369412741) (lf 15369412741)) (node (lf 113813212455051) (lf 9298059835337991585850) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211023) (lf 990866692060708872) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973575) (lf 3219847) (lf 1140973575) (lf 1140973575)) (node (lf 1466419) (lf 7600977378459460927516) (lf 1466419) (lf 1466419)) (node (lf 2007237) (lf 8855419052257054507084) (lf 2007237) (lf 2007237)) (node (lf 139104664461493) (lf 91269397528596) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268876933) (lf 9297942718657935556624) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 1080969471201902632) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441861196) (lf 1004400584578973734) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1007727) (lf 111062083518506) (lf 1007727) (lf 1007727))) (node (node (lf 1946378261) (lf 1008889885857480728) (lf 1946378261) (lf 1946378261)) (node (lf 516143) (lf 7527136372163099492404) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1826924) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 120959835799626) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155655) (lf 3391789) (lf 1099005860212736104) (lf 155655)) (node (lf 270359) (lf 9150395792063801491480) (lf 270359) (lf 270359)) (node (lf 11953940561512800755778) (lf 9298086853637220974644) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781927) (lf 9002641686692668473352) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432581) (lf 3178845) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 1116978477548240924) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285601153036) (lf 8855355995265201438784) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657395039200723048) (lf 7231889365801174908940) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224988445433233416) (lf 1135019264605519907) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864371) (lf 9298275991627431346204) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101255881) (lf 9298276037806919712880) (lf 15101255881) (lf 15101255881)) (node (lf 13872528070710259515496) (lf 127553281785876) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7896026202252887867526) (lf 9297996761853464100880) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614297241) (lf 1135020364117164072) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353229) (lf 1004411580500721714) (lf 16980353229) (lf 16980353229)) (node (lf 8658067569) (lf 134152364916786) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3178809) (lf 1409392645) (lf 1409392645)) (node (lf 1237135) (lf 9297996766251510611992) (lf 1237135) (lf 1237135)) (node (lf 8486466157489772093634) (lf 8265006136212335362102) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789388489) (lf 8117333079141820743688) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3178857) (lf 11476770955) (lf 11476770955)) (node (lf 128654538793098) (lf 9150395794262824747036) (lf 128654538793098) (lf 128654538793098)) (node (lf 999912930287337614) (lf 8855355999663247949896) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 9002839847275296391180) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 9297843639466133225488) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025301) (lf 927840484519739432) (lf 134702591025301) (lf 134702591025301)) (node (lf 67626206978131) (lf 1004418174752014344) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615675) (lf 7453367402570055188518) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893321) (lf 9298122862643030704144) (lf 10268893321) (lf 10268893321)) (node (lf 138001260044443) (lf 8264952088618760306734) (lf 138001260044443) (lf 138001260044443)) (node (lf 1585320401457348640) (lf 1099000916973879352) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17248821441) (lf 9003002001051137835064) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 4764803079) (lf 4764803079)) (node (lf 10805813393) (lf 7600977376260437671960) (lf 10805813393) (lf 10805813393)) (node (lf 15638012041) (lf 9298276005921082507318) (lf 15638012041) (lf 15638012041)) (node (lf 1126030764498567338) (lf 9002893888271801679880) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 112710479093899) (lf 3195253) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745419407) (lf 7527136358968959959068) (lf 11745419407) (lf 11745419407)) (node (lf 1810643) (lf 9150666034429723279432) (lf 1810643) (lf 1810643)) (node (lf 16712114419) (lf 115458116829196) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836929063844724740) (lf 864770297587630096) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 918836583665713192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1004393986301149204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389566573) (lf 7231952432688632627242) (lf 8389566573) (lf 8389566573))) (node (node (lf 85232590957988797898440714) (lf 8855139800492854706200) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 532533) (lf 8855256909476329340980) (lf 532533) (lf 532533)) (node (lf 1925349) (lf 13556768842) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 9002956971651933814852) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133852209159) (lf 3457359) (lf 40133852209159) (lf 40133852209159)) (node (lf 15302295684) (lf 8855446045267516456984) (lf 15302295684) (lf 15302295684)) (node (lf 8634058124478226456770) (lf 9298077849736501100602) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194347) (lf 1098953083654602760) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723143) (lf 3383707) (lf 5301723143) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 8855355975473992138780) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832672917) (lf 9150593979034708475980) (lf 14832672917) (lf 14832672917)) (node (lf 2023543) (lf 7231925398996240449556) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 7527082309176361648144) (lf 12147990677) (lf 12147990677)) (node (lf 35737953542185) (lf 927851479636181032) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839492374438441746460) (lf 1004413778718703654) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 2105591) (lf 9002956957358282653738) (lf 2105591) (lf 2105591))) (node (node (lf 6241361941) (lf 6641611576436974796824) (lf 6241361941) (lf 6241361941)) (node (lf 1564847) (lf 9298023803242437673012) (lf 1564847) (lf 1564847)) (node (lf 1908965) (lf 1099000918718709842) (lf 1908965) (lf 1908965)) (node (lf 3391773) (lf 990902975944425546) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 1106053) (lf 1106053)) (node (lf 221199) (lf 7379517368183718068248) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 8265123228703135580212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500754985) (lf 8117233999950018412552) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333096278779019272) (lf 7527055294175667142684) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 121509793849485) (lf 9298086860234290741312) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663541480) (lf 9002776796880513089548) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956877) (lf 6641512492847125954576) (lf 9731956877) (lf 9731956877)) (node (lf 3825639445) (lf 918829986595848232) (lf 3825639445) (lf 3825639445)) (node (lf 16711868569) (lf 14966161471) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710125199416) (lf 8560280123490093989908) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 18143619751945) (lf 9150449830861283524624) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184537) (lf 1008926169741606952) (lf 136902151184537) (lf 136902151184537)) (node (lf 9298167940976811278492) (lf 1004423675128807474) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658034753) (lf 990889781804892210) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3326269) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140627507527822) (lf 7896071238244798824472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 7527172402059630149686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425608) (lf 7748434226463977652232) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 892971) (lf 7527091322972686172188) (lf 892971) (lf 892971)) (node (lf 1728595) (lf 8855365006862502707272) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 8117450174931155845132) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 6715317483540607893520) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1116991671687872552) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 1004384090159480844) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 882796793678037030) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805780629) (lf 9298239956233342550032) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998013082) (lf 7527109347266800336942) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17248821469) (lf 13154115652) (lf 17248821469) (lf 17248821469)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 10134560903) (lf 10134560903)) (node (lf 12953329817) (lf 8855355973274968883224) (lf 12953329817) (lf 12953329817)) (node (lf 50032947060747) (lf 8265006138411358617658) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930637) (lf 111059801817096) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479093893) (lf 3252619) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953444497) (lf 9150449837458353291292) (lf 12953444497) (lf 12953444497)) (node (lf 14832787653) (lf 8043708269816829296716) (lf 14832787653) (lf 14832787653)) (node (lf 16443662517) (lf 134149814779916) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516071190675) (lf 981863889644093456) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 1116994970222805032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 1004410478975811604) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975708) (lf 7453367404769078444074) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698127515) (lf 810731499300388888) (lf 14698127515) (lf 14698127515)) (node (lf 8389140509) (lf 7379535397975390371892) (lf 8389140509) (lf 8389140509)) (node (lf 1990887) (lf 1099000918181838922) (lf 1990887) (lf 1990887)) (node (lf 3522835) (lf 1044942872938086468) (lf 3522835) (lf 3522835)))) (node (node (node (lf 22541666230281) (lf 3277139) (lf 22541666230281) (lf 22541666230281)) (node (lf 88858040197222780681601030) (lf 9298239960631389061144) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 9150666026733141884986) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 7231790286609372577804) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 810727101253836816) (lf 11745239183) (lf 11745239183)) (node (lf 133602945179827) (lf 9150512887853136592924) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 9298276018015710412876) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8117396136133673811988) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 8264952072126085890064) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119913) (lf 1117002666804314152) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890977949) (lf 1004423674323501094) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 1098971775352274986) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 8855220865286147522584) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559289) (lf 8855337974269622157364) (lf 17248559289) (lf 17248559289)) (node (lf 7449944167) (lf 5460866824533992112136) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 134154512400466) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 1138823) (lf 1138823)) (node (lf 1319063) (lf 8855256894083166552088) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 9150593965840568942644) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 7231871349203642138632) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900803498022609028) (lf 3490145) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1400875) (lf 7084360458003596869660) (lf 1400875) (lf 1400875)) (node (lf 120960038027404) (lf 9298167925027583557696) (lf 120960038027404) (lf 120960038027404)) (node (lf 7852679219) (lf 8560090967907697573900) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715081) (lf 7379382255796850196496) (lf 10805715081) (lf 10805715081)) (node (lf 12416622771) (lf 1080959575597105192) (lf 12416622771) (lf 12416622771)) (node (lf 2040009) (lf 1004396184519131144) (lf 2040009) (lf 2040009)) (node (lf 16712114361) (lf 7305676356389798494246) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330320810210796666888) (lf 9150485859658302554128) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1116998273120780440) (lf 1080987063388209192) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778327) (lf 1004410481391730744) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 108863999754296) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1155205) (lf 3473729) (lf 1155205) (lf 1155205)) (node (lf 6509830173) (lf 9150449835259330035736) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 9298059833138968330294) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 828737105475076104) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140957195) (lf 3408241) (lf 1140957195) (lf 1140957195)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 12470512453668972421186) (lf 9298122893429356281928) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867061) (lf 7453376395475658784780) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013756563) (lf 7526974222785304559632) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 918834384642424872) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 1004410478438940684) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 115459861659686) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715631349897) (lf 6715317487938654404632) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362559517) (lf 8855337970971087274030) (lf 4362559517) (lf 4362559517)) (node (lf 942181) (lf 1099000917779185732) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 8117477227315245695044) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 8265006124671490523280) (lf 8855364980474223640600) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 99740291233316286277107722) (lf 7527172404258653405242) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630630988) (lf 9127690248) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918820095354028164) (lf 3473785) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12886327440) (lf 8265042150715703230492) (lf 12886327440) (lf 12886327440)) (node (lf 16443400341) (lf 9298086866831360507980) (lf 16443400341) (lf 16443400341)) (node (lf 16712114405) (lf 9003056020057410568204) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321931657349) (lf 1134986279256391696) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 927847081589604392) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057741) (lf 1004418175557320724) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105000128732) (lf 9002893906963499352106) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14698111115) (lf 900803493189976088) (lf 14698111115) (lf 14698111115)) (node (lf 11658900736126495391772) (lf 8855274923874838855732) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 7315726437) (lf 14967079004) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 13288439878) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79790579942186610048679940) (lf 3408215) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 837755296490520604) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 8265042170506912530496) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 6272640659568023879692) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 918820090991370268) (lf 11745222791) (lf 11745222791)) (node (lf 837769598330101906) (lf 8855401011470265925660) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14430134471) (lf 9298276019115222040654) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 8117450179329202356244) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893319) (lf 6863008529720864587792) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023577) (lf 981896874993221672) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733389981) (lf 1004410480452206634) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023663) (lf 8560172053591711318066) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682637) (lf 6862999526919656341528) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 8043699249423435006004) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 6789032397843495747592) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 15570141288) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3522857) (lf 1044956067077619804) (lf 155653)) (node (lf 990879889489084556) (lf 7896017195049270280216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663171) (lf 8265069185507607035956) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 8117197971152999383048) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432583) (lf 3359067) (lf 84122371432583) (lf 84122371432583)) (node (lf 126455515504774) (lf 981870486713860124) (lf 126455515504774) (lf 126455515504774)) (node (lf 51132458639373) (lf 7896125303430559924288) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161132323242088) (lf 91268860657676) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 18143082815497) (lf 1135006070465912884) (lf 18143082815497) (lf 18143082815497)) (node (lf 1482805) (lf 9298167905236374257692) (lf 1482805) (lf 1482805)) (node (lf 1761481) (lf 9150666047623862812768) (lf 1761481) (lf 1761481)) (node (lf 2039929) (lf 8560199058696801173524) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 9297978747454954586128) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297269) (lf 1008919572671741992) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103322218701) (lf 1099000916034355242) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445859000902036996286) (lf 120958225186866) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 872488965) (lf 3473719) (lf 872488965) (lf 872488965)) (node (lf 1269903) (lf 8264979098121896673304) (lf 1269903) (lf 1269903)) (node (lf 127007486189767) (lf 7527109351664846848054) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 7305676339897124077576) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033517067) (lf 3260771) (lf 5033517067) (lf 5033517067)) (node (lf 129204361715851) (lf 8043591149838238384156) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322920488879339913230) (lf 7896125307828606435400) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 8117396131735627300876) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 8264825971336519286800) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 864790088797028392) (lf 134702322573461) (lf 134702322573461)) (node (lf 1117015867253129368) (lf 1004413776705437704) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 9445854497302812360888) (lf 801732000385220646) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715094462613) (lf 9298077826646756917264) (lf 101715094462613) (lf 101715094462613)) (node (lf 102816351084699) (lf 1135043453861691432) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 1004418177973239864) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 12348915768) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 6509830161) (lf 8855337958876459368472) (lf 6509830161) (lf 6509830161)) (node (lf 13490512009) (lf 8265105215404137693238) (lf 13490512009) (lf 13490512009)) (node (lf 16846250187) (lf 8117450172732132589576) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000833945388945089052676) (lf 3539313) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 9150422815860589019164) (lf 11745452199) (lf 11745452199)) (node (lf 16309248211) (lf 8855446071655795523656) (lf 16309248211) (lf 16309248211)) (node (lf 13724936101522781798452) (lf 111060070252556) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29139004497941) (lf 810727101253877776) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669463) (lf 1135007169977434152) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191345281055680184474) (lf 1004423672578670604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615733) (lf 1098969576329019430) (lf 8389615733) (lf 8389615733))) (node (node (lf 1269787) (lf 7600761203478323494936) (lf 1269787) (lf 1269787)) (node (lf 483357) (lf 7379517383576880857140) (lf 483357) (lf 483357)) (node (lf 942187) (lf 1004423676470984774) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 13154222148) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3391821) (lf 1122313) (lf 1122313)) (node (lf 1474692) (lf 8265123213309972791320) (lf 1474692) (lf 1474692)) (node (lf 120410282221707) (lf 8043699252721969889338) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 9003001974662858768392) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3416479) (lf 3154255887) (lf 3154255887)) (node (lf 32439284441139) (lf 7896125283639350624284) (lf 32439284441139) (lf 32439284441139)) (node (lf 1613973) (lf 9150566957436944203852) (lf 1613973) (lf 1613973)) (node (lf 16980549813) (lf 747678909252026388) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147957909) (lf 6715425569931664982032) (lf 12147957909) (lf 12147957909)) (node (lf 31339772715033) (lf 1116998268757737512) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839366271999406604316) (lf 1004403883113906214) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 974959) (lf 127554758180906) (lf 974959) (lf 974959))) (node (node (lf 2214830101) (lf 1080947480969150488) (lf 2214830101) (lf 2214830101)) (node (lf 1581247) (lf 8265006135112823734324) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 16375513183) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 127556905664586) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3359023) (lf 155659) (lf 155659)) (node (lf 270351) (lf 9297969744653746339864) (lf 270351) (lf 270351)) (node (lf 11953832472922519257092) (lf 8265105214304626065460) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15503777959) (lf 6567707497755597504520) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499205) (lf 3244381) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999399) (lf 1134992876326158364) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285601103884) (lf 9150503900445091135552) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657395039200706664) (lf 93467883945996) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784716) (lf 5756068777307456864272) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3557187605) (lf 819750793317302312) (lf 3557187605) (lf 3557187605)) (node (lf 16711950551) (lf 122606687084582) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 9932996628) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1253401) (lf 7527136352371890192400) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 1080981565829988392) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832738461) (lf 1004413779524010034) (lf 14832738461) (lf 14832738461)) (node (lf 8658067553) (lf 8560235103986494619698) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630618117) (lf 3326265) (lf 4630618117) (lf 4630618117)) (node (lf 1564823) (lf 7379562404179991855128) (lf 1564823) (lf 1564823)) (node (lf 7896134315035445444742) (lf 8855301946572114755638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 8560054936911655288840) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 3211625) (lf 13624254603) (lf 13624254603)) (node (lf 128655344099466) (lf 9297969746852769595420) (lf 128655344099466) (lf 128655344099466)) (node (lf 1071978770998050958) (lf 9150503904843137646664) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 7305793435686459179020) (lf 16577880275) (lf 16577880275))) (node (node (lf 82814444134824463330082835) (lf 702640709391581200) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443154581) (lf 963869282075574312) (lf 16443154581) (lf 16443154581)) (node (lf 51133398278171) (lf 122604674187272) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255135803) (lf 107763280150566) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416393367) (lf 8855446040869469945872) (lf 12416393367) (lf 12416393367)) (node (lf 855786745484361882) (lf 9150395804158429397038) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12987084341976450695200) (lf 1004411581708681284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9482761497348356702400) (lf 1044936275868319800) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 4764852231) (lf 4764852231)) (node (lf 12953329821) (lf 7896125281440327368728) (lf 12953329821) (lf 12953329821)) (node (lf 1044945627757707400) (lf 7379562422871689527354) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194667) (lf 108860778528776) (lf 7584194667) (lf 7584194667))) (node (node (lf 86321394720901) (lf 3277173) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452263) (lf 7600923335263932383260) (lf 16040452263) (lf 16040452263)) (node (lf 1728709) (lf 9298239987019668127816) (lf 1728709) (lf 1728709)) (node (lf 136905641320629) (lf 120955675049996) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182836931262867980292) (lf 900799095143464976) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 927843783054671912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1004396185324437524) (lf 1810525) (lf 1810525)) (node (lf 8389566557) (lf 101166478721066) (lf 8389566557) (lf 8389566557))) (node (node (lf 10537361555) (lf 9150287705672744402968) (lf 10537361555) (lf 10537361555)) (node (lf 4362510365) (lf 9150404814656219037748) (lf 4362510365) (lf 4362510365)) (node (lf 1990885) (lf 14966931530) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 8560280149878373056580) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271621) (lf 3490127) (lf 13745036271621) (lf 13745036271621)) (node (lf 15302295684) (lf 9150593950447406153752) (lf 15302295684) (lf 15302295684)) (node (lf 8043708269824413548682) (lf 9298140900131284402234) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194343) (lf 6124985642184786214924) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3441023) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 9150503880653881835548) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482261) (lf 9298167931624653324364) (lf 16443482261) (lf 16443482261)) (node (lf 8121147479) (lf 97866467393556) (lf 8121147479) (lf 8121147479))) (node (node (lf 6641530511650192507012) (lf 7600869285471334072336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 981894675969933352) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101305051) (lf 12819152934) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 9003001993354556440618) (lf 2105583) (lf 2105583))) (node (node (lf 6241361933) (lf 6715398552731947221016) (lf 6241361933) (lf 6241361933)) (node (lf 1581121) (lf 7527172400960118521908) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 122610311331932) (lf 2007269) (lf 2007269)) (node (lf 3359007) (lf 1098989367538319434) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 1138821) (lf 1138821)) (node (lf 188431) (lf 7527091320773662916632) (lf 188431) (lf 188431)) (node (lf 13758963909) (lf 9150566944242804670516) (lf 13758963909) (lf 13758963909)) (node (lf 66527500738601) (lf 8559955857719852957704) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 900799099506311300) (lf 3408225) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1333122668064743462) (lf 9297942725255005323292) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 120960038027460) (lf 9298140903429819285568) (lf 120960038027460) (lf 120960038027460)) (node (lf 1990771) (lf 7231925394598193938444) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 6715299469142098378768) (lf 9731956873) (lf 9731956873)) (node (lf 7852204085) (lf 927837185984806952) (lf 7852204085) (lf 7852204085)) (node (lf 1843401) (lf 1004379691844468744) (lf 1843401) (lf 1843401)) (node (lf 16712130793) (lf 990873289130475540) (lf 16712130793) (lf 16712130793))) (node (node (lf 31338296188949) (lf 9298023783451228373008) (lf 31338296188949) (lf 31338296188949)) (node (lf 864792845495992472) (lf 1080983764853276712) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826911) (lf 97863783407666) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 1044932977333436466) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (node (lf 2214830105) (lf 8043645190834743672856) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 8265042165009354391606) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465800) (lf 801715507710803976) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13624369291) (lf 3244397) (lf 13624369291) (lf 13624369291)) (node (lf 7315218445) (lf 8264961085922410414108) (lf 7315218445) (lf 7315218445)) (node (lf 63228026216531) (lf 9150512912042392404040) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 8560172032700990390284) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 6862891436130552741904) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 1135006070465789992) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 1004393985764278284) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 9002893904764476096550) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715094446217) (lf 9298275985030361579536) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227823600260169882) (lf 9150422825756193669166) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 14966882372) (lf 15101304993) (lf 15101304993)) (node (lf 3260675) (lf 891820485607211076) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 11208302727) (lf 11208302727)) (node (lf 12953329809) (lf 9150503878454858579992) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385855918146) (lf 8855301948771138011194) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389533805) (lf 909801898767892488) (lf 8389533805) (lf 8389533805))) (node (node (lf 702640716170477700) (lf 3375481) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16174817455) (lf 9298023790048298139676) (lf 16174817455) (lf 16174817455)) (node (lf 16443482323) (lf 8265069198701746569292) (lf 16443482323) (lf 16443482323)) (node (lf 139104933028069) (lf 8560280119092047478796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268876947) (lf 1008885487810969616) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 1135009369000722472) (lf 1515577) (lf 1515577)) (node (lf 68725718605901) (lf 1004411578487455764) (lf 68725718605901) (lf 68725718605901)) (node (lf 140754468946164) (lf 107763548586026) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12550627475) (lf 819738698689347608) (lf 12550627475) (lf 12550627475)) (node (lf 434205) (lf 7527109350565335220276) (lf 434205) (lf 434205)) (node (lf 1990891) (lf 14093639762) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 9003056050843736145988) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40133852274697) (lf 3293523) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 9298275989428408090648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 9298239979323086733370) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 7305577262904345001996) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 810727102260609040) (lf 13892722831) (lf 13892722831)) (node (lf 102816485367955) (lf 9298086840443081441308) (lf 102816485367955) (lf 102816485367955)) (node (lf 47834326425623) (lf 8265105228598277226574) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 9002839851673342902292) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838659603) (lf 8855247882485865283600) (lf 5838659603) (lf 5838659603)) (node (lf 66524279119897) (lf 1135017065582231592) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853197) (lf 122606687453222) (lf 14832853197) (lf 14832853197)) (node (lf 2056431) (lf 101167015591986) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230797) (lf 9150368770466037219352) (lf 121506572230797) (lf 121506572230797)) (node (lf 17248559265) (lf 9150485879449511854132) (lf 17248559265) (lf 17248559265)) (node (lf 7986815079) (lf 6124949611188743929864) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 127558113624156) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 1204359) (lf 1204359)) (node (lf 1319055) (lf 9150404799263056248856) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 9298167918430513791028) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 91268592222216) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 3959808043) (lf 7379508363183486566428) (lf 3959808043) (lf 3959808043)) (node (lf 990904631520952460) (lf 9150666030031676768320) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986896979) (lf 801717706734059532) (lf 7986896979) (lf 7986896979))) (node (node (lf 720655664502898824) (lf 7526956208386795044880) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973740181) (lf 1116988373152940072) (lf 101716973740181) (lf 101716973740181)) (node (lf 1646745) (lf 1004400582565707784) (lf 1646745) (lf 1646745)) (node (lf 17249018089) (lf 93469628776486) (lf 17249018089) (lf 17249018089))) (node (node (lf 10330428900450345598996) (lf 9298059812248247402512) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1116998273120764056) (lf 1117015860944044072) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 778319) (lf 1004411580903374904) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 111063023042616) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 2214797329) (lf 9298023787849274884120) (lf 2214797329) (lf 2214797329)) (node (lf 57729259970569) (lf 7896125297933001785398) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 7305793433487435923464) (lf 7315742763) (lf 7315742763))) (node (node (lf 1946296333) (lf 3441009) (lf 1946296333) (lf 1946296333)) (node (lf 11142112669538808283150) (lf 7379535384781250838556) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12470404365078690807826) (lf 8265123239698251857992) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681444) (lf 108861046964236) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161240211) (lf 8264843985735028801552) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 927841584031383592) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1004411577950584844) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 127554489745446) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805780617) (lf 6862891440528599253016) (lf 10805780617) (lf 10805780617)) (node (lf 8389140539) (lf 9150485876150976970798) (lf 8389140539) (lf 8389140539)) (node (lf 876647) (lf 1004413780866187334) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 909834884116725828) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 11208417415) (lf 11208417415)) (node (lf 319523) (lf 9150512885654113337368) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 7600959380553625829434) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 134149546344456) (lf 1957999) (lf 1957999))) (node (node (lf 918820095555379332) (lf 3506553) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16107700398) (lf 8855337961075482624028) (lf 16107700398) (lf 16107700398)) (node (lf 1810629) (lf 8043744298613848326220) (lf 1810629) (lf 1810629)) (node (lf 136905641205941) (lf 1098955282677858316) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516339658901) (lf 6641611572038928285712) (lf 99516339658901) (lf 99516339658901)) (node (lf 66524279136309) (lf 963875879145439272) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555702301) (lf 122605479493652) (lf 53332555702301) (lf 53332555702301)) (node (lf 140754468896988) (lf 108863060230186) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14698373275) (lf 918817891967893528) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 9150422829054728552500) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 15570108511) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 134153707094086) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 864776894657396764) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625469003) (lf 8855337980866691924032) (lf 59929625469003) (lf 59929625469003)) (node (lf 8855513644349823500462) (lf 6567788564747913576460) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 136347495235619) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620331187) (lf 8265123215508996046876) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16577650887) (lf 9298140915524447191126) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 8560172037099036901396) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282175639) (lf 7084369458605781860368) (lf 12282175639) (lf 12282175639)) (node (lf 66524279021593) (lf 1008918473160097832) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053766813) (lf 1004411579963850794) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 882803390747803698) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 7084360455804573614104) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 8265060178308352278580) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 7231754255613330292744) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 134155988795496) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 9003056064037875679324) (lf 286725)) (node (lf 990878240020267148) (lf 8264952076524132401176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 8855364995867386429492) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 8559919828922833928200) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499207) (lf 3391835) (lf 110510650499207) (lf 110510650499207)) (node (lf 126456052375686) (lf 1008892084880736284) (lf 126456052375686) (lf 126456052375686)) (node (lf 59928551661581) (lf 8043699256020504772672) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792662171752) (lf 8560036924712169029644) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10035172900632860393480) (lf 1135017065582231587) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3825639475) (lf 9150666010240467468316) (lf 3825639475) (lf 3825639475)) (node (lf 2040023) (lf 9298240000213807661152) (lf 2040023) (lf 2040023)) (node (lf 70926621122665) (lf 909808495837659156) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642887) (lf 7084387473004291375120) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719513) (lf 1080977167783411752) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709890863261) (lf 1004403883919212594) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105473) (lf 127555295051826) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 1564827) (lf 8855274908481676066840) (lf 1564827) (lf 1564827)) (node (lf 113812943986823) (lf 7379562420672666271798) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835915977) (lf 7453250292487068925960) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 102266259726474) (lf 8264952078723155656732) (lf 102266259726474) (lf 102266259726474)) (node (lf 131405532717255) (lf 8043699260418551283784) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 8560117989505461846028) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 8855121781696298680336) (lf 5570207763) (lf 5570207763)) (node (lf 12416622741) (lf 900818886352863272) (lf 12416622741) (lf 12416622741)) (node (lf 1794139) (lf 9127583752) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 101166210285606) (lf 2056315) (lf 2056315))) (node (node (lf 10268893333) (lf 8265105194513416765456) (lf 10268893333) (lf 10268893333)) (node (lf 138001260109995) (lf 7379508373079091216430) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 1004423675531460664) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 134152767569976) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (node (lf 6510092321) (lf 9150485864056349065240) (lf 6510092321) (lf 6510092321)) (node (lf 15638012101) (lf 9150593966940080570422) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 8560172030501967134728) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720907) (lf 3424627) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452175) (lf 9297996768450533867548) (lf 11745452175) (lf 11745452175)) (node (lf 14698569875) (lf 9150593976835685220424) (lf 14698569875) (lf 14698569875)) (node (lf 13724936103172250566708) (lf 8117477196528920117260) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182728842672787832836) (lf 819734300642836496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 864793387331960872) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 122604942622732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558109) (lf 97867943788586) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6107144219) (lf 8043483061248158040088) (lf 6107144219) (lf 6107144219)) (node (lf 1024059) (lf 7527091336166825705524) (lf 1024059) (lf 1024059)) (node (lf 106994141370981130044981282) (lf 122608834936902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 134153572876356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271623) (lf 3359055) (lf 13745036271623) (lf 13745036271623)) (node (lf 1867956) (lf 9150566928849641881624) (lf 1867956) (lf 1867956)) (node (lf 129207314800843) (lf 8855355991966666555450) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960495) (lf 1044909887589253128) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301739535) (lf 3506557) (lf 5301739535) (lf 5301739535)) (node (lf 63225878437907) (lf 8043699236229295472668) (lf 63225878437907) (lf 63225878437907)) (node (lf 2007189) (lf 9298140910026889052236) (lf 2007189) (lf 2007189)) (node (lf 16443547829) (lf 93468420816916) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626117) (lf 6862999522521609830416) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136297) (lf 1135012667535654952) (lf 66524279136297) (lf 66524279136297)) (node (lf 105181121531399715726917660) (lf 1004410480183771174) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 115457138689183988937637950) (lf 11409391658) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946329101) (lf 1116976278524985368) (lf 1946329101) (lf 1946329101)) (node (lf 1564859) (lf 8855301945472603127860) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 16376389748) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 13556875338) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 286739) (lf 3440943) (lf 286739) (lf 286739)) (node (lf 516129) (lf 6863008534118911098904) (lf 516129) (lf 516129)) (node (lf 97926681079912863791333380) (lf 8855401024664405458996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 7231790284410349322248) (lf 1908841) (lf 1908841))) (node (node (lf 110511187435657) (lf 3277149) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112241161) (lf 6641611578635998052380) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849541) (lf 9298077853035035983936) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194345) (lf 8117333081340843999244) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971784712) (lf 684626310882066448) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7852171315) (lf 837765192095219752) (lf 7852171315) (lf 7852171315)) (node (lf 15101255833) (lf 122608834625599) (lf 15101255833) (lf 15101255833)) (node (lf 13872496543863466164280) (lf 134150351650836) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13745439023113) (lf 8265006115321614434320) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184565) (lf 1117010363385823272) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353181) (lf 14966734898) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 945853785531105330) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 4630683653) (lf 4630683653)) (node (lf 1826967) (lf 7527136356769936703512) (lf 1826967) (lf 1826967)) (node (lf 8486430125394151096454) (lf 9150449851752004452406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465828) (lf 765686710691774472) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476787339) (lf 3260777) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064422538) (lf 7084369465202851627036) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1071978770998018190) (lf 9298077857433082495048) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 7453367388276404027404) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 6420169578360718196752) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 1008905279020367912) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357961242) (lf 1098983321566609416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 8117450189224807006246) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520954912905) (lf 9150593946049359642640) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078634) (lf 9297969756748374245422) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12987084341976450695200) (lf 1004413780731969604) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 1098979471933669432) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 4765048839) (lf 4765048839)) (node (lf 15100813469) (lf 8043699234030272217112) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 7527136375461634375738) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 891787500258377736) (lf 7315742797) (lf 7315742797))) (node (node (lf 112709673787525) (lf 3309941) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384971407) (lf 8265006121918684200988) (lf 131403384971407) (lf 131403384971407)) (node (lf 2007251) (lf 9298276015816687157320) (lf 2007251) (lf 2007251)) (node (lf 16980549875) (lf 127552744914956) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836931263069331460) (lf 918813493921382416) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651925142) (lf 1008908577555300392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817037) (lf 1004400583371014164) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389501021) (lf 828755797172748330) (lf 8389501021) (lf 8389501021))) (node (node (lf 10537361547) (lf 9297861658262689251352) (lf 10537361547) (lf 10537361547)) (node (lf 532509) (lf 9297978767246163886132) (lf 532509) (lf 532509)) (node (lf 1876163) (lf 1004418179181199434) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 990899677409542212) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541129293829) (lf 3162451) (lf 22541129293829) (lf 22541129293829)) (node (lf 1368103) (lf 9298167903037351002136) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 9150593969139103825978) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194319) (lf 6567707499954620760076) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3506559) (lf 9731956875) (lf 9731956875)) (node (lf 102816619602099) (lf 9298077833243826683932) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443285653) (lf 9150666036628746534988) (lf 16443285653) (lf 16443285653)) (node (lf 8121147447) (lf 8560090972305744085012) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 7896017190651223769104) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 1008916274136809512) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890977997) (lf 14966636582) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105567) (lf 1044928579286925354) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 7084333434206809341976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 7896107282434980642868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876165) (lf 1099000919389798492) (lf 1876165) (lf 1876165)) (node (lf 3440927) (lf 127557442535506) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 1204357) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 7600878297068635340824) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13758931077) (lf 9298140896832749518900) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642313) (lf 666607518889443336) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900803497552822404) (lf 3440993) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10920940896786378440712) (lf 6715425576528734748700) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 990904631520952460) (lf 8855446067257749012544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8255348851) (lf 7305712370893166362636) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731940489) (lf 6862873421732043227152) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864341) (lf 963865983540641832) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040033) (lf 1004384089891045384) (lf 2040033) (lf 2040033)) (node (lf 136905775456441) (lf 1044916484659019796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31337759285257) (lf 7527172381168909221904) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780468) (lf 1117012562409111592) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 794719) (lf 122607492759602) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 107764488110136) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 2214830097) (lf 8265006119719660945432) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 8855337975369133785142) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621449416) (lf 9002812823478508863496) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 892941) (lf 9150404801462079504412) (lf 892941) (lf 892941)) (node (lf 50033618214931) (lf 9298086864632337252424) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 882782500026875916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 7084252365015470014480) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 864791188308672552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 1004400582834143244) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 108862791794726) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876937) (lf 702645107438092312) (lf 10268876937) (lf 10268876937)) (node (lf 4362559541) (lf 9297996778346138517550) (lf 4362559541) (lf 4362559541)) (node (lf 1153045214564941984) (lf 1004418178778546244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 9002902928456405270596) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3457353) (lf 13355786375) (lf 13355786375)) (node (lf 15100813457) (lf 9298077831044803428376) (lf 15100813457) (lf 15100813457)) (node (lf 99739700883462732043010058) (lf 9150449853951027707962) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194637) (lf 120955406614536) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 3424633) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174669969) (lf 7527172387765978988572) (lf 16174669969) (lf 16174669969)) (node (lf 16443400389) (lf 8855365009061525962828) (lf 16443400389) (lf 16443400389)) (node (lf 16980582645) (lf 990868891083964428) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516339626131) (lf 1080943082922639376) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 900825483422728232) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398229021) (lf 9932890132) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153060609606975708) (lf 8560172049193664806954) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 837753097467265048) (lf 14698111123) (lf 14698111123)) (node (lf 1024053) (lf 8043618184630142189620) (lf 1024053) (lf 1024053)) (node (lf 1089999768121016514) (lf 14966997074) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3195157) (lf 1098986069003436100) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40134926016521) (lf 3342675) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120682653817520134) (lf 810733698323644444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688581) (lf 9298276008120105762874) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 81373255860236) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 85764591607836) (lf 11745222795) (lf 11745222795)) (node (lf 133603213615283) (lf 8043744272225569259548) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104422856248672278) (lf 9298140911126400680014) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 7453367392674450538516) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 9150395787665754980368) (lf 5838921751) (lf 5838921751)) (node (lf 35737953443865) (lf 927853678659469352) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353243) (lf 1099000915765919782) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 9002839868166017318962) (lf 2056415) (lf 2056415))) (node (node (lf 88521223348365) (lf 9297942723055982067736) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 9298059832039456702516) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 6272523563778688778248) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 14764834908) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3326259) (lf 1204363) (lf 1204363)) (node (lf 1564833) (lf 9297978751853001097240) (lf 1564833) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 9150666023434607001652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 747672312182259720) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885787659) (lf 3539297) (lf 2885787659) (lf 2885787659)) (node (lf 90068884532267569981440010) (lf 7527082315773431414812) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120960037978252) (lf 9298239982621621616704) (lf 120960037978252) (lf 120960037978252)) (node (lf 8255332435) (lf 7231952416195958210572) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 7600743184681767469072) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 1135002771930857512) (lf 134702591025331) (lf 134702591025331)) (node (lf 2039961) (lf 1004403881100640264) (lf 2039961) (lf 2039961)) (node (lf 141303956185273) (lf 8560054953404329705510) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428896601853558792) (lf 8265060158517142978576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 1135030259721961512) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 1004413779926663224) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 115461069619256) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1220741) (lf 3522881) (lf 1220741) (lf 1220741)) (node (lf 4362346521) (lf 7527172385566955733016) (lf 4362346521) (lf 4362346521)) (node (lf 1477237857281687560) (lf 8855355989767643299894) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7181262891) (lf 7453367386077380771848) (lf 7181262891) (lf 7181262891))) (node (node (lf 42333143965709) (lf 3457393) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328850567594852390) (lf 7527109337371195686940) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470512451469747699730) (lf 8855419050058031251528) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 112434676557187077582389300) (lf 8560181039900245147660) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161436819) (lf 8855139796094808195088) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 1008906378532012072) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 9396019212) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 11140956198) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416458905) (lf 7084252369413516525592) (lf 12416458905) (lf 12416458905)) (node (lf 483381) (lf 8855355985369596788782) (lf 483381) (lf 483381)) (node (lf 942183) (lf 13288333382) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 9002920942854914785348) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 13355901063) (lf 13355901063)) (node (lf 352291) (lf 9298086838244058185752) (lf 352291) (lf 352291)) (node (lf 120410416455883) (lf 8043681238323460374586) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211051) (lf 945830695786921992) (lf 7584211051) (lf 7584211051))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 16107552912) (lf 9150485866255372320796) (lf 16107552912) (lf 16107552912)) (node (lf 2007261) (lf 9298122895628379537484) (lf 2007261) (lf 2007261)) (node (lf 16712114357) (lf 6567788569145960087572) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537345173) (lf 6862972500923845558288) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558569) (lf 981890277923356712) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057693) (lf 1099000914557960212) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 8560181056392919564330) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 927825091356852248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 9297996781644673400884) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 15571083368) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 1044943972449714246) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760605869319544422404) (lf 3473751) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127005338427527) (lf 900805692213231644) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458688525) (lf 9150485886046581620800) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 6789149493632830849036) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 918833285130903604) (lf 13892968591) (lf 13892968591)) (node (lf 1089971177462849682) (lf 9298140883638609985564) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14430036119) (lf 9150593986731289870426) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 882786898073387028) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429659287) (lf 7527091316375616405520) (lf 14429659287) (lf 14429659287)) (node (lf 94300641405253634983526424) (lf 1080976068271767592) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101305037) (lf 1004418177033715754) (lf 15101305037) (lf 15101305037)) (node (lf 1958111) (lf 108863597101106) (lf 1958111) (lf 1958111))) (node (node (lf 720662262378037388) (lf 7379508360984463310872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 680003) (lf 8855355988668131672116) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 7305541231908302716936) (lf 16577798375) (lf 16577798375)) (node (lf 3375401) (lf 16375513196) (lf 3375401) (lf 3375401)))))))
set_option maxRecDepth 524288 in
private def p32808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c39a83b2a1bf074410250dd8c9202dc15650db8bda0c8c13650d98bbe188233cc6790cea175a763c997017a2b5a759c9cd017a24a2757ceaf1d8e3acc23c8ed69d8f3abc76384771d6d3b2621e85df08213b1e23e8eaf9d923b1c2418eaea01f403c86c90db17860dec5e650db86c20da45f450d9a01e282c4fc836313f9435e01f816ca1ab338c678855119d1434e23f847b1f9d434601684138bc6104a425c891109509ae2f7804104d51f6e44887daa19f1a443478784a19b00ec13250cb807609b2864c84d0fbb20d43ee50c78eea1da4862c5eb0d25430e0208268a18317442e98740a02b183480a47798ef21dd43b9827d06a608ac16850bf8ef21dd413f82d0895b167c07a84aca17b0f943d5825907ed42ee3d585b6a1731e843ac50b78cca0f8c07282c0a16b199432a86888b5f165c3ca85ae865b0cb485250b3902e1f52858c72f0f361e12857c4030b4a168c21950ad8e2e1c7c3c250ab8d36049436281f705d9205e4708816a153195432b8ceca14f0c9c852c03f04d5428e12890a181ea047284fd09f1f8a17947ff509f8bc2178c7e3509d827e132219bc3e1066d426e3e08844a0c70f7483150998052103a84bc40300b603fc2195073880616948398d6ea12b02b4236509383a6073c23650918b46060c01081cd0465423e41b908d91d62032845c21f04620472844c5970b5e07bc44a87eb91ca1faa830c6ef20c1421e74588668e5f1cc439785d681bb190433e40d981b2005406e5085815a11ba83dd0851f8a41ec7dc5085a10a11ec23c8ed0a10b3f9c2438ec4a107191423587370bad42067208e539cb611e4729507f8426043283ec7330afa1d6283dc48108f23ac283cc6650d1541de332827105851d762d280ff0eb941d60568470a0e7018421950719c82396c2438e02a0df41bc7e284851da141be24184891d6141b67668ff7090e3f02835c83d1137227444d50698bd6419e01d8268a0cb0f841af9063848e0fba830c3e104e2199416182150671417e1f3873d0cd61e1282ec5a107ce1cfc3c242098dae1d5a103c2070432082282dc31120b304940a6505786ee0d9461448e38bf6013c21047c191c61f0282ac7350f09414e3ce8752a0a321e447587de88170fe4205504f8e921b12826c031022e035a825c3f9082522d646988b4a09319fc16f50478b960aaa81fc74b0d89201e81f88068f6f1edc46686c4a08b1c040c4834e90b7216c81fc8e1108540f62f2802f082540ce093814ca06308ec10b85ad0fda23ac4494f4b87fe1a6409384c08fb322dc3ec403d807a1062797c1730dda06846d8c71111971f9444e88dc8ffb112c04c47f78e66151a3dcc5eb04cd026e05580d48133026c00980988f671c5438e87848f63101432480b708dd09ce2ee87c10f8a1ecc3dc88cb11621b0c2df8620800f001c00287b0826302ac16282aa825f04c4097823280df01bc81880291f8907de40b88e1119101c681e87f680df0394038806f00da039c08180df03ee09ca3aec67b095912c62d2867b09611d6e3ad87690eb907de81990310052009c0fb8ef88f631a6c175437f82fa0e0c0e141f7804609a42f680291f8e008c81785cf0b92183c01480650ffa1ec41bf81f103ee032c79785a51e9636c4796844d0466407c80a4f4b84ca05744ed4f2f84ca05744ef47b18bb617e481f87f70f6222ac31087091f2d1ff6011902f0b92037406b81fd003602ac05687fd1e963cbc132815d050a277c16690358b4a12b27a5c02304ca05744ee4f2f9e5e11f479547fd8bb617e481f87f70f6222ac310870905663d2a3dec7bd0ff940ae3fd88539122214a139c0e5206209ca811c7670d1623a4745c8eb11713a06470885a84e701c4037806d005200940138023000e001473990450bc2408c81782731d3e3a04384826904ca1724182902b0d361d2c35f88c90f62205c81a82eb1d160cc41628282a08b00a40128027004639cc75c9043865a41062f6826c909f1ec4427503f800e00042fc8274a06b001c002830f206940f647088aa905b00a40128eb088b305fc119437f8052009c01180dd01aa006c05580ad1df2008c1348023205e11d400480030b9217b481d8f331eb23ef47eb8f99050e18fc22c870904ca0cc4431830506fe1ef4416503b85663d527a9c63d0c763d4a439c7b710e540e62fb841ea063008c81850378c4222b63d988aca06b0e8434d82eca067008c818802304d200a42f58fc290371edc40d50318bde09a2139c001000e17e413a87f70f6222ac0148025004e008c739902f1d3e40cc136830520560cb48188272a06717642f6862120631c2475c502f864e0992816c5eb04d1408e01280290046408a815ce7306423a52814c5eb0bde3f4a811d02304d121863dc886090571e3c3864273800e0004199837f105609ca813c8e10fed20ae3fb88e1105540962fc8620a04717ac2f78eb4a04304443e6c899030f23043e641838306061c010501f830a0604010501d82f605e4010501b8e66074c2a3501981ca043a80bc6590182122a80ac061050d404e18e813305fd4046808836f06ae0dac5a15011a02230bc1ac8b64a0230d741b98b36a01f403c808837506ba2842808d00f185e0d6c51d500f86de0d5c1b68a1c9eeb073c0e98470860f0c1c7ba830f1f4d0c1e18a83071f1540363b8876903a20ec2206c3f90819) (ReplayFast.packedGroup 6 0x1a1a8c3c23b0b59461620a849ea307037c0798bad0cca460614e82c0a2ff1f3c41e517d907a459644d85b08b1316248b2517b806a09b28bcc7af0faa052a8bbc0e7094545d62f38632a2e702b406d51718f5e210a8b7c2570b6d45b62c085b6a1a700d4869516b822245a60c388990b61459e8ac85b0a2cb093c2db51638fca20f28b0c41d087d457e85d8094a2bb198c345515b8b5a456644d88c2a2af09642db42c38cd20b0a8aac60321e9454e3008632a2a3043c84c868aa29f21cc42451218cfe0b8288dc83d11364482873c84b0fdd438e01f90d38bd609b2868c1d31829408612280c1204216b285dc05100a608ca85ad021217d085e10b88a4a157043434490998fa22312844c66f095d420e01880d520ff006c04850738bca44da837c0cb004141b63378692a0cb039c0875061806a099282dc78d0abe16b2827c89b0b5920c6418889ea07308dc83f50318b2e40c2764c3e921cd384e13090aa985f08ec84448f186ce4182477c78b216923b62f0904e91d741bc83648e98b42446a472c48121a5238624390d091b300a476448d387c6438a466ce13185d231e2cf90ba88270fe420948c18b4641ca45fc3f9213122de1fd9038913b1e648324405880a420a448c02f20b522263cd820885d3098417443ef87ba0fba160c3e305810a7e12f829e88bb0ff422e442187f6108219cc3e1067109de12e827684eb097413a427984ba09e2161c3e305850af61f182bc866b0f8419a42bf87c60afa176c26105d9103e1fc840e908300bc20644bf87fe12fa20fc3fb083d12ee1ff84ba897b0ffc25e45318b3214c2251c59d09451fa642087e8825b2104096483f908220fa418c841106120a64208828902b210440a4805908220123f3c8410fcd1f4642087d0842f227410b486d913a21b242cc89d11111f3e44e87ce906b227442c47e5913a1f920e5c8350395004641a8010906720d441947c9906a1f223e3c8350f8d207e41a881e90eb224443a48a9918222fa435c8c110d5215e46088569023230440846a391b21a8a43ec8d910f9215646c8854910f2394443486591ca2192417c8e5105d202e472880a914323ac45047bb91d61eea442c8eb110921e6475887890cf23ac433482191d62082453c8b71199223e45b888e911b234c446485d91a621723f9c8e10fe51ebe47087ae90df2384437476791e21d9a452c8ef0ecd228e4768766914323a43b346a3918e1a8a2e3c8a50b8d1fd645185c68fe722842e347f19152171a3f7c8a70b8d085e3f982168fdb1fc410b47e98fea085a3e9c7ef042d1eee3f6821683971fa40e5412d8fa604b2008c7bb00211ed63da80108f5f1ebc008514d893e11c21d1c3df074514be2cc852e89ef166c27b44f98b3613e2252c59d0949115e1fe845688b70ff422d445587fa1152260c3ff098116b62cb85ac8b53165c2d445ab8b2e16aa890c2472241445e1f391168fef16843fb50eb87ca43aa87bc77521ed43b61f390eca2970e3474550bf848a16ba84ec79920c5425607d90bea12710148495085880a425283ac6b5213940f62029074a05f0fe481e48e3880a4212200c3fb11c500f6200803ca03715f480d4543807e40ba168c3eb05a110662008418899316842a14473880a11ca236c40508d911ae202846a8957169425544a98b4a12a2257c5a5095d0d361f4834c86a30fa41a8435387d20d4a1dac3e707690ebe1f383ae875b0f9c1d64431880e1322201c403086114062d1850086970fa41a5434f87d20d3a219c403086510be201842e8857100c215442d880610b2237c40508dd11c6202847087ef0f941fb454b8b42152a2a3c5a10a8d15162d085448a9316842a44f75880a3dd22dbc59f0b6d449e2019126865b17b4196504587d241128a4c19d228f225c3f0c8d90fc145160178410a28705348a0d0c9082144fe09390fea27b174c374480191b22002440c89d1101208e46c8822a2771634600513983a207fa89bc6c3226b1044899c84b119d44c609290fea25f0b1c896c0af055544ae84687fea2531f6c467512780c2183421945cf81f603dc010441187f2104200cc0190b9e09a2890c5970f3216b2874d12121d2276c1b08b38a1d30ddc874512586ee0d7c4dd51238e6615f43ab5121945a309c1b28b56a23f00d487a85c904d14476301902d00260a1a88dc1db01de08ca88cc2510385445e39a83aea0ff02f483f81ee8b63165c2d851158c0618ca889c66d0cd6175a888c89711af236446b4e139c2644444ec836313a944461bd8369166d384e1be836706f22842702ce0503d607b46f94e059c26079c702510f8c0618ba886c9cd078a28a2861c5ef218543fe1fc802f029643242084c2f985e43fa877d0ef15a60ee4562510b948e01cc4cd5109880a19242eb43b187ce0ec2883c2190446070a882c03500aa0242404c835101130be617837706c22d0a617cb6506ca30ba881c365156d4406110822f038543fe50e89e706be28ea87ed0f10492088c10150fb803a024287cc30300420a840ec83b2a1ef1db43ac50f580aa0a1a879c60b0c0e1e12175c26105d543c612481c2a1df0f141e78c56a1db1cd41d84c69991a2bb41dd8c68a1d71e841fb50e994260d7c51647c5916222443e250e786a205f40c28096a1cb180c1414e8b87ca094c1fb480d9d162032871c0e505850ece1f383b2a1c3)) (q (ReplayFast.packedGroup 6 0x460c0104a0b855619cc50552378cf603fc2575235a2661af289dc177227548ce19090a4a11f423c16051b983a243b2232c46503ba46e41d9520f844a44bc1d946379142483a31ac6350b9218da918c5cb002a11cc24e522f81ce08dc82d92238f9a04320b1c795048a488a0aac15502c600823f6c7ed021948b61229169a2d2043a90fc03101a9486e0248276a3f701d40d051ef8fca209a8f4c181069546c6331918b894621ac44c5183839a05641004829866e20a43b3516383a2080a837c58d044605ec0bc919323a641ba89dc6f3066d119623281db0a91434600e816ca0931e2c11b8655017a42aa611c1d70465307e2a482252069306e01c80d4980322b44224bf5849e47725f4d16307dd2f761f391fa979b00cc85d8020975b06d40198b33a1760242555c7e110720fba505c6492069125e20a849685f309643d5918a857b433417c8be915560af41258a0b21be44ea505ca0b18462fd417cd0cd05f1282e2c78aaa85f30af416c8c1f05a62eb433283e316662aac12582f90b1243ac60d8795179a300486886570d12230c44d85ad041a090490f91e914152f3655589018b22412217cc2bd1556092c61182f920c2047217cc2bd05b2307c1698bad11de22e484686550f160f8c5998aab0496240406f822501de03c48c191b1243e07fc5ee829b179a0eb417c803f004145b62c190dea2af07741d84aaba3de30045559157057a0f3c5f482550f420b6460f921b22da306a90dc2bd0476486a905c2570f3e45b28f7d15715560f3c1e28be917ba47ae3d087350b161d628efc5ed04cd46e615582a70c9246e28d5c26504ce0054823515795560f64611513b87722f7280bc87d112d302621384ae89b71cc415642bda19a0af480b8be909b60ee45ee873505c225de3ce875889b7136c15e858918361e644bb82450a9a16442be85ad18020ee444c80c117ba061c90581d10e6a0ecc0868bad05460a8407384710eba302280bc2bd09b6093487590172093150c103501792ee136c15e8589183615342c88c010182482c5d682d5183e195c7684c1585360eca15ecc23057a2fd61e88be8857b433426d824d184625dc15e8c1b0f5616dc2c38c010182196476842bd89b609344bb82450f1a47bc2d68893113242340c38bf5183e1ea416a83f7175a2ccc072920b021e01cc5058387179a09c415882bc97eb1e344bb824509b609348f785ad113222a444a88650caa480c3448bad0cc630241e3875d17ba113c86f90172275136e5558c15245a308c26d8c1f0f3a412406c8bf5245a308c82480d922ae1dd42c590b8a09325dc5558237017a136c60f82d5175a039408687cb211a48b4611879d209246ac8abd22d1846136c60f879d12ee2aac05e91df23d5412632e82c105663b4226dcaab09b630561e78be897eb455c60d44dba19a48b461187a1235648b46118aab12ee02f41e28bdd0e6a1e845fa8ecd0eae154c0f58c151cee077426d87f697eb25dc5559049166648b461180bd078a2f7439a8d410f420f9411b854d217e42d444c807300ee061c5058bf5021a094c06f80e707ee30241c3867b095e1e1421184250eaa1a94381522d87b22aaa443c8871129468612787a7234148ae127858723b948a611e8073021d489e073810ca44b162c24f51aba356306a911c66301ce42aa910c879112616c2848c0cd2121487e3329077101b2034344521d839a073c01050d18a9a153c868521b8f2a15742d6889911520b4c5d686650cae1a2290cc1710341485e0e98204a42b186c03b868721320442909c233068e0b423f6c1870fd9484684384a2a41f22e4344520d8c3601dc8a8520b848a039408687cb030e423444c85ad0ec21e341608c2305360a745ee920983a24382903c1cd02b2080a902c85b0821480e3ca82450b6247ce33280e5112622648468187115242dc8f9810ca4031dac3b98758a247448c26d8202a3ff1cd43ac51fd8cd2128a8fdc73907621abe3578784a3f319a416051f7a17e225440582b8a3eb093486f51f3856a1a228f8c73d076547be2a6855121a3434410251ed81ca199485551eb846e0f9416a8bad1666039408687cb030e423444c905b0b5a308c3b082c111a60a6c14e827117ba2f3439a90e1075e086411490eb067e1e128f4c3871799479e42a843ea3cb039408651e38f1a16b28f0c8991152061c449908d01ca199483c88d3051e043a8efc54d0aa61d643998c14a3bb1e9c2db44598b4611628edc4150929215e42b88988b131e7c2c451d980ea043a8ebc24500ea47562d891470341474e06981690401473605e91cca3a31e7c2c2916ea39f08943fb516b80ea45aa8e6c0e5053a043485b91cba11a1f2a8e4c22b03851cb639684510a61458e8b181a0a38f407c1a851c581da12928e1c73f0a95470620e91bf8de605dc27c51bd82fa0d3a8bbc66322ed126e227849aa377173417f51b983ba15228dbc6cf0ea546d62c69184a367105424c51b181be03d41608669181146be0be8350a35b015414251ab84b245b28d4c6710d25469e3018284a34b070404c51a382e606828d0c5830b6d467e03b810ea33b1834201519b8caa1a1a8ccc2250239465e0e38559232b1ca429851578b0a455a8c9c24902be08028c8c45f0eb9463e8b38688a31b095c8c5c57f0b6d462622f88e783ba1cfc2a4468da09e239a343c68d0ec2) (ReplayFast.packedGroup 6 0x5b62d185a5263500ce9aa863b006637c2062c0e7245900ce2e293551bb6003c242802d1bbe177c825884310de14a42608129097605d408f8e810142115c970863b1092223c453884d0f9202e42ca8cff006606dc86b86bd0d861d1c182816d03c203142b280e7048a16c44498d130f75435e0db870921ad33fe9aa8ddb001e12146ef85290c7602e42d08cff1a5a10f424e8ca699ff4d546ed800f0b8a12140168ddf0bbe412c421886f0a5212ec2608175014221144568849111e229c42687c90b7a10d49af91370d7a18843a3851d0a36167c2d08cff14ce157c1b891d526cb01cc062535f8c76377c384935f037236a29afcddf0e12171429484c1023e4b8405c90d78b424d7c86b81e10ad21aec24e8bfaa6bf0c841938d86801f13446ef8daf1b7636dc2ee869926c64d7c29483fd08fe217c43088730fde003c26053638b4616942fc85f71ace449c6d65361883611329afc63b1b714d7602a80969aeb35d48938dc6a6b7168c2d28d77224e372209ac5a30b4204d29acc03f04c937162d185a50bf217dc6b991271b894d5e8ac8688a6ab139c15b8d5ca5c314a497043258d5604cc1928300a1f7005c87d535391ae228a9a8c04f0bf6107a9a7c699225240ca9a6d1110e214d2e43e87d290e30df4797400388f218ec438887310ba212422d800308254d262e582aca68f015c85753458f6e21229a1cbfd153e154c5fd534188f6412a99fc127028d4cf62ea8430a5df4bbc426533b8b42169499cc0b70c9211ca99bc6ab06014cd600d80d481d703a407587aea66717b486553318b46168483a532f8b4616842d2842b085a174400d8472a65b154c527532b865a1d4a994c7770ede1d62993c14b225344a436253258dca271e4e3932514ca157c53453258aa61564537532382d6080a8fcc0ed23f14c862d185a119ba154466f531f8dca1d4a98ec03521b54c6e2229312a11f43240a350638f32418c0768669211d4c663ca90bf262f456434553158efe1dbc3494135826a10c2973c8a7115d4ab634d81250822210c4268849102e1f749735075880e41d269ec5a30b4a4ab49388d359a7a449c69a531380ae10b2988c73f03ba0eca987c3d307922882003c5e51192233c40b884b000e10428cec0612339492e888870c938f271c92589c8a0ab1e7482a530d9802187a8ccc21923314c2e1cf82aca613013c13a52798e4618ca414c6ef105111fe050847f24f14c1e2e284c0a60b1754156530390ea2072980c77b0d254a9e95384baa5ff0c6497ec1e720654bee3248470a5f306fc0d68232a5ef0c6481f81e7119e1f6c81952f586760a1a979c7350ea94bc62fc921aa5df1f740a552ed890e103a975c7730ed64ba63718754a49b1c0492652e7914e4b96176889125c70f2436252e182561a84260529f907e237a636cc6d18e2154c563481f89264a7a3f8c2ed103e1fc296fc7930e1a237c41f83eea5bb1e4c1f752db8a521302859c125005e052c85982ea8f7b1ef442652d985164afa96bc1e101b54b563d787d4a5a7065c21e90fea5a3005c00f80d6a59f006c06b52cd802e007c06d503f8d3240fa965c4f9083612ba964c7090d8549e6294845a9adb1e043b88d6d24f14b1e03e87c50c3d4b162f79066a58717dc30f52c1a136104295fc0290822426c03e45498996152295ec8530fdd4aee421841090a31edc42852b9852200a442688450f8e22b403f836921b14ade0098268a56b208c3e952b387d60f9416d487f83d60532435c86b10fd4ac60b99247255f232c0ce51fda3fa2c82956c04b00fd4aae025819700fd18f631e87f29adb4a8c6b65165a2ca209a954c1270d3212fa953c87310a14a9648a836312310a261f483eb0c1a018414452a387d20fac87252a18e861b1294fc53320794a7602b8402a537029431f845aa533111c31a529783ce053293cc3eb07ca49e294ac13f0d6a0c0a949c5e9088e00f240acc9d06d230b23b3c8150ecd4a462f68268a5130f9c1f59288a51f0aa415385cb002a09a2946c14b22521b0a945c6ab05f94a2605582a6a50f10ec2fb928580961082941c4370bee4362940c6a1025612fa93fc8a70d8549f600b826ca4f71a6c36152798d260b7293bc7cd24bd47f68fe835f06ca27f28fec9d306c22c92820c03520811ace1ef872b11411abe35986ae8ea303b48fe468d8d1a1d4293ac0b1014e12628c5c24501ce462c2d8527381a2092c1025271809200a403f909b081949be37681730f2209040ce87df0fca21e446e84f90e22106c307844ca4db077439f8546a4d703bc0788020a4d3022c0428020a2ff45fc1f7526784b2231a932c6ff06a5498e3c685510b59489e1229226a4c31054278525f848a16c292ec6f302ee0ce292dc1730dda13da92cc55119c9495e80f802105e20d3a7f5c3691fd542a61b481710dde0ce2674d0a91a0e196467452558c323eb2929c61717354946376924711ba226c44085b1041613da927c6171749457630c915ca49b0624280524b8aa2273a924c2410341491e376870c9fd705c491e4fbb9d5e23947dd84871fd504e609e81390465491630d843ea487156c2ae854f15fd490632b8a72a47f05ac0ff4c3d82e205cc61e523d8f22475612091d4a4770e340e1523987ce07441194c0981fa19bc604521983a20eca20bc58d01a6105c24f51d380ea48628c1c58d23a6))) (q (q (ReplayFast.packedGroup 6 0x11c3098032808f020c03f8237008e01149a584f8832b17dc2fc8d65032a4d6c68485f70bf235940ca935b052203ac9b1843d005203a418285b90b7e065c2f684df099e10446e2827310862134093886f0fba1f1c26081470aae07a48658d3c832b03a43078317192903ae2f985f70bf203ac271935a81d70c64074c5f70bf217c407580e926c61d146b480371b0206542f9c4e51ab100de0e08449006e4d720cac0270bee17e40749363099a09cc2fc85f701d24d8c0ca935b0b7217cc26e8dc48e8b168c2d28441085517ce0f5874d269d065607484e326c503a60ca802f0bee17e407583551a1a17d42dc85bf0b82170c2f885a30b2a16942f9935b12161044421884d10de1f743a29127215e05b40218d811146358c998831f04e6049c26084bf21fe05343d781c702e613e40c98dd101d24d2a3a2c195005e16e407585f70bf217cc9ad890b0822210c40b83550bea16fc2f88d690e8a43d46c088a31b161aac18f82ff1183007414348a3805e1044421886f102e049487f82eb031e0ce441384cf110209cc27c84be8e8b0cc419d8d8b024a0baa2f9c5f70bf203ac2f885a30b4a17cc21a843d085636046b481c10e0f00d49ae45f3832a00bc2fb85f901d617d42f985b90b7e17c489b87070c261d144608d688e8b00bc2088849114e1b1489b83551a1a168c2ca85a5224e1d1445188231a1e362c19a831b06762c82687c02f0822210c40b812505d642a487f4d0d8b46169468791271a1906466c591271ac503ae2fc85f71aca346499880eb1b0206440138273024e360a139c5a30b4a35c48938dc2832334240c881959afa35620c8c5f90bee35949ad87090ede1df4307872501d63604148859f0b46050c0138197220214946c18435001609cc03f40eb8bf217dc6b285b90b7e1dbc2cf85a30efa183c6c98da701d64d6c39287090a4a10d4224913726c503ae6d38d190bee35f43a385f91aca138c9b193310bee05b46e18d93024e343c2fa85b90b7e17042e185951a6a10d420890ff108621340ca819110de1f7426084bf029a13e40e388830fd203ac1918dd18b3e169460284df0aa6371269acd93024e17e42fb816d1ad201542cf85a30a4a1b5c36f84df1b8a37440a681e91a6a37b601880969ba316e42df87d50fb221bc42484c12096153c2aa8c1c9b4f346499885f702da370c6be87471b26049c2fc8d650b7206340a587d90fb621244678da726b6138c9b1890b0821369e2dc85bf2591364e3078c95005e430c9b14d198bf217dc6b285f1045e1df41a78d7d0e8e34646b48d93004e43d46914d938bf217dc6b28d7d0e8e34646b4822f0efa0d3c2f890f51afa1d1c2fb85f91aca34646c581251b02360e0cb85f70bf216e42df92d302964d8c3ed84e3119e4b249ad4d198bf216e42f885a30b4a449c215816d1ac6346421a8441024a065c87f93629b03168c2d28d23224e34626bec60f09b3050c26c4d658b4616946ce91271ac934d62d185a51a6935e681387be9aeb02ac1554d738b4616949894d45822e0242684c4e71ab1340e2d085a50922421264acd5909b3138426c4aff848a42d231ec25f0bb618f226cc7770ede35649958d5909b200fc8218aff1be21d3c6f74aff8e9a1d2c6f644d99ab200fc0078ddf0ede1df482185430e4a13646a28ded1bde369c3848aff20ce172c09882b31b012bfe6d3822f0efa0d446b98c4b0666364c0998321237648ca26cc76f0efa00fc82185430e4a377c68184d91b46377c6f38709062a05ac15e44d98442150c3b783f70b42136457f83cf1929136611085430ede0fdc01f8d091b520acc6bc933b0156367c06d8529092a13646d24d098b3e34242a983cf1935342656a8b0b06f22a32681c59f044208a42d08d491a7208143848d091a06154c58546bd80764a42247c03f04d1003e35e800f2676353415a848e8d7b003c24784e10d7931b660090d88d7b13946ef85db267631b415a8d811af60fe42688d7f11c221244538d750d321af26bad33b065a36126b0cd7d224e358235ec7490d7931b66ef84e726760ad46c287090a8635e2247cddf1aba123c2ef85dd257236e2247cddf001e35742688de92676360c6e88d75017216842d2848f08d618e42e58c6d1b7200b495d83ff04be1fcc35092331b2d31b699d84eb18d9123e007933b1aba02e488d802d1b72123c636511b88ea377c0078d5d1ba2446c2078db9091e02e499d8c6d9bda360c3bb876f0b3e088411485a1065a09ac6f8875306420ecc1028d9707421d3463652b989de37c288dc849114e35742688de922364ae41968df125c31a6436152b989ce37c49ac8709064e36a288dcd5d060a4d6286bc4e1093d35d62d185a50bf217dc6ba4dd1886a4cbc6e3843709ca36e26dec12b05d935ae1e092e29a9710f445f400f801e13846ac42758bf2012414782749a2710f495c4cff86a20bfa485c43d086e37040b68d2890b7091c3cc911b07dd12e63d784b90fe5003e0078d588e8f168c2d285f90bee352c8938d5482eb2bb42a98cea80672b7c2a98cc6801f13946ed93550172377c3bb876f09a2003c1fc85df005a121401981751b9e374c34c904b1086115c3f98753093a37443a4890a88af168c2d285f90bee35ac8938dbc82eb377c2ef8175090a00b423f885b209505d62688dd6806713440198dcf0c7637a2019c0331b99) (ReplayFast.packedGroup 6 0x3f1a9e3c17123a94efe0b993bea78b0bbc87653c385de43b41118352a78305c482151658f2245929dfc41d277b1bb427c5165848245929ddc7950b614ee63ca85a8a76f208c19c53b5842a12928b2d16521511f1602587c525854e6e9cd8e5aa76704bc0c553b18dde0da438853a5904e05c49d24d8181ea36029d7c8cb03414eb63ca91d49b0302a40568d8126f612aa7d5c74f0e963eaa261c4c30a494eae23c8412a753049c25f53a78f220684465870ca74b1f940d053a383120d429d0cf6f1eb210dc7b0539f9db23adc21b8ec0a73b396c7fd843b1fb53f7e7338fd308723f7a9cdcfc508723f6a984c5fb26114e667cb8e3908723e6a974cf551eba10e471451938b1a464a105c7230c69068e3ba876d25d1067e0d1820b033d4e5e411904298034364600840aa72b1c9429253938a4a132c2804c3798fa30dc1b08a44a723153424f50b386661a6c859538f86fa28e29c6c9e516c60d845a0538b9f5a38ec21e8f98a7130e4c04c538785f214929c2c79126994e0e32a8c8ea703195432b8caea6ff018414251e780ba479a9bec6550cae2e0a6d8c6ef1b62474a30fc04926c501c62fc827500e2187a925d29f0e2139a635d924b0b6139467288e69086e392a9bdc05f09fe100a9bcc0150036025a9bbc05500a60d4a9bac79126e709042d8533580264cd2429c7fb10a610028f3c341050d024e00a809290d3479c434485790ae16c2210c843109e10829b8c23b269945268a485b0a6df107427c536d8b16163c06c536b887610f47da47c58f8a01f29b4c049257d4d369a685b0a6cf1bbc3885363805201f484dd09b117d4d7e88885b0a6b7235c45e53559096352a9a5c0ab01ad4b5696a814c8127006c0495347876648640ec80daa68300a421e804904ea35e403e532f849607fa98ecb7f0cb22e8a98dcb6726270f1c5a3530d82e64752985c2bb04e94c1e40b82eca5ff2e8c97bc3d116c54bd634d812505d94bc6986840ea5c71ef413a52db96ce0f6453e52d3824a228a964c01b05554ae605982aaa55717342e4833b25ea0074181516b847a45aa94bc5dd259148ee0179340a4670c6481f52218bc24bda8e9c23d23a5119639f8464a0df086c8374e138622384a6b8c23b1ae135861228d608e8f177c3a3505587ce41528a5c02b25fd1cb6129923a83930724396507787c641da89bc28f25e1416e11d905a91c30fe447048d987f22362463c255118d446e01a902ca1eb03d484450b58f42452a80dc5a12035352e2ef8d4aa15f118c07c84aaa0b317f42ff8784a08315e482050438dde0cda5fac57317e94106261854783a6151a7eec47309293ece02f842c9c7b088c10d82009bdf19042394dd38c0a10ba6e8c05b0465369e12580f10465364e6e88d931b4e10ec7e14d939b2639026e8cdd11b2638f26e8cda71f6537167ee84371ff9369e21e84391fb1364e72c84371c99360e35783009b03169407a82329afb08fc0ce4d718aa616b26b4c3b707762a9a6b2c649016e16442be84709ac719cc2eb4d6181ca488c85f4d458caa1e2c3444d3d816a14dc2384d3981560ab2611c76d0eea1d4a474c25111d249a42d08c229a6f092c06890a09a6b09341fb4d198cc64c62687c36306c229b2686c791248d2bde6e9933b1b09228e34d82ea9107167c2d08cbd15b2157c66147e98f220904910925a8e8f10dc8a247458b4616842ae855319b91c6e2cf85a30b422b9457b854f15f11ba62a88a568d53049c96d4639824e04946c845f58b46168435484308b871aac374400f801e138c6da400f8d7a170c00786390522064421b85df0c1e325401781270822210c42688170fba17d438d9041263a0c1494b8d368c73003c2e186bd032210dc2ef860f192a17b401781270c72104442687dd031e1c6e68a8313252d18e60148191086e177c96092aa8beb049c350830921fe0d94175400f8be2170c35e8191086e177c3078d39001e00ac0938411109a1f742f681e7029a0c1413345c38d7a133c6a185c30be236922f9c87911a917c62f6832904cd170e307800f0056064421b85df082221343e387dd0be20a442e145f180564aac2e1cd2b20824c741828d9103ce416223fc03108fd16e62f6832904d90116018804488ff01546a244578a524c1c23f4273803e005c06a41958bda063a0c9c027255506462d185a51ade449c6e0418f806a09a2075c81704c21fcc1768639261503a61949040808f00c408b8094808b015408b81c1012100ce30785f10bf217dc0198d81268e32542fc85f70066360407483050be245ec82085cd26b60c5c1888d65008a35a419d82ff003a4bd2019c60f192a17dc2fc803326b6065407483050be20c4402280470147004c1324047a15e4bd46b440458b4616940c840338bee17e40759363087a00a468685f50b7216fc2e085c30b4616542d284e70e8e137c26784111b8a09cc421812710de12fc26085290a5a115c99d80330326063c27c88830fd201143d780a31ac100ce01985f90bee133c13984df1b8a16fc0ca84e70e8e049c0759363087a00a42dc8411108621bc260852d097e21343e387dd0e3634342fa859f0b2a051c2a980470c2629b2019c5f90bee133c13984df1b8a16fc0ca84e70e8e049c0759363087a00a42dc8411108621bc260852d097e21343e387dd0e3634342fa859f0b2a063428e814703c2)) (q (ReplayFast.packedGroup 6 0x1a1aa6acc2927d1534e80e88e8a4671784919522180564882412c7911049325e3c78c968ebf1bf43af53c186d24f028abc73f22ad471633491c48e271bf438944c58e6e13129d1c70127454dfe306937e89730ffc25c47f184c21fc2909c3eb24253d0e33d866f05b930a67a194d318523232a69c35f06f23102614c36718515226a4493baa97352e4a69836706f2309aa69cc3906be31faa65d07b29335264a6994cb1919534e1bc837d145d53467d28ea3090e3e5aa67c7910b59231e12088c6a99b121475154cb86ee29528b9c49322e5532614b88011071531ea638a8098cf322c63383bb15d5531e5a583bb16b15316320846aa98702cc1d2813b03bd53060d48232a97f0154a4b488d911a211a13cc0b50a7a077a027c04f04f144d62f2802f226a1b1aa5ec37914d952ee18d8352a94b52941af8379188d4d5e3ca93572771181e3038282985b30b41b28a38a2b71e548ad8688a9732d5c5b98363167152de5ab8b7306f6276aa5ac351060552ce17791168bfb17f4716c5eb0c613866716828d1c3152c6703828d1be952be4ee8b5906c22cea7a1cb8116b20d8c59d4e1f9e86399c1468e1e9e870a441458f42a77f17ac9df546f96c6216c5cd414189f60502a30d46f28c152b61e78a88a9572d841e78a86a953094408e54a79bf610f474f54a599320d9c61554a396c22cfc1b18b9ca94337fc21b8e069fc310f421c8fe0a93f141c215549d84aa43aaa4dd01d223143fe09385e521fd52664ee8b8106f62d62a4bc60705094d061479340a92b1a6434d8e328e1f1a6436246d18c321c3a0d1c7750eda1d540d186d12225502e3ba940aa927524c148828b1e79524e7d1828f1e4d52467d18f27051e38e2a47c673207a2f9aa46cf971c7210f47d153e18c3a186c67744a7a7c238a206ec4a701b9522e0179072a8cb178c87f5461a8c22b3a79bc04b00923cdaa1ed43d15920f146265437a8ca50daa44c795262d51861e28c52a87b0f3c1dc8abca7cb0da49f249bb937651828c7c795231d50dea1e9436a90f3b441588f668e1f1e4c38783eea90b0f146275483879e0ee456149bb86f626ea8c7c657231d520614e91f8a8171db4a05545fa776185c98b4d0f8c2e1a2a50ccd0f28be0dec50c547f847e08e44e0547d8f2e0fba19ac6ef066951ee9dc9479a2b21a1a8bed17d213951de21c8ebea8eb0904a39c795231d51c68ac93baa8df0f3c1dc8ac0a8db1b64392546b88be12aaa34c0c9019e407aa33c21b04560472a32d43d047e08e44e45463a8c60ef41e98ac0a8c731c41dd8b04a8c32adc1b089cca8bf343c623535fa6be0ef41e98ac4a6bf2c2c1dd8c76a53f29d41b08c4a9cd31e447344fbb8f224d7c6864eaf8aee1d4a472ceaf1f76239424484851f7916162c2849e8e1f4a7c387545d809e09da0cfc075033d514e0b58206a7eb05ac9fa48b38fba22ca412c79328a520464088824a8b7091c2d8534d8f221bb49a6545982ba43c2a11c2ef28460ec2952d459254a0dec1b4897ca8b3264c49483611305515e1229384a6e31e449b849818dda26026dec69b1b7946de3ba876d236d515610284e103fd26ee4df83631375514e3c48c9aa8a30f04626485790ae10fa9d3c241274d513e5678c530792326aa26c553190d512ea258aef077a2afaa25c3d3077631aaa24c3bd1579152e30284328a9315242a55447828a2abaa22c75509be1d62a21c6ab05fd2f9e07a84aa97b72f6c5f38c5507822b4264bc7910f26325aa20c0f100c54f3650d8363147120569e68814a87f31f4665837b148950f6123823b048226fa418c831074550ee302842a8cfb172433e4f77861a3ddaa1ccc9f15a20f2462a5437946e08d456754358f261e5c665467d8b9619f2a19c5610ab23382611c6e1184550c62f1936297b750c455483bb17b550c61e683b7158550be320846ea85b02a40538232a857016c21753b58dda10749da84f8a853190c155513b85ca44eaa13c0b30465502680e94090041509617790ed2847088c1a754218026006c06d541f802a0aaaa0ec7892837156c2d6541988361402a0bc55b0aa22fea818c553038e40c2a0ac88110794abe3768173255e1c42a09c4511fcd504632a86571805503e01d809aa81b112424a44c58af21312a05c6e50ea950260a981c28e270e0c38954078ba6175433e53e582e21bbc9f2540586da0af28abc2f722ad500e1a7834d030a0a12a00c3af25734ae41d853ff8eea1db49ff5397a72e1f4a9ffc58b0ea54fee9fd8352a7fb03b43e953fb84460ed29fcc1d127ef0bbc1d853f58b1a081a9f9c6431ae94fc63ba876d0ea94efe2fe862e9ac719dc6b15147847a4efa463d1470335161e2c3916e898b13142a346b58afe231a203c4070d6a175a9f7c1f501b51d7e179834e8e270bcc8de470f8e261d7c38745a98f1a156c2d45051a0a249229b0c06526c14fb60b893eb8f1a47529f4cfa31f3610dc7cb53e78b221d629dfc075277d4f96957870ca7c71e442d8482982e220a2822c2ef20894f867b2843d1ea94f7e0c48352a7bb05dc27b53db80e63faa9ecc3890e494f5e120823d12a94f563c88ba0a7a73b3c3848ed2a7a3380c767843d1d614f3e3af936ea79b0dec1b08c48a77f05cc9df93cba0a206829d7c17106d24ebc9b347e591021f9427b819f0966050c27853c99eba10dc7aa4dc59b8a) (q (ReplayFast.packedGroup 6 0x472e91391cb23f112c607f84b0aba709240ae8202aba30bbcaba55cf839a055c10155cd849a080aae5c65322b557261249238ab8f0df41bc8a3cab8b2c2c1be89ceab872a041e98b82ab830bbc1ce486990d2471242bc7950c2e215aadfc61d10ad534e04594d2a9df1e6ca77529d816a11ca37bc6090dee4a7229dc53b09e12cde1b6835b166d56f60b883692491518e1ba8b24a8730f3c4a14ac3a872518c56183d318e9518e1dd94628dab11e47ce464b815e02c432546c98d921b542eb55bb97420dd459852f38f424bcaadcc2ab054e191c1d85581ab023b3aadbc4330ba211caadac02f081d56ce34d82ecab6300b4978c5df0bf24bc2ad7c94b06c6251aad6c1e3024605329e5c17327964ef2828c37d02e641449de55ab8cde152aad4c0f52ab1221e0e38886a48b0d9c5e14855a776225c42a9244a3f7186c3ca91faa7c709149f155a78d360c2c0055141a28205229efc70127bd31b621e8c6d1a954a9e12994fca50f4a9c94355a5802a40b2853c5eb214d567e243959f1ef1568e322853508e1568605b8649055553ce29a94f2ab3f122426e8f8487171be41c554fb8dda53ea95ac171256a4f02745c7a51d154f9e3d093e6910f08ec2a985af110e14ba96bd2d7112156762e985cd0c65566e3578302a51b1a64093928cab330b2c14244ad84ae02b425687810cee3602a86c24b0405044640a8a708217042c106811090771e3c41c883b11ae22a4a868710ab2f088c1d855958a9e114429855938dfa0d441a982f3073914c62d688870a61564639a90b8a57f177c21e92bea5930a0c14085d12591563ea3c90beaac71e94ab1504f8f2a413aac6c5910eb5509e15380af284d562e1bc909cab130e049d153178f2a4c5ca8851cd846e4732ac1d5831da5561eac382bd06fa2ca2ac3c37106ea2e02ac2c58324cd5526aa4940514a955261b7837b14012aae11f8aaa825704acaa455839f8e121c7ff55819f86121c7fd53b3a76608ca635c3d1077231aaabfc5e30bbe1794805538f86f24e3aabeca7106ee3272abdc37714e955e632b86591a1555de2e885cb0c5d55d637c834eaae70bc41a55571a43a07faab7c041046317bc20c40838f0208c43b8821f07d60f9416e869320d2020c16d556d87ce0fa418e82faa2eb1c648ba556b847e090c49242eb8f2254a2005c5f906660a3431088ab204e205c13b800b05d555a601f902c89831a64260556793ca2a240a28b30a0d75444835947c849f074c127857304051fb607287ec8db70e3c1fb46cb8db61b2c2eb55658c0210aa0ebc1db03ad556eaad84aeaac70e2469a5561870242f2aafc1dd0e7e0ec2745c3931d15075e0eb8020aabb092c8504db186d236c2aadc22b0a01470e0ee91c28e6f1cdc39d85d6aab319bc81a555781ea12baaaac0572aa11bee2ff86fb0bad553601d80d490eb21d44675297862e4a5a67ac05719e9115622a954d0ac5554e02b844519eb4a742848096996316742cd85971962145467a5551806a025a25dc6990b32166c25d45638b32165c3a48562aa9f029c056903488ab16742cc863b08a912f62cc859b024e12f2aa6ce811115552e0fe9172aa931a84175445b8c76116a9cbc02500f9344e2fc80491086344c813921aa02f4eec80b84f88243048c0908125272d551e01a8055012915c62b89266aa8b09c49b38295100a237aaa1c6c90daa358aaa0c3e90df21e12438c23d00e621c297dc0b725f554d60309534aa7f18a431185d6aa7b1bdc392553b8f4e19bc2db821d095d54e64a2807513a554de4ff807312d154d6306842eaa6701e403b8912aa6317442e586329e2b1abc17e4f0794fe01cc4e046b19e2a3bfc23b8f068d5b1ac43568784aa5f180c1434997846a08dc48e46a7947e265c0398b688d4b1a9c3528784aa5b1a6c09588a3260612fa1dac735076940f681e873d0c920eca8cfc243233d54ae0ac81690b9d0b0e07682c2a9bf1e64a6f5529907a226c92f55278eca1c42a92c79729bd548e1f7821510721f843165521883648daa8fc7a5071e34d2a8ec6630d11545e1219516aa371bb43884391872218d21c5c38b235d546612180732a2f45fc08748b3916605329dec1732779545607f867b29fe1d728fdd16720f118b611e91fa8c4f189c31653ad80f24eb2a89c7a1071e51b2a88c79524bd18b6316872eaa1f108c91b470b8f1e497c44b889911ae22a4385950d8eca1a2a446c37b2139020e88d811c8103020c00080808ad340bc4468568aa171794448869b2251542633280e52419541e0b380d3040d5416215943b2a0718243c255018c2e2cc2a7fd0dd05a14ed63328d0f8f1e343a45ec6630f1e185c34588bd118621f49da54fd82fa070a9dac86d276953ee30b8710a9f3057c10154f7812a014402b84ae80b7100c02d9034a9eb015c04a46d186f21b42925d24b07dd53ce322846aa9e30e3469a54ef8dae1c92a76c6d729d7163c3ad54e98eea1da434954e78c4a18ac397545f8f1e517aa72c58f29c71b943ad54e18f26537e123917c902718a4311872e829f47e43a8886d1025003e0078dde8293053c00281488d071144331878b0ca6155439486831186216443685310947084c2514c51877a29ea566cacd18a20f2464954dd94fa2d9c1e48b46a8c70ef4584544fa8c6513aa6dc7950f1a327aa6cccc918f60f4c56d54d78c36) (ReplayFast.packedGroup 6 0x491eaf483d70796323a668c59f2bd233442958cd319da05ac1eb8bfc99a715343bb90b899a314ac0a195e90a9a1ddc3b785a30b421694923932b0f2a4ca46688cd3149615441208cdb2bce1d5c44483550d724ac466c532babd2167c2d0925121a94ca6923852b028657a42d086630f2a494499086e902d60904b05914928e60dc49be52518a5615343bb876f2655491e0af852aa29305cc8a446e98dd2293a674c51d15ad33862ac8bfb8a9a4ca2295d5e90a9a1ddc3b7822104522fec10096730ab233a46708aeb0cc61e54107c7530b4257a4573871b0ab2165435c86e50dae4d0c57686ed2cee49447dd92470a56083c9a9567786e62a026a0c24106ea3eea670cbfb19c23562674cd590a9a08a41108bfb040257a42cf8ae919c307a46a04559abd2167c2d08cdd19da33842ac8ae899bb59d4577855115cd2fee2a6859f17f63374b3b8ce91bc559de2cf85a12bd215345fd8cdd21aa133c2d095e92cea1534b3b86550e9a37c2b3bc2210452080c57756758aa6157c673560babd2167c2d08ce39826300a66ec7770ede133c3a94bfb97f616842d290851b992fee6eb95e90b4214a46718bfb19ce19546f14bfb8b3e1684af48ce10b4633742a687770ede1d4c35c86e50dae2fec672960b2172321a9a1d5e90b3e16849a15673abd2167c2d085a519a633542a98ae2ace301240258190acdf004c96755e9abd2378c23e8dccabd316842d290851bc612246a0471b8e8a1c6a084c23d021114ee29a853aa8931e348eb53dda8922b22987d30f137a0ef44df46f38de64f720e4c1c9110a224c2d45423870257a4a11834f0ed258d2a60c015003602cc04881bb29811b760188b328d9b1b7436685d6acdb0b64466566b862e065c94654178bca120c3a493450825304ea0b8bfd0aaa304ab34caa70ab2304ab33c66529a559962018d92acc71e54345485382e205cc4294dd180be37428c3c795230d59863d0931e979b2f34100565f8ed21dd439e8692acbb11c43228758acb7092488381fea24709bc8798603001d15f612687a103a6406c2be9122acb312e495d565781fa0082b2ac58b0eb54cbe066932eaca7031c066901caca315e4ae5c1d32c89540e9bf875d2a694af60e3823b0a61170e2e1872f12ed107e95e841e8947155433184a2a6df1dec3b68724a5570c6c955826c8213039c0b9807526de0422a69c55b2b95214e429945ca6131814a81502ba0564c2200cc01929a51b2600c86c88d970064365473780321cda37dc0190df5075e00c81d6aae30064ab8552b803254aa848c0192121487600c921c8c4f006431348138032204a8e3c019238d550e00c9542a9cf0064a73553f803254faa4dc0192935068e00c81a2a8d30064a345409803250226b1c0191ac523a600c88e8a4d30064934526b803249aa92bc01924ad055600c8154a30700648c14679803219e2837c01920dd2f3600c8bcca227006488950f9803243e2858c01921611cbe00c872ea03f006480f501d803240720c1c0190305008600c80208baf00642eb564f888618c2b26c1250d361fc2b25c51b11994dc630e9370abf7592c24c54fb844e57eaa2bc6ef28ad47ee3c794faa0d709048fd4d138516344a757c7331d5d091e123906aa33f039c8cf55d1870a5742a2dc79928b54a9e1c392a68db71e9436d556b848e55aaab9c1812ae5536e3cc94daaadb04ccab645cf8032173a3f2c1730fc9523ea47955693770fb44dd52518f2249428e9c36923a5592e24f857b08e559262f1865aac8f03d481a414f88a2053a8f6c79523d920363328795101a42dab22c24929f1485e1269216ac871e342d8564184a643aab09c24500e6584ab1fc79d0d2558f60739516ac7716448c2547d848651f2b1cc22b05a158de391862eaa330ddca8c563584360fdab19c7a907ed066611e8073033158c63998888ac5f117c60f46758cea0b42b16c3811a6957a63b9876b2bd20ec29b7c41d10ce21e4252876526dd58ae00c9199019a4872b14c79126cd589e33d942e800f1a6c00386c2ac4b0ec41d686471ae9525616282dc997b332456d8559197939860178e60a11f00bc0938e61a11e104239ec0190e721cf4a9f4e37a92a38dc3508e60ac473fcc3508f8aac4308ec11c8237131d587e0c487012725587616c839aac37179420851ed848a47b2b0cc24b28a9585e3d2961584aa0fdaa36c79b28d9584e0739168ac231be41a8509b8052426ab03c78f2c0d583e11f947cac1b160493354578c3a0d9ca2b514984824522873c5df0e8e17dc873541d8b1e5072b05c24706de3eeab04c5810eb521462ee8851116d50763ce91fea32b0dc41be82bc90db0904a0e48598f5234d2251c86d10b21144251919482131f2c08456078c2e36c2b02c2712151580e177832eac031da41fb55ff83a25732827d04f118557f62c580daa047186481155fb84521e12afcc6f9069957de0e883acabbf577ca8855f58022218c22e559785de0d341a587732b2d426e84d807ea8bb17eca2e55f38ee61d52af8c4391d7957be122810cabdb0914911d2230b5945463c780e70cc618648a855eb848a456aaf4c21907ed579e12690ea9fc711e47f155e5871e42f2af1c78f0c3221c2af0c66328e5577e44c8187244d577615b9226abb7091408795d9830e2264a8855d78446086c10151cb853a472aaeac66f0951))))) (q (q (q (ReplayFast.packedGroup 6 0x40bc673c1971a61334e09a84751a3a36640cb874491471a6c96985e5205e1d14424836924fd21fe11780370efa153420684f126620d3c6cd8d531b76362418b81250d36334c4518d21032e052c3ed88cf10fd228e34d8125006e366c18b91551ace0ccc4518817119221fe4768db8881b103443f8cd39aa600ac8348d3a90ff00b401790691a65170e2e1802f0052345a2e1cd53004e3482206cdb50e3200dc09a84750b3e168c669840d109a1f742e18323109a1f746ac84cf10fd170e3b78221006e0fdc38c84cf045e434c2e181c3201e1a2443f8d5099a71c6401b822f0ede088418290d303860fdc2e1900f0d1235441868d868b871c642f380370a9a08bc3be834f06a2180c2e1910e910715343bb876f0b3e16840f08759138d1b0e65380371b3a36b436184e7099e1c646aa8dc3005e049c4418cd3109a1f74189814a99a7329c6aa802f006e04d423a859f0b46103620684350a4a446c8804883994e167c2d1818d032e14942258d228d87329c6d680371b3a04d423a854d1b92179444184f11aaa4cc481783171b16210c42481250d36205c453874525a60da436148838bd6329c2688dc30d32220c66994171b8d334e65380292236348a441c3052149210601792ef108114ae3018630808b429c26c4037808a00dc09a84150b46169429591270a9a11343c1d069093d156699e8472808b14ac01b8135082a011467340378a5604d42a68559006e01540e08ded093d1566295826f0ab2377c0c88783026a15343bb876f0b42334c27284cd1a5210ec44184910ea6379c6eb8dcd1bc614a43a48cc2910715343bb876f044208a44414cd38a5609bc2ac8ddf0322334c2ac852b0f06373c64a488384021d4c4414dcf828615343bb876f044208a43a982031105334e21d84371a4115662958783026a15342d185a10b4a1c8c66991152b3a54c42f4855909e11e0e13787830eee1dbc8919175001d363668b933f1a5535062948dcc99cf4e4409a4ce5805e450243fc63910fd3386017814d21921032441c59f0b4232f444185530aa22b82669c1b90b3e168c3918524994f168c2d284432ac91d5e2d185a11b1a41d46e7471b8622542a344c5ed0d5649f417f452b8d120ca429546898efa08bc38d84d9194e0d4c34487571573146c28e839a8eaf1a2438d84d9194e1ddc11483b10ede15343ab8221040632546ef835515724c540f58ac319a6336e30b861b15152ae63bb82290ede15343ab822109b2080c3be822f06a632546b78ddf0b3e168428f89c721861ddc11483b10eee1dbc2a6875703d6334c4858ab899a74f745704ca78a9a168c2d09075063609ac2784ab98eee1dbc2a687570b3e36eca2781eb0e9a2a3455c8ad5051e1e649e34c878bbe00bc8254bfb9a3a352c6c4471b8e461df4117871b06360d4c85383290d120e6c861854d0b461684278851d2b3a1dfe218801720591d16817802f25dd1a2609a854d0b3e168c344871b071e0e3483491850a491c6e2f581350a9a09ac38d826c8d1304d42a6859f0b4614ac1c78329071a149420a86890e3700ec24f468989b2153409a9261082a168c2d085a504d2172c2e685598862007c7ee452b84d604d42a685a10b4a099c13290cd2461083e6ef800f1a26352a104c6630f2a45dc8438688833b039c3318655215505d6376878f204504d60ba859f2bd204d45fe854d044208a410793230ab104d6182854d033a04d413584f1214a17ac26c41358ede1ddc2a6819d0ea61564182852b044208a41048201214a173409a42098efe1dbc86290ca833b15341828ce1044208a41969333040105d6af4854d0eee1dbc2d08175033a156438d82090e8a4d0c5fd87530d721b5c6a08ce497f71684af4819d0a5605d4104874526860f2c5fd855305b224ec540807320c234a23a2c19d0e8a15625fdd44d1595082699689c2833b05d4af4876f0b4206741aa82090dd234d46438377265108260ce835502ea57a4af38745041255246468a2f06ea2f8a104c54d0eee1dbc10447458a9a083a0cec19d0a9a08841149322833b1d142a68777033a582c44482bc833b05d429595e90a9a088411485a10b4a2fec99086e9194e154466d8cd3195e06741e58143190e080405c810905b22692669cbfb2bd216843a2851b24b1329e5fd85a12bd205d4374874524b24c840b98ce719a6146c6534cd38f1a475403c8b7a833b336c1208173033a1f7c43c8caf279e4522668c16b2b991d162d095e902ea168c2cf87450e0a334c374852b0a9a08841148525040657a4990877f0ede050c272926f08961a4a3a2c54d2bd21d14928822102d6458c1078c6a8e8b57a42a685a1190e4944107c7770ede4c7a0bac54d044208a4a7c820f0ec21d1429595e90b3e1684b398ae71502147c3348175152633449a982d515954d4e84e883d1136497c16b893a99a357a4668837915954cae0248190a4a3088411487b9219a1364100420fa4a2083a967c031259e025292cd25919e5321e6438551191d4ca65c1855116f54ac600d8094a4a31534110822929f1491e1bc8a8099a31564af4854d0eee5984b3b9342841f1d14af4851f15da1e442ac854d0eee1dbc1074745abd216842a98745079e321a3a2c5a12bd2154c0f087452cea15343bb96610a3e4d0c6728b7b0dda0dcc9b8851d194d14ae2958ce119a24944923816b2c15) (ReplayFast.packedGroup 6 0x201c208430b803e0ab2184d27d266d083e09a830f061a34246af820f09b109b600990d0841f429c6d54135826a064618287b8828f004c1424135860a377c26c8c95062e04d4007819104d636ec21b8747109a1f1c830835519a61efc6984135992a0c5c6ef8305006e09ac6dd90611a62344c46c40378016137c6ed400b80160c2c26c400b828e063413686a9041e356426680371b760c5c0054037828e06342cf830b0efa00dc3b7826d0e4a168c29284350d524cc46ac820f032e377c09a84750bbe321c01787c310ea05b4451400b828e06342cf830b0efa00dc3b7826d0e4a168c29284350d5213349988d59041e065c6ef8dbb1a4236242ee87090d861a6c005426d828e083c29483690616003c199835b09c600dc3be822f04de0d446ef828d1ab2065c09a84750b4616941368d211a3a321c19186ab05fe211415e801d115a146c941842d1a4509b60a3818d0b3e168c13683090a4909b601a85ed0dbe09b2294c0370efa08bc185800f04de0d441078d59028e15343b7822104520fdc101852906da511a294c54d044208a410180370efa08bc185800f04de0d440a3818d0b3e168c2d083090a4a1b7c36b840d179d0c263b78221006e0fdc3be822f0616003c1378351028e083c0c6964a841f04d4107854d061217b4833849e861304d423a830b1ab2377c01b820f1b36321c42488a7028e06343548dab2662361c188869b11da36a2107c147031a0c2c01b81350ede167c2d1877d0a51051e107830b006e04d4117876f0b3e168c110877d061213640a38d21038614a620a84e32729051e1858c95061200dc117877d0a52003c13783510d1207a401581470faa409c27185f5088a0c2c0078ddf006e366c14680351b5a517419990db1b1117d61858529001e377c01b8309192a1a240f484e31b360a343be822f04de0d4401581470faa409c6b985f51b5a21fc6c446898a52138c29485ed0612419c69d45298616325426c83091bbe00dc2a6822f0efa430c6cd84f11b764cc418b834f1b121a6c94b88c9102e4b4c199852886130c2c184802f19290c26441830b1bbe177c09a8475209621343ee8409041e00dc2a6822f0efa136464a86891ade003c2788309266234741a7911e8d130c2c64a84d91bbe177c09a8475209621343ee8409006e15343b7859f0b461df413786890e4a13c42929331220235cc1848d871b1610dc4514309806e04940a58309062236aa344c0370efa08bc1a8830b192a377c2ef813508ea412c42687dd03d6051a2fac0370efa08bc1a883230d11051e0a38149023e049409383050bea510c6c848838616377c2ef813508ea412c42687dd041e10d426c8c950f862fec2f684cf110645046c6830522f5220e28e888297f710d41858ddf0bbe083c01b81350a9a4984998887502da228c6d58d8714c70c4489848a3908a22b4421902700660a3431087091b32372443fc33328b921d61858ddf006e347c6988d1d0e12569a3e1c30b192a136401b81350a9a003c0c892610a3a1b0c4518d1e8d8708bc01b877d061613642a68135001e4984998834f0a53447c6b7420f8616325418580370ede1df40a18529041e1f0c36184cf0e491f0e0a18529041e4cc41858ddf006e04d421a84150f86366c6c385df024a07ac73047c3826a105421a81430a52083c998802700ca0c2c6ef84750f7e1f0c3e387d9109a2fec092830902951efe148802700fe064c99546c38286298a107c221045e019401b81c3061604d423a86a91b4a083c2718db68a5308841178065006e050c0e1830b0a9a167c114877d0b4214a453194ef0406271a294c30b1bbe050c110822f00ca00dc0e184b30d52003c147813508ea10d420a852924e2366a294c30b1bbe050c110822f00ca00dc0e184b30d52003c0248027051e10d403f87bf04ba049c1ff87af026a105443a852910fe4cec23a820f1af6027c3618d3a94c708841178065006e070c2cf85a30a4921fe1858037026a11d46cf820f09c636ba43ac037045e08840a181c30b422782361c5ed0a9a167c11082290b4200ec101932504d91aa61858037026a15343b7859f0b461df439292610a490c2e88d830b09ca00dc43f86a914c634b2354c8750616139443f86c30d5233dc6738d5899ef0c2c88d8d252676340c68d82b51a29339e01b81971b45334e6d58ce71abd298e6ae81971b5121fe18584e30ede1ddc2a6875310fe1b0e3a686c290ff0c2c09a854d04521394110859f045e00dc88d81c30b42271c100849110ea35045344875844208bc18584e5006e446c0e184cd09c604d420a8ca70a9a1ddc3b785a30b4a370c6ad8da51a56065c43a875314be298c20e8a4890eb0c2c26684e31bd61d246f446a98616138c3b787770a9a1d4c2728135082a329c01b85a30b4216942948cf7198633f420e8d9d1b92355418b86990d5221d447646c38616138c6f344579d0221bc22b440dacd2157c2a88aa4861755a488d887f045e00dc2a6840d09e24cc436182210386170c6698d511abe353c34d830b282e3572669d331006e228c6d58d870d360c44a0b8da891474cc4451831706123662451d331026a11d42cf85a30b42228c08f8125086234746cc86950872065c2f2902f228221240f088a72542271a451c13508ea334c68b8817114634ce6988df10872065ca324d17826a11d43ea88430296)) (q (ReplayFast.packedGroup 6 0x35767138e2b08ee388a6adc0a927dd356636c8d558f361d526a9c287243a407c0224d518a0e46726a7c225043a080a6a6c7730ed21c92698cd4d1a622b226a6c3d1079e2b826a4c1fb03ea01126a3c3d1287124de49b83d91329350e56e83cf18f9350696d83cf07a22a3269dc18b008934ce80e86ae9a630f646404d2d89fe10b2695c1bb03521882694c1bb03520112692c0490bf24b1a691c1ab037a0112690c62101ad347e90e80449a3b046408980449a3719a48c54d17816a011240ac1370315044640a93cd022134563a7874d1ffd344e27a82fe9a2346bc1c585ff0c6534262a08d038c8a11ca2d1d2b30b4533f67d0874f1f4933de28f809899cf1ccc0ef473d87ce1cf40264457824e07a401584570faa053266ec1d90089334e1f287a90b292b662af855115b107660ec8ca783aa008264ac59f2841321e935811c97f708748e44bdd87d205f40224bcd848201e442a41618f22091403b95be82a7054c0b085ce975b094407980448033046c08a80b72672006404b830903ba4372599c38328b12bde177942294c71424b0f490ba212126247bc5cf05a123b616295a080bb017402c8044919708948498f750ce612ba45bc5dd2049228e1d28044910717948a2487f86224b4a43ac8912192586a403c03310b51f2607f90888f871e449d888cb2b791efe05980448f671be49ec478581ce198c906477d849a44e23bbd38119561964666476fa0222c8415e83631649002e0058dd08eaf002c59946dd80161b723a3c00b26111d1600594c08de3002c5e646c380163c52357c00b2b911ab600593b28d53002c3d946a580164be2344c00b284d18f6005959a8c73002c6c14621801650b22fac00b0d59170e00586a48b4b002ca8245a38016457a2d0c00b2a81167e0058da68b2b002c82c45298016433a27bc00b20a913d600586ae89ab002c91c4139801604e225fc00b175912d600592128943002c5ee4309801642ea119c00b21e5088600590ac841f002c858416d8016417a097c00b025d01360058784808b002c1194037801637442174033a4863372007c37b29bd002e019911b008a002c4858dde8017011401b80330896377c2ef816d1b823444032800f0016376c2ca84e11ab200bc11084df099610446f38dd7108621344248699024e213c43787dd114e12fc260814d252e1c3c27a81c7046a06843ef88850f76465c02684a1116d00de02284090066002c6ed859f0b4600dc29281b709be132c0c6820e806f00dc382800b1bb613842658d59008a003c6f3948b0d32375a117c4b50de213da114c5fb0fe50886007800b1bb644fc6eb84d52662379c03f8d8e83ef1734317407f8bca298a019c0331b4600dc019800f0016376c3b7877d1a52137426584e10b8607dc03f8725194e08846dd8deb1abe37240938d3284431c1400782211aa6356c6aa8699087241ca110c77d0ede1c942f58705001e08846db928d0bc236e2110c00f0bca59ac6e190670872350c0f3914080ff00dc0058ddb09ba132c27081f70b3e01fc2d18525086a083e0078d591bce375c87f8db483ef002c6ed84e11a52065c6ac41918d360ccc96981f7252d01fe019800b1bb613848804033806601160058ddb09ba36d2019c033192a377c007800b1bb61ddc3b7859f0b4216940178045007616e43aa84cb00fe11d4842859303c206440a687d91092236469684791a49064609281270eae11e46f4407f80663254022803b0b72002c6ed84cb1bce01fc09a863880ff377c2ef8c95005e412c42488a7109a1f744218817001e053403f8de90d3235ac1768d97026b0c6c866407f80fe375a022c0331bbe32540058ddb09be132c0228d151a92351c6a188d900ff21244539232808b011499d80331bbe002c6ed84cb00fe21343ee8c95005e04d41588d7e826b003c97e407f91b223846964045806632546ef800b1bb6137c265802f001e011446c884d0fba079c0a68127056e37a2022cd311a5634948a590c90d5100ce86190690e461ee418d8329008a170c007800b1bb6167c2d184cb00fe06342928435006604d4b0d85e5109a21243ee88a7032218e40a681e71a8e48cc6a14191801e356c81f8d5c80ff002c6ed85a1044208a40ff859f0ede1ddc3aa84cb0b2611d424c933b006604d403f8d5d0566353203fc00f00fd04d66a98d3b1b7248846db407f8c721d12019cdf1056e3522007c20f0016376c2fa800f09aa4cc46cc400f8bea04d41078305061236640748d1d0322377c007803304d63622019c77d045e09bc1a9828f2ce200cc09a8045041e353c01383050bbe10f446c884d108a1f1c456807f0c420634382839886130c143dc8777045214a41d985f5060a18f41358c9500561a246ef83091bd636146988dbb07fe049c12f809f2ce245c446c4689860a418231ec30520c21ddc1148529076617d4182826b1bbe00cc09a8305061237ac6a48d851a6236ec1ff803b11b24aac6f888431aee409c31e828f24361a5419882fc86130c142f683088a5317d409a8045060a0884114852903fe06446ef8c9523be1a22354c5df24751a26294829b060a2bdc6a4868920c234c2344c1e7060a59c401580a11bd6049c1ff826b1b76177c23d88d9087a210c426908f0f5e1f249b288f68beb064418c8c948a530c148664135826a0c1401b8dab063235448718c9489b3) (q (ReplayFast.packedGroup 6 0x9469247c59c5220b47b28f1d051e1f12762d5a12356126483d940b2391006686180191b9e0b5c6b78693022a19ac16c9487032a52fc3c087750ef6568487a8ec51eba0d549b750f5886a44a200cd0c31d1a373c16b8d6f0d2619ac00c90f524720b64ad0849920f6146c8e450f5822a1e0421a91291d1900668618dcf05ae0b6487a8d6f0d261dd491c866b20c2006418d920d1d1900663c0877b0eea006408a811b1d1a4184a5f87810eea5684a14928f093241ec00d80b3008a4724047920d2b2e141440a52399b9e35bc91c86928d931b243aa5239a816418275fc44d273a433483385c91ff63afca5c82831f32362479450cf805234926b7cdcf05ae0b643b4879d1ade045c867523186360ebc62650cfa30a35d48674d89851e362278ac2b31e993afe75f8f14a43734c40e88c4ca19f430c22690cea427407c80e839aa35b2d5c1e88b749a4b0a3c6924d6fa18635ba3e2c5db0f89433e62692191a6135be6e782d705b243d43b587690ee21e743d180191ade46b4750c44d219e3a828d6c019031e17242e591ad1d8a433ead094869d8b126483d8ec51ebb41847d2831b241a521a6b7cdcf05ae0b6487a876b0ed21dc43ce87a3003235bc75d4ebf85de313275dd0cf1d75051e13382650b92051a75dc44d1d43126483d91c89adf373c16b82d921ea1dc43ce87a30ed61da400c8d6f1d42568475e82b51eb93a860c785c9235a17648308305032a126483d8ec5056e3a8475d8ead1d7e3b0c741854306360ff431d85f91cea3a5c0178875078a5932906d2b9251d3b161aa8ec5235e52626b7cdcf05ae0b6487a87710f3a1e8c3d3876b0ed200646b751c998f20f446574d6fa39235bc867d5a11d193b16a5c808f119935be1fd849920f60654830818f0b9246b486782b71d623b147698e850c7609741468ea30a860c6c73b8d6f1d31433e867808f16d1472615b8ece9d9311cc29b849e8033430c00c939d273e063c2e485cb235a3b24ad082b12741470e05a81d708e5465e7ed8fc5086e3fea00cc019230b430c6c94019a18610d40c780350b92172c8d68ec900323a327afcebf056a3d7a764c03520c2126483d8ec9063650046354ec9886a3b24a6a5129855602cc8944dcfa0d2373a8c1c0272cd5394e7298e48a2f70df41bb8ad2a2bf0df41bb8c7ea28b09c46194dcfa2be422ca3391450c52188c348868f05ae1ee48168013002e00fc8d387190e2a1c8c6e783511b3145c63228740a2bf4514314818ea2ab191c1545145a28a2b567469486958f42c45638abb078e2b52746c2b705663a328a7cf4d1d460ad47d2514585ae4a3c348902d002a0aac0b685d50f72446c8cc864727ee54c428290caa0c72d645be8b7720c62c4a8a0c647009944c6a5e8a36a253348c9bc512396ae537c5b75101854e368c3444d2d801634b402250ff8e0206241a8831b27bd43ce76c8e09051e3a2273dc2b705663a446fb828f1cf5439e284842c9d230adc1598e90885b10ac21690e38b924ada7a7c2b705623d3a6ebcdd7056e362a86dc9d313b20dbc4f350d3966a27a41ba8ba48edf1dbc15e8379248943465a28b6706c62e92867c9dd16fa2e040078b5887570eaca7d50cb8bfe1c0a563c3b907a22b1a862d30f139d31ae6358c4f078e323a858c3cf07b20f1462c4c4da16232041e38c4ca1771e743aa50b187a20ee463150ad87960f541eb8ad4a15731e4a6f8ca8a14f08f449e494786fa0da44a350a592b201d45b94c438dfa0d4a612cc43184a0f2455945f58b8617d2116c21f045a070a849c0b30559424672a8e6308ee3922847c78f0e21341e3c887891a0d3e0671a8f8108723df2067c0cf0192526a842c1971e19417e07791829b9f0f9c026816d1b9d41666de9303250141567cb87091f8d024e691809288af3bc47cf8ea31f3a115c7d0503f9de23e7c7d38f97205e453c9544139827210c2812c0c72121408e31080da9b47006c6d14fdf801610ca231c46320691ece3d287b29fbb10542264f15a0ce1724a014e4f8016100a6f8c05d050137b63f489729baf375ca50843d28ed37ae0668d529bd3164c26591c2870b1be41c2946c9abf099413380131abd2d2e54083c91695379e1c191bc9bc70d845a24ddf84660a1a6edc23b046e25526ebcead1d6a10ec6fe4dd184b60e6c1a080449b9f1ce42eb4dcd8abe2a7a6b5cd6b1941367601d934a985730ac6ce8c989b9331ec03a8a369b8f090448c41c98ab607222fac5f509e1370e7ff87091ff5370678b8eff087a385a2bdc4990af64ce26ddc58b093936e632c92409b6f48dc99c4db58e8e10ba37ec6ff0dfa175a6d7c2ad0baa0c0a6d6c0d7031618826d5c6450099231e46393729b530a8c2eb4da78b9634e26d2cebd1d6210dc7674da3803e062a6cfc4f520250506112822b0b9e050484b4d759aea172c8334d9d86d228da6cdc3d91479054e10e822b02a6070a6ccc63d065d365e6fd8e9f08723a8262ad3a30a492b4656883c518a9364612481fe9b1f44a40a64d8da7923d926c5cfdf26d6392421b8e4e9b1300a42ef87c48367030c0608938834f069c0d980449b0f4f4c7514d85a94e3a9a6c1c15724d5261e4c383c7132935fe27f844c9af71ec483d4d779ab21dcca364d73815203526b7c69b21cd35ae61883691479359e00d94289abf17241434d478066322249bcd47126d) (ReplayFast.packedGroup 6 0x11cc92cc575093d415e00a92b098a7415c6294c9999324962937c7af257549a61bd8a7ca4c3174400d8284a2630de41bb8a5c993344c41bb837d193149665b08b9d06f6278a615c37b06c6287a50cca191855378e09d80449ad30bdc1d74b4b96962e0a629ca2f06be2852628c7a30e49313ea258c4e986349646284be5986228f2567cde313d12b065608acf17ca0f046294acf9ad20f345ec4ac1959e35a45605259a9ba0f4c1dd8b5498a32a346288a7ca4a30bd41d645398a72164a926c24b0af20812922c4c309e1395675781de9c03204c85d447b88f6380423c8e0888f7121c23d8e54977b2ef41388c38a48702cc1574c4f989e2b2c1e48c8ea483060c27d80628d1b1e34346523b9cae3f0421e8ff4a47300fc1908264a1c70a0c8718280a46302d4236521b802601746ad875aa41b18ac2eb51c9818e033401051b783e246628c2c36b06f20af28afc735217545161bb94dea253055c0b3802097d305cc5f450ff8496034408e50f586aa537a873d5ab0d251b2e349866b0cda1b2a867ce83235d431e9ff963ea1634dbc349508b97ba02d4934501187ce4042366c7a30d2619ac33686cd26dd308e611908aa14709bc14182339ada08ca845d1b72225418e9ef937f249905b62e885d50e0605b282fc7471c9d32f6349906d1bdd1c5e3d1868f0e2e1cf2516d15f145a0de45234ad9997a2b6457085531985411e12b811ca023025c0ec8d22953742b454d83d1155934ee00f80b51a752a162a7855d15093f7e1e28a9a9eeb0ee41e78abe9d7f031c0668ebe9ebf31e465783d315ad3d761bd83d113d13d461e8909d173d3c76aa784328faf156c3eb4f1b82760c0a762c3b9079e2a62760c73f0a913afe1f4901f0042011409d83529d77368c0224ead82d655c2746d467223130c65b383651861167e068824b2116519c8cc811d0b3e417a6f3d199211642847ef4d3b861234ea6e7c2ef1bcd37062ab8553195131365c98557150d28eea3494668faf158454347c196d245145dc4511a32a14441b583731475144628882bc8edf4634292451186fa0de44fe42d9a99a3e8216bd5c316b105761f38044811f40443b7407b9ff610f47e240199b9e01ec3d186930cda41b400c851b293d01ee03d808f022e144486682d71aea419c8638e8d00764a4485d82d9189901ee756808f1b9e045c28890cd05ae35d483390c700321724746803b252242ec2e58305218606343c0937f05b2040c21a937b158e42c468e80d102ba58ac7ba8c6b1b82010c7298f3f004e05243eb87c100f60a3c7fd4ead811e373c08b8511219a0b5c6ba9067218e3a3401d92912176430c16c8e21189b14746264e8d80760ebc9a3831b0642033a710c2b3094d374e26f875499eb1474a5c47c5951629e41b18a7c8f031dc43c086928a23023c6e78e8305ae00649bf82d90a220e6c1ce9067007633d487f85c900be484c21995ab2a9d144628884351b9e023c08b8e8305ae00649bf867f0206430c833803b0b9217646e9966d0f89374e9d18351238e017c05695a908651f166e98e388a23373c0478e8305ae00649bf87c50026006c02f90cd19ea471c288966d1f4933d6a5d961c8a23040c33f8dcf05ae00649bf90c3011e419c2ec87c500263a0c00d91c72cda045ca46851119ea374e7d18f97219e3c9a67ac2b31c411f166e7808f0232044c16b801926fe0b648669067007617242f6842f080641b4ad490ff0ee202b41cd818300423474097813b065d144604782d71ae9023e6e7808f0f461a4c83687c505ae0064a4394290036152c2888dd2811f3a3404790a30a3a439c00c408f9d1a00640c78035011e172467a4e8d9b9e3a0c16b801926fe0b64756961d073a0c6c74683529d5b1f146e78e8305ae00649bf82d91f4a23341a88e8da8ce017c7464ea180ae3a3622295508f8b1f147464e838ed64c02712c35106a60c6c1ce47c580320b5cad095a91ace37fc3e284329bff004c00d904704d1359e2e485d1283e09a23e2c5052186373c16b95a120f61264ad491ab251e0a6c6ff908b00324dfc16c87c5085a095c12890ff1c4a1e8cb2f86931ace36d2712d499073652448314dff8032063c01a85c92aa536262e884329adf0d44ae083528f8b466408e80370ba244ba00cc7c51fb6373c00c81170f8a4e746b7869305ae4fcc3ba82d90cfe040c86190cd20ce1134a0585ed1cb648c43bd936f1d7d1f166e78d6f0d260b5c00c8119022e0b6433f8103218643346c9844d28161f146c482b320ce176486193f30f0238947a880291a4a37fc78d4d898566373c16b82d91ade1a4c00c811702324334a0590c3089a364c3c08d891bff525c90d805c9b13040c6e782d71ade1a4c00c93f32186045c6c9867f0f8a37fc7aa8d891e3937fe9f982b31c511f169f982b31ec900666e78d6f0d260b6416b867f00321f149ce90c3089a3b146ff8ec105623d826ffd39d2186113476281031bfe051ca058ea09bff430c7fd8dff1d123adc6c48e089bff430c72d8dff0bbe0ac47ac4dff804a349479f47c58032373c6b7869305b20b5c33f90c3230a4664a3387810206113476287c51ebe37fca4b81470b3e502c6984dff8bb63aec7568e83219e37fa75dc5db056a38947ae8f1a8f8b461422687c5028e502c75d47c59d8a040c3e28ecf1d62380c6c48e848f8b040c15a87c49ebb)))) (q (q (ReplayFast.packedGroup 6 0x28529f7c6470e814d565b8865516e93aa67548f991f5a3ca49aa8e3a8c1354d430453cd8f4e46a26fdc6a71bf52e161299632829f2c645be8b85029e2e4a9e1c27b05b54e562eb90cb1b554e0ead789589c9f18047275185a30a31fc1b98be0854b0a94168537d8cf612c407f94fe9f6719544f44609a74610ac7d9860906a14dde06180c112594d5613a93410ff603049aa534380be060c40a53378d721c2a96dc67b263948be96d89da9d673acc61cc36506fa30e2154d22f06fa0aa2917ccb5199e331c4cd922f15bd4c7607f82d0a5d729fc4a68b6f16ea48bc5b552db96720da45b952c9a74608ac84b86ff06a14aee8f885d69d67284c7595261818239fe73f9225a9620a441458e8698830d9462042a9923627045218a41245e2922153c2c5244a0b6c57b82a924c20a9a509c3671425340e0568d02a5030f441dc8a2aa44b0b1496451c394260d9c52351b1809a1d1c3815159878e26f28a8c2db05c203cc16850dba46e0b7a74fce9f056e3e62753ca530caa295a73fcea71bf60a3c73f4c8ba706322a363c0ab01b51b06039823d22a116ee36385bb0d812f065e09126a09f113c2454da58bd6443a5a1c5752c5d275620a922486bb2d0c4f3835d13a92d0e1ba8b429ac70a745a74b378bf21fca1abcb3706ad33c61649428990b413c3434bc3a8f254424fcd15923350dae1b58bc313fa0d7c4fc4bc386ee0d945e14bc580ba469a1accbc5190a0d641b88a12991b32348ca8a4706e627fa653c66528e5323686d8b728c6318043184c8593b60d6c59c4c6781e644b25e2cbc513fe0d945934c4f826e0c02561c7a51a691ff69be931c8e4346541b9934285b30b647cb43eb9ac612a216ec3af07620a8465340e9a0c20c6c0c785cb05b6430c1aa80651d4248dc390839b05ba006408b87fd01d214549bc955108de4ddc83d86eb25d64af499b8c8d19e21e3c38888df27923502074c7fd05ba046c08b872107363a84830831b031e00d481690c30a8603a41aa92bb010e55c408b801905b648dc1f585cd0b962b0c3ad92eb0a9a313c877946110b61414a1b857708d641ec633934d1909313ea59949527852b0e08d8115022e006428281392abe313c56195808273164c09c84f08ffb0b7408b90c3273a430c16e8117093e153424c844f0236045400c872107363a8416d923707d6418418d818f0b9600d42a183552576021cab891c3008a407c05b9225075a1ff216ec72105c20b7494047219d42063c2e58035205a430c1aa87212362145c9c7811705b648dc28d937908de41ec8559197056e36928d8c035205a1c849c781170e423a8416d83eb031e172c01a902d21864e3c91b811b0a364de4aa88ca19d920c22561cc3115864f3430c8acda72a315c1e48ca08ffb2b0ca2787fd10b64ee410a91b115991ff6032944f29b6216c8ea92da85bb1ff474142db85ba0b6a9f0d0dd0eb94f7624f84990a6a340a9eccc7f0c3231f2929d25317394f3e654885b18f14f366188ac30c324d7a9e4c80505314ece5ac94df16f94ec63c680c488ff00c423f88f6a7431a4c836942e900f201c1e78ae8a73f1bb4526538fa71e0b8216ec01905b94e762bf849ea72b4d7c569454b8cf6152a9c8d2fb0eb936263ae8d88a71f46a416d5381884a11842eb52b384464aca9b8c75d224d19ce25595570ce634f2996c2412ccd47a61f4813723d144f62e4913c96430af499682bd16420da44e951438602501c31c5029805e450a6f1cf1720523e5443a900a826f04dc6f14ad1a9062b429b5c36518954a7624a84af25394ceeac389dc86af27541ab89d8a65b0df499d52b7a56e4cb286dcb2706ea276a59bc371166d0bf686d82fc97c736ac23542fd94020ddc5f1415d827604dc0ae82fca6cb0af49b28b270c322fca9b2c61d2a014af695e93e116fe185c5c053539b5611c29a1c35914392d0e8ca835b1685284630c8a5486d70dc41b58359142119063208645044255da99fc79b0e49436e1b8836b145d36ae3208daa8a23144486d8ddf9bbe0deca024ddfa8c62d922d0c5a11bbd4cf61ec83cf17d54cee1b389f8a6074c0cad053378b06514a73ece7d2b3e3c92998c55d15c14ade30e92b719394cb695b8b62a6573b340f38f08a64b0ddc1af8a1ea64748dc6bd5321aabe4bea980cecd1f823c247fc93011f092b3e5678be4a5734c844f292b916c54c869c7957ca62b4de49ae91c6a61355ec6505303a46e1ec2980c1e710e94bf6abb927ca5f3568424c41f78ba607da977c3bd169d314e62994aea5b74c3c51e52d38cca51d266dccdb160e187454452c79ac612ba95ecb69195a186465552bbaaa214943809376a5730dec5d04a2d945a52da95bc61b0c2e2d9295acaeb0c322bb2646ccf3191a0f4c5764cf195d633c41e98c8a98d318644d14c6798d2319c30c94c6a567086c0ff473d8f461cf20c8c31703214ac62a992bc9d8b0f2c7624875805e21d2955c55d2ce935a639c8d689a0f1e3c6834bad87d62eb2599c17d166508ce13782328c17182c02652a187fa57d294bc3672a894a361f092b482430f84090515d8f1e4572941d1952b7501c6147807097831d749bf4bb397822a4c1e48bb2a5030e6c83f8035220a484c712527fa43a487a83fc01520fd040693a81009af711d46bd46d58daa3e92401c7cf10051d1605787449d933b2424c527d8932) (ReplayFast.packedGroup 6 0x4f742c98cfd1b3138ee5c2816c9bf7034c065901c9b37057c83781c29b2f14740b64d7b826618e24a3c9471af626fa4a3c3cf1b351b2e38485dd2305152627e91b082db15240b693cd217a0b6a2a4c5490a2e05b22a4c16d2342251c2a4816d0a2a54c4365801905b617ac8168633002a180491b846f20f652646cb8dfa928f152400c80d88a9305b4834939c83b7076c2a446cba17a05b60b689470f4642c40b689470f461b2a70cc4df040d366664794df19d936167d58faf0e9a3ea26bdc3d1139d35761d393ee98ab065c6ae82b321212b4e9c582b71b092abe9bb8a81017a253a509c3d916e9251e0b687150d1e1e8c041804d14260b6c4a395f92c2213d4111821b045654fc32384b4942705b43d18807128f1ee40b6868f0e2a1cf43d180830e3240b4ab480171b31201eb1a96108df735eca4c44c3a0564d4217ad289228234e2154c0bd13762abc4df836915a505b615482f502da315446642a982da0bd4154894705aa14949d18a1309861ea41f28db51bfe3884a4344c38a4a1a3ca98959d0bd640b437d85d7002a18046b3880708e211bc261955a900f006483d880727364ba415a8e851c060a2c71d4a1382da14943d483e5128e0aa45098bbc9beb359c2174bbd9b6a1264349906d24b2006c6f74a138d1e54c4ace85eb205a1bec2eb80150c023aa24a3c16d05ea0aa4516801905aa1ea42928d35274648bc4a38eb31bea2ef41be8a1285530aa483482f502da00640418525274623343d48d35266a36d2154d06901720bd40b68019219a020c51685250f5234d49d18e1901b2006483690c705510bd678f89871e3e3a0ca74903f05b619c483385cd0b96172435e90cd02da14949d18019280e05ac19782f5263a0b44112821d045650ac9c9820285eb05ac01d80ab1b3a0ab4897858d05ea13c492090f8a07f1af40b6852509e600643d48d352a9a03640568475092a1384265903e9e3f05b429293a31e3d442e05884709e3f54c42f580192b3a175c30085250df641a4a68868f0c1e40b400a8ea91e3e365e7d282b71b2d3c7e3538c33195a28fc3e18ca89d53127c93e84cb2ab538ee03a94289c33006499a88cd0f5248bc6dad4e91b2641b46da4947928e01cc509910a928f266c4a3891a930f19fca4694d1130d36262708ecc94f32a2c1b48a789aff3864148828b1e3d346e68d8a8d078a2d526b1ca8307b22e2a22bc4571669351ea0f8b6707962cd267fcd6316312c7e54383d9173d261ea488fa31f2e3c9cad88ea29147561c99d8a0106e62952403d3ff13b915ee3c880c4898f261c1e8910c898b31ac6f488e7098a201c6a344c59d4a0adc7d442d784365152080c6930cd6126408080b51d9104062268781003245640058d7f020201120b6cb1f02da11346c48019271e0b6c3b682d705a24b24466914e85af2c7c16d82bb003205b49c7879d1d0653a46c482c705ae15ec3ae90dd0c9202dc8da81d1201a11c4a2a8579098a086ca2984c719fd15ee6bd857b2932228a2bdc57b093d228e75482b71d450b5ea74878100320b5c4518d411536508c49b48a384b6228c22642d79af6472ca4c82d69147109c211875d21ba192405b9597102a0b74aaf803f229a137c1974815902a228a16bd4d123960b5c71d9427856e39fa8e5d1cb09312c7e0b68e831b120b543d483f71a6a086410d8351284e2c7c1ae914e9dd30c3c18c8ee8963f53a41d9906d0d26068c00c914f290e0adc9128b1ea853251c4ac54278f520b542268dff0a0a439aa11c0bd1cfd44364ca83b913153d462c7875b29c64cca263c4c70a8d36260b6910d089a1ea416d876d0ed63d44466851127464b24acb835105a243740c28d891a713d4688687a905b61db400c803b1ea24b446ce88f69ea344343d482db0eda1e74a0380192846163467e8b67174a256c5cf82eb1ea1508e0b69490a83f0f5c1e88b24a80f0064a07954d01ee0b429cacd9d007623da8acc693089a002cad5510d82da1414886801910b24e3a886c01901b24cd48738fdc963f346c58f4721846e2492151c245047624320b6c443054641a431582670d1e1a4431280832ad21414a03872102da2b52884c8cd2b2e2b1a0b6d02d002a41a4348930320f6526416a816c8e43127c24c93f509be113c19784f50bae4e5423082ef0e420b54563472180321c8468d8a8d163e02f44ad4d1b87b20f1c53d47218e420df448595c516430f1463b490b87b20f1c5624721a21a1c844958a6f13ee346c52f472187b245621aec35d0e422c822e1d0d308af0f6453b42a38d22501c315902d002a55a483486250d221a3c1338083283e0b6c18294d1229e115c19784f50bae242c1518c6a88af137c2e184cf2212115aa0fc50505aa453c0b6d28f05562bdc0b651cba4b24ce268dc7911a352c7e58f8b5512b62e2c8e58b9ea80f539ca22535f8dbe4cca863c6e5218d4a069408a3d078e2882367c6cf0dc2175a992c5ab0f9a57bc91380e5162947f62c094e29c7738ec794828f1f5943168988a30959b2b341be90c486bb0d74590518580c2471a1b5d18516ae2c9c1b78b7286af0dac1ab91fc80b7016cab2530f80e6292a36ac6d51f2d431698790c5147a0eec5154acda6be2b3278ed01504fa062478e901e9d8f12047ce4dfb9d8e37ea5f2c6df23bd2b3e5f29325159d50164a680bd14fd4ffe52a93f786ce)) (q (ReplayFast.packedGroup 6 0x3f0443a8ff887cf0f9c68949a9878a25224bdc1e71c05258e0e68202886310c4278495f87aa0f5c54647ed87f20fec7d847d78fae1fb2499c72b0e5231923ebcce31826153c60b460b8fae4a2454640339a0200cc5748b050aaa2bf2303c24322fe041a141c2830c0e4304305492f9126423444b880105260b0c98749218b56225c411892f12f62484138895f0792258a490c93321524974490497b92f60f244c24933935249744c1492f9f5224cc4869605125d3aee7918e31051e3e1a157c2af248602bc75d5165933e24744d1916512fd4a362ad8561154d4a262ae8b9ea50f15e4a294425884a4b1a930c0b1258d493e226937f007149362f5807a992b3254b37419d8f160672682c28d1a0934069558d009bbf46546ef4cfd83a64932152c5a719f903de07b82a4a483070475042cf8c860b3a684c0b51a1148d62a688e49bd7092c6f54ebf84963afa0bac59b02e9107e1fd841e9ebb0de47ae508b84a2422a8eac0ad2cb9472e188964c800f179400346c98f361b228d8d4a529451bf65cb8553173919e667890f888c719ec07cc0f908c50bce17986fd06a219e4b1c40f9884e03e253cca79136d39c60f681eb1ce13b1690e820495770f5476283bf15752a6e99e8a9aa2b3073ca2a4c5987960efc1eb8c58a28305a40ac8020a26340ac9954431840607340e9843085af088c16b512da16a0b82886c0c3018224f287cc151009943c69c892da854709041514fdf9d8a3f7c5e842cf859e44b2867c5050861431e21184b09a0b1c2445b4c9d9a0a537c64e4a698a9e29a2862c6192b1d42c6072928ca0ab41547e1497d86f20d9c4be42fb826e0bea848c07323a93406a198d00a0e3425c89382d0a0df0e9c1cd4677a06a12ac33b840281fb1d749bf80fca0a3079c7674c018bbe300207cc0f9095d0f9e1f382fa88c7008407c8462a07f3be4785843d1c2105263ee81489a0333b42ab8d00a05707ac0f68e768be71bbc0bb84f90be658a27f0c76322b53ede03990509bdb25bc6f689129f573d047fe828f1cb93ea655b8941139a2c2c581807327d93dd65d28b9d0abe2a2a78fc1e719c13bb69b8844c9d83310c1cd4eb3844a0864282813897a72f4c5f083bb153929ee5b287e916b90ede1db8a7a81fb12ac25480fd292d394627d91269c77366c7768db586323e2a6cdc30d061e3c3a3dec7bd226d365e112821d03fd34b630b868726b6423a1d4c33d067e0ea4a7d80449a170f4c56e45018a4a13442148500914b19944524d0793d227842a889e299fb341c3c687951a1503e607c965699eb0edc55e4ce79ffa3f1c21e8e5c989b2a146264c918cca198c58a41f9ac36179491a41f383f207cc0224c8f8d324a1a1d4c0450752313a1a9d01f06a5320e41d960e977b50549de4b85a49e2e8a592cb9f25de2d824c6c6190d0d261e30c90788fdb304c60e454583a61512361c7350d8509e609e827889ef0f8c3f6415d82ba0bfa21dd237202a4b6a1d3c383070203a2185c15f21e10a06641898d145e323c119c0732761087e1bc89cc834f44c4648837d218905ee14182330e6a09bc6b68283050237c4119801b003a339a0bcc3c507b2318a0b6cb2314ee0eec592415b9ca23f847db843b1fa9054632383a7061618f2080c017003e023e9a48268807300e428f816c807305b401c815f02da00e412494fd02f20404047816d0072087c0a890f1086a08b40bd87a91b6904060b6803902a2092410f81a7227213dc08090dd094e560483893d1087a056a080c03902da0544124821f020113de01c816d04922e140bc8cfd29fa30a20d3c03902da054412490f102f6087c01d9409015a040611684350202364a0bcc98702a300e40b6815f02da00e40a890fc82b70ad47e2415182f238ec0b6803904920b6c041815129fa33d20a8c15102b607cc2e781a682f313dc0bc8e3b0a9a087c0b68019271e53443d3851d279d13de0b68cfd007105e671d84f702da00e40fe90f102f2087c00c938f05b61db49ca44f7807205b427b90cc807338ec01c4987843e52323d8cf75290a2b2a0eed3110f62054e0ee8ec08073054c01c493794fa02fc4a5415385b61e7410f91a88203441c5fd95591a5900e671d810102a600e410f816d0032261c6a09261126d261e8678c288f8b267c05e8ae8820300e49ce8bbd02a600e410f816d1d0646bc08089870f8a0f6486849878f02261a080c16d043e3a0c8d78039177a054c0808d972971040600c82530f520b548368101280a4baa5dec1530072087ca138e1e930f10d43d48bbc82a700e410f8986807305b40a9821f0f0200e400c8d731836029c0d341539b3605b410f8e83235e2e1400c938f011e0b6c3b6940f02a5366e10f816d170a441c00c948d29d21474a1e940f07653446397875499fb09246cd44f79bf6516210fc16d0a32087a262d01d21e1087e347816d1c76365c10f8cfd20d217ac81687b9091e005416d95310c6634440a985ff0c020ab427b9303264644e461484c49b33057cb2d47bf815e1efa67ec16d0d1e365c83485eb205a123c31980152a622fec30084af24f9054e0a982d08e7f128495d421f8d1e38ec0b68d970d22087416d82d1043e41a439f85eb205a344431980150c021654257932327ba30a239fc21f2a62087416d82d120d20924a6885eb205a18cc00a86010b2a0ab425787350e7e) (q (ReplayFast.packedGroup 6 0x52a40458085202214fc0db80831a4606540c7832f0b9a3c6a490d4a901160992485c17915c20f1c55e48e58106348a294cb6f0a52331a41dc53f1d1920967b282b31ff514fe0e0853e9007257c22b47c58a6e48c23c0c0190c691cee8ce82d125b650ea29fc73b071a14fa3bfc5e526891dc63b88eb51db2120c76a47718ee23f4c24290048ee312242438fcc8e7714fc1698721a3562b5229ec13d0a79156655d8fde8a7b02d429e85588387057c0e184dd1c791ade178908a838713940e1467381060112336caad0aba307229cc0832045132693690dd055a1cec26443438686537c29c45f58c2e20ea29fc25109ef13dc08e4539a56e4f621a1c52906863272294c61d0c32331227bc0f305b513c6a6f9252898f03d433943af975a0b6a1a1c61b198d0bde3f0887d23464d849de42afaad6304a0a7d56b029e08f44c742798dde260207bc2350e41028e07b87b901ee146c28e839d0f52141483086930cda41b422680a30865072682e833f2abd05064858b21161503de07b90690281053eab58c13146d05060a782db0ce203dc0a081c90b1a3a0ca74849515724fe486e851d01d2145428d85051fba032c20b921302d613c4259875b017207841828355086a0c6c712826f224e2d0c231811f15fa09e41578d0685bb0ee41e88b54855f2c94a6f8a7a84f3398426380730216200c14941c981ee41a40e4421787a22d820e4c50501ee14740a7851b20de1134741814103922ae40b595d70076389406b80ad1781072607b9069028203dc0a787810a3a146c837844d0af2141455c82db039203fc87883411a910726b3784330b92419a0a7c0f7028205ac3d4824d029e16340658203092a41a40e98cbc829f0f9407b851d0a0a00ec0e440f78282145428d851d06aa46d40a7827908862ae4348868f05b61f2407b875b11d6085a07bc3550b1e15e407b907b042d03de1f48be308da11ac1a180f684f3053ca748141236a2ae416d93f923521e74a29857903b64bec56a41dba0f631aa0a7c14102d61df41f282d5049a4acc3448ad48283053c3488505029e1db43d4851d0a3641bc226814120ce5534a0782db0b92553c8384141864e050424f84cb2366496428e814f0f52146c837844d0ed21dac282831b0d6e0b6c0ed826304f20ebc16e8c09267109e686e8ad483b709a49c08013002a56da0a0c51d029e1ea428d906f089a145412d879d0ee21db43b4850504f217242e585cd04c60c6c16d81410272557c15790dd03b60ab2157d07105a230240eb8dd084f314740a787a90a3641bc226879d0ee21db43b4827883bb077409c42798a2a146c28e8505063609a455c82db0026005400b82792abe0ebc1d88eb3054e088cac9427982f610cc84b875d21ba4b6c6e8827903be14dc278417b8ba209f493282ad2c71053e193814f20d205ea141c2ef158d05ee0bd814f088649648d9828305b61f2499c8ad4850705ec16a91b30503568456a417b829e141428e851b0a2a1894315828108860d54688817b05b61f2410b417b829e18ac3128d110a0a147428d851505022ae41f480d9088623ac83d8593260614ec16d85290f920cfc0bd428181b20f9416a83810d1e0fc468882810e6e14a486585d522ae0abc56a42818b2613c42fa877e829f46a40a782db0d2619ac83687810a3a14141c083f10502420c99a90e708990a0628e850524fa46cc93a8da31a2d053e8d482db0d2619ac8d4906d0f0253a428a850507e2068c0a781dd2802483c17b8138829f1a4c0d183f10702036421a850520da32c433591a90f02145428d851d055e053c032907f274241ec01a82830eae30f40e282808507295c5258a5127622472140d487169624845d982b7047a13da0a7d1a9070214741f887810a0a1a4c33582af01b241b422695ab00364e8428a851d029d085e9d98281133e33ac6448a5119aa01cc412963c839359bc968838107e236b20bdc7c5158d053e1c081c929c64bcc2c78eaf02f615344728aaf029e14fc4d4892c83930e0418d8327086a1414658851b060a14e40f0877d28a64a1c91f854d09960a0c0e281c911ca2cec4ee8b7717062c4c5c0894f16fa0f840b886ef27ae039c334878d1266085a472ce7b11ca0ac487948e59ede3c841478e2e8393344c0a788e51292254c4a881c912b52396060853e829f33fc0a7453f848a4c9229cc31b064e146c28283550f8a14e429f47c583ba0eb46b48eb28a7f2d2c49087c511ca13c449780330a7e39ec879453fa14614fc6f8492f9d1e0acc76b48e59696153447247c5817a3ea44e18ab327b61f12490d16512fe09c44b048e591ca2ba41ec8cec91cb2ecc15185ab124224bc1388c248a73239491a8de90a72346c73d8e7d221a43ca73ec2a30b56248444c80c1030e3a24085828f1db114e685185391be1398684f8e611cfa339481d4e7d85663b9a730cfc51cc23c32719cf59013e3ada140d4df0501344e7198d131e060a3c78c82b31e6538ceabf8e331e1240a473e8ee49e133c5c2438e789cfb40a443a81271f1938ce73e90291c663b9609381251f2139f673e828f1c2e121c6f94e7d9dca121c7364e3390ea40a473e8127051e38ca781ce491b8f0acc7114d219cd6120c7324d139eae0acc7e94d01890611e47814ce39c9238fc2408dfc98cb03640fd8d20982709146e34a9ba15a2a6a57ecf091f0a) (ReplayFast.packedGroup 6 0x195433283df156e3b1485e854d0df61caa1efc0b705a6050408b835508d2465457b83df158928865da8af7176127be63b8af718951cae6238af718dd1bee120915a88d300645d08b53163a2a2c33295e723ea42f45d28b9d0482534c2c68b80828302dc1aa81411516579c1e38ba4828302dc043808d06aa4654a4e811702363ab41cf814087bf0234043811702363ab205bc0b70032525408b8ad4834f111425740b7810a146c28888cd06aa021c04695730042344c37d80b7034e0ddc1be8c56834f28a41bc8a20816f1bec0468355010a146c46685112ae6021c01080b72746006495c911b07be36043c7861906fa0de4ae38ddd14661cac37681a7114222e432a8684834f0de41be865d0cc619940d389ef0eba03e423490f09b031bec05b851b010a0f1c98446fb810a146c4668511011a0d54ab980870042344c05b86fb174a36045a94d139a260b6a6c0c3bd16c91bee0468355010a146c46685112ae6021c01080b70df62d9c04288cd0a220b6c9898d139a260a84177877b0eea4fea37dc0851eba02de042851b0a22502c00c9151010a146c288940b011a0d544669573010e008405b9647022e430c37d4d698482578237dc4990df5357e28f82bc87cf368c3df433f8ed60cfc1f34d5d88a245dc843915c9a571e4c1bc924a97671b645d98d769a471b6470043ef80f208fc3cb861b29920fba68dc0e51a2f1e4403b91689a27007c00a82a111ed3446861803886770c6c19d8d5e9a0f10d41054d0183fa499a67fc04b08724e5a0dac055008d025e0da91bc812b025404280968c6317ac3184cf58bd61804221927899e75734ae980e899df34ac83f4ced9dd23ddc77a4ce384960234043957099831dacaf94cb1873a4f141cd4c9f80324454641c09900711d4e03a894e8d6313f482f46ad8d62340477d847d1ded073e10281cf22810ea66a68752846f08dc05f921482bb0ea40ae44bf806a53d2051c01901450566111824d07ca05640ff81170db90566029822b044609341f286ad02b212fa61ec08505c117d62fa947c91671e34641944880db05cc64e878d048216c444b887d277a235c3f087e90dda30f4986934d22923434734806d0bba4b0c09388b2993b01cc1be93ea99171a6c0928d8e991348f4641c21524590fbe1bb83ee987b05cc3164c25847e1bb41bd92de98270dec6414c09847a01d43c9837b2a46545a446c61b00f23962280c79522ce4572175c2eb111905660b58c09022e00fc0ac921d2c3105660ac8c0907e60b4c12a83e50612014c0e885070a01302601f815904aa30240638c86981300fc0ac926b04aa0f940c191b70089140604280190732140c38084d10a0a14048a1906297fb2ff43ca93d497fb2e6c3c78b9c97f709546434be18c8e01325e9c25509fa379a5acc66520f203b490842fd85fa2d644ee836d16512ece3138d54975b09040cd87e1112e16b48f1879517450dc61b8924896f31b947574b619f8a3ee423e8fc09033120c7f1465b8bc2206440d8817116a171c464865b0d7f184435f47cd8f9a042a5a5d01d055a0aac2e786ae96870c4497a4b3b858a0a9c8d54b2589fe25fa590c591040d2c4e0e080e895fb005c00e8094958f0e3404c4abda3a647bc9e04961991619644b04abb9bfe37d255cd0dd093918fe27f852487570eac7eb8fbd1dfe3df47ac83fd0c7e0e848e546478c8e0aaa0f9c24b040a055c0b381f28b2743b4aaf859294f71d949c246c38f364fc43618d549353005c8dd499f8156282a4c0c0d10c0b092c8cc81fe81bb181406e497f80be062a4b0c657193d254619e895092bf4f7c0c48951811601124a4d57919e619546774933810a00646dc808500323a9a497c4f51aba0132278c1e71d6d09de2fc827683e749ac0f94343868613c489149218e8e100a1c8cbd307220f3467a447b88f6338a37ec6fd151523a6888908e8f5b1eb45b4483b9982186465f4139816a04e4a7d47ad97022dfc5bc88bd16ed1cee39a8d5489e34adc1a184f08e27336c53f8adf0c322b722f9d3e1087516e630c85f28a83018401044319f4a0ebe72d82911ff50e9615b8e1e86ff02d423742518e3218d209cc54108e102ce0598137074a36ba067d2f31ca9022e05983a5260a313a042c13901160214067815f04a2045cab84139819e04e406380cd04a2057c28490c32ca6526c13485b9219a17341c6843103ea0eba09cc0cf02be20ea067c139022e033a0b2c76b0ee6374c90040cf819e04e40b290cc819f04e4067825106fe4332067c139022e033a336d57f07570eac7ea85e11fa50eae2ed85dd1fad07760ee8efe87235144564422d88723c020eec3191fad06b636b9654819f04e486182510a12147428c866d02ca06b40678bfb045a441c966942100761af41349409065e17242e680ab1b020c0c87081dc835b19b428f85190a3a142409c8019035a0e441c6803b065209a42e485cd0e0604e401d82512186006408980831a3a14e4b2a87ad0756364c69843ab85b600ec13485cb085a1cec7a183ab1a711ade5f083cf153919b686681388a7f0f2c1ea8ac887d30fa4946866c87d3300c6e68bfc82ab00a496041398a7e04e411580ef01e2055408a9118827352a40d5892f07d223a449087130a3a14fc284808b010a40440db8519218609440ca832f0d6e126483d81392c821ec2497c9210a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40b41348bfb23920c6c2e480a9006e58946c982f794fe0f145a4400ba186095404283e5010e2c54866906907021134005801f13e9002e58a803b0be2002c3ad94eb2bf9002e58a8135086a17c486185430032002c0f080d10ffa08367868f891f8a21d47ff400b8a2a09541698087117a20a41f283f32186006458a90670cfa43341c785cd20d20e0401d80db0a92113420d85c906aa021428284330016342424a854d10d6129410680ed163a274458b82f7101d21ae042801913ca2c6c5d0886b1719129664884a510ce224c45c93b91a8a2e7a58ac255010e0b4c509cad5117b35d48d5811d23320c6c07795b890530b4c58a88bd10522e2c5099209169a0a747b34829917a0b4c58a83e300322e1c648808513be0d5432a878b1bc20f5c1e38b2b169a0e3c1c092192bee2e2459e872705c620a245eca83117a358a509c019170e195c32a8b771716162c5d848bd878a0f545a68b2b25e60c7c88b480f901e05cc2ce82d3003222f458d8a8907c603b48fc82350fa60a740e38c46917b225c0b988bd26ea284c543851514fd284e1698235078a312c9888b19241614545094b198b3a2e4c58c81c707c64ff2625cb4f0a2a2d22435d1c510d64ef2232c465121515260268549089931269db880e988f2e549888b50987f0df492a4c1ba9ca2e925f5d08d104223c25dcca4907b22702408c2410caa578229dc5750a7612723e0ccab19462ee461987c1194a03b483b881124b92f462a1961497932dac4ed8d6916dd2efe0e290e0976b26344778b1097631e84b0a8bad8be21d6a3acc72f0eb12cfe7f2847d167e3fd25aac1250d364c9a59fcfe508f213747e1476f810a1dba592d56d1b3d05463b48150867f17bc92642af8ef60cfa02cc0592b3107560ea9250829f053c2d382ae81ef08ec07b47ed87fa1fb2591c22525392c3e125902480b7180402d41518eea0542586c7350b1e2222562c47124c211aa55bc78f0f16333a538c08507290d0e1a18fa294d339c475281e71de50e16a4e82da85fb0bf4a4c838518a528ce12a83e5010e02140c7955126f2430c2e58ca09457043c84c9662944328843c8879318f52886663879918fd287e93b95ee943b16346a74a17857a0d9c5e441c38492070a340c0490052178c6a5843d051e17e442192f126c6426c63690270d0208f49f291368a5717ac2954a0f80321d1415582ad05aa03a404481bb035233722b0ca0f0ac2156c56d4a0fa66233224fdc56d0a4927de2bf8524869b41148ce834c93eb2c9431049ed93da306c27084e5015a125406c49ef831e00e24f6c16b2199275e0c2834a902b172414246e98dd2156c534472ba4d22a2a37dc6fb13d22d141b48ba48df71bec9b58a748df70df41b38a1e8d0b170c69a88590eda191e47b82de8b870b8416d867105a1164e0f584f5805e0534864904a89e334e484981fe895731642558beb07722f7a255c3c707a22f42254c4a9173e15545be44a98a9e4ca2057c0af059e191c11043e789520b3c25542818d32107a05bc5e50d8902362788efe810f021408b80b701d20b4c1408085016e03a408b9061071e0e9c2a18ce30636112416983e502360454043808d0032126483d846915aa44c494783e703b2142c2c94293977e335c61f8271052644ac161446995d62a0457692b515262acc3c7929682bb13d40ae43e7a2020f9c0ec88152b7102de05b81171d460f7e15b8fa4857f3e947518fa71de248847cf41a79f4a3b1c7514141aa3e2cc205bc51b016e0d5408d90eb0282021405b82d306aa046c043808d00320f7c0d38a7113ea29d433283c7145207642348a1d04e20fdc3b483b305360afc84688b911dd11a60428a75078e28a457b83d70579069e04283df028202dc16983550236045400c837306ce11a45398a1f141a2bdc4fb8a2b053a0fdc3b681a714be47e484688b922b911a605b808502360d541fb876d0ed21e241ef836702820b4c043808d003211a44f68a1b0cca195430c83c70d0a283c45c81d90766423414d95a123f2591c50b446987be0f641e380b7010a046c1b98141022e0f9408a8087011a11a40ec8af7008a26e48ac901e88d302140a081170236021c04684691d5a26f2234c373010a0f1c4fd43df8282021405b82d30236021c04689e9010a00644f289d10cca0d541fb87690eda0f1c4eb81d907660a6cad0964713be47e484688b91a89050605b8355023605041be836907be43ac23482d306aa006485e86fb16a22c3c5aa85c3169d1bee1aa90bd00322bdc5a28b0d16822cfc2e1c65525a511a6042811b016e05041be837507be045c1f28115010e02341ae8b2303b2011480f915902820df4042811b06aa02dc1ba90eb0b850f7e05b8355293a0f140a0837d022e02dc08d8115010e023403283c707ca0d5400c8a8d243a011485e8ec52ae205bc5cf854d02862eb20a0c141078a02dc00c83df25062e841b286fa87bf050404280b707ca0d5408d8115010e02341ef82bd232a2d4c0ec804502de11a487590d288d3051411a806503361f8444b905b0a2a2e721efc141046a078405b82d306aa52741ef8365163a2e9432a8665217a2e747ba915a87bf0d5405b949d02820f644f74141822e02dc169835500320504234919506ca0f7c37dcc7315ee31221efc0b705a6050408d811706aa11a48ca8365144252744f78087011a) (ReplayFast.packedGroup 6 0x2ac412186ef1a550d06194831b0bd606ec39180190146183c292911527ea4f7c5588adf13822b6c23c87c2844f1d0416a8d67075906ee39181bb071a30f20ffc24d03fd06ee31a8499093e089c1f281bb0bd618bc1f985950a6a275486042278c6a17ac887862f03ee55dc18d839b188608ac21295a524f906ee0ac831b037507ee6fc82b71c6906ee1d68341093106a61a083ac82b3569411285eb02b2174c2ea8ec9095e19bcb1b41598bd6089c24f84990a6e08949638def27ba088476485d10c66190419480a2826b079c758408984724b72022c5e5024a1a6c9724033806a0ca419390c304d2172c0229241162607041f2838f07e200cc043801f06124de45f384c708e2499c9224033808a0704920803504d2172c861831b06520c9c04c81c116260fc41f2875720fe04d4019808915a900ce16f923708de2b5415681d125e610d428a955f1bd200cc9804135a09a045c6774091934231a44a74089810644bc5074051810e0242022c03504d2172c1d3911f064e04d408b8159071a01440dd81a9022e02240224159826a045c0ac809880a3025482b8afd00a24cd45a585c2808b020c6778045143a487a022ccef24fe01120acc135074e00d484180e9012205641f2805103f63524a0645f3886a469209ac3290636430c09a8019006a17cc05194f48be712641a08ad4826b04d4043803504d2172c86180830a920e341f8907f21f61d5c56a8cf101f23b222cec125205104d68618549158e0b4c09a454985c2021407444a58efe586a23ccf07127111462ee845088e7356c68e8c6488cb0fc4850801e88a31d34228442d9b4e419a20cc5eb0082111c20c422d845a3842002c327000a3c321a0d0dd2b42557c6db42f7a5f6557c86e42298c924c8469c41fb99de00ec19380e9220a02441f8906920ce014c02880452a9a172c0e884f1068107661fd8228800b0bdc19483271e1e178418d8305056e1d2c8618083167600147708e731dd635d483490670d360aec77e85cb1a7207ec70782750f6e1fe2002c2f71676020c15b8329064e3c3c2f0831b000a1a6c7378edf1aea41a483382bb1dde172c69c81fb1c1a09d421e87fb00e2212c32b8d4a800b0bdc59d808306520c9c787874b056e178418d8305000a39bc76f8d7520d2419c12e82bb1dde172c69c81fb1c1a10f40ec8070800b0ca41938f0f0e961784182842d000a1146362913311b1001619483271e1e0c142168029282e0bdc3a585e1000a41a48338f130b9634e41cf86c51192233c40b884b1b7a4eac788881f1e09001619382b71cf240b400a8327056e0bdc59d8e6d06523c3c3a58305000a17ec67a8e74885b0adc17b8327085a114488d90691be5114604183271c2a39e408b8cef20ce07ec9a4442d85ee2cec0418329064e3c3c3a582b7060a10b46f98e6d006a17e4002801b0e8a104e0438094800b09841fc85e10d8a232446787f301d6212c3278005082510b617b8083064e419c05585cb055a38440fdcd75058e0c9c08b940f03a233cc69481fb0db90bde15982f686830e9c82681170926353c67985c303a60fcc2398cbd0be60b7a17bc3271dcd07661fc85e10cae19346a5884310921fcc45386be83ab01241478029087a349432b9362819f385c71a8e6b10ea3922064d5b305da1a84800401f85a6021400f811705ed007e00c80cf003e0b4c12a88bd0191033e31a838f0f7103268618e2115aa1674833401f85a6033c1c782d3003e430c09a90670b96034406485f103b212542c590c3003e0b4c2f881350192034483385cb0016033c1c090e3003218d408b8fab06363aec01d8d7502260c141f9890b073e4c44a0081d52c4a1c9c010822300c610b4279918d0c6a209482c883b0e2614a41ec88871999076624984730eb6119209ad2f915a9033e8668720803f006400f877707e60b4c2f8875525e6455456a8019003e1ddc2f8875b07e61d54a7982d325e6455486190cd20d20e3c1598f631eca3d5423c92bc803f0fcc16980850032033c00a801b003e4de45fd91c9015202b42f88265205a04d41c7962512163abc0ec83c51fce317462f845118b507663898ffa819f002c1aa82d304aa021400c83e5019e430c2f8854306120d0409a90cd20d2419c01d8d1d0702172c0c180db03b211bc3e081e11e7e394c1478de28683095416980cf07ca02145098309861255420ecc3411be1033e16980cf03b2083601d80da83b3021417b9198819f089411182d304aa0f9426a81cd0d12033c56a82d3022e43348e4838121c65102067c1e1010a430c2f885432aaa181409a820c8017095400c83e5001612940ec854920ce00ec2e485cb006e19f45b58b71019e036c4718b6903a6195ca098b6c819f0064005867d16e207642a490670b9210bc00e825507ca00dc08980852aaa10b425285f107e643fc06793550a062f2233ec1d90016152416980852aaa2aec861906920ce38842cec33f1cb5152600581d905a62aec56a41d980160b4c12a808503b2284c17bd5511bfe2b520ecc4a50016430c1f982d304aa00641f28113022e04d4866906920ce00ec6c9838f070217242e6867d16d62dc45b990e30f1e15240318045243a076417b454996e62ce4377859d162219a41f18223030658943818b49009a0a74393876723f1129600590c305a6095404283e5002a006c00f937904ca)) (q (ReplayFast.packedGroup 6 0x132c7c9413d886a338408f874d08a215a434a8527219d03ae05281590066001418d8329060a03ac09e85c10cda39247be874d03d616f209ec383082a029407587490bc20014019830503d604d464580271c8104d618d8f788257135427840eb82564b147e080a5026a177409580b907060564019800506360ca419383050926113409e8fbd1c923df41fe8027024a1a6c2658fc903763ccc2c285f9029a0eac07587d483772f0480a84f3066254b209ec0a50e9604ac249813508ea001418d83052076419c2e58d39073e3de47dc863b07fa098434d865b168504d609580b9014a0564019800506360ca418292c50cda3f347e98f7b09261d2c1598f5716763cc42c28008825704ac8618135000904ae1c18415000a00cc0dd832902b219b4052831b060a03f474a85bb1d6d03f615b8fc48193205c5a140a5865217047e383050652001418d8f8b024a029423a8383086a3c7c76940a5814a0ca40ac85c10cda001418d8f8b024a11d418285931f8d029619481590b8219b42b78383086a11d40528843117e3f1a052c0a5070605642e08033089a0ca4336856f204e03247ea8fd109263efc1fe863b05663d6c07e8fcb09f62f041d640fd902e0c6c1948f8b04c20c14350812b0fe60cc42fc90151e69032640b838302b21704019844d007600142b7802706360ca47c5812504c20c141fc813d0f5e027406485c5202a1504198838105d204ac1cf810101fa0e847b540fd8c1a479c14480fc8193205c0ac83830b820ca4336800506363e2c21a8305200e132c09280c9078a40a22e2c3f9014a05642e083290cda0c6c7c582611ff2124c2658fe91e82588c31d8b36827b205c194856f00923d041c181590b8200cc226831b06523e2c1829015066204ac1c181590b8200cc2269015070218348f3937f0ade01246b68043065200ec7f984fb1ca2152c07c80fd827a028c68e82e0814b0e0c0ac85c100661134194866d0ade001418d8f8b024a10d423a830520163f5cada8593108640244378493014a01247a280fd1ca2449c80184f30d424ea2052c475024a164c80484931fda56d442183f9004e09843d780a51ee617140f0940f02064d8c1478b3b1e891716092847519c1170620a83828adf0ca40198e5c87070ca41c1856f1f8e3ffc962859d856e3b4a1c1d0c3000a171401385c10b3a17742b7838306360c143a58c8b1ef117162b7803321863902075c0ab01d51706861856f1f8916f60138c8a8b3b15bc0ac859d21863f4a2cec56f02b200cc2ce90c31c8d167600280270bc215bc1c1815906360c142ce85bb8e96322a2cec0270bc23dec3a5934f099a3e322b7c38302b211d4002831b0ade40bc42687dd11223e1c18d80050ade0e0c23a902f109a1f744488f89000a15bc1c18475205e21343ee8891108e22d442488a702b20ca4abf803306360c143a586c50b760adc2e296490cfe186430b8e991c6216f4ac693548adf0564194957f000a10241c1803306360c147c58ce70b390e0e0ac8033000a0c6c194830503c2430c1c1856f0b8217dc673900b05663dc4a078d7505a6595469845f78b820c1418d800502b2430c1c184751f0e40bc2eac849114e21343ee8843102e01122e0c30506520c6c002803321860e0c23a85c11cba38c472d874b205e1a6c3bf45c1860a0ca418d80050066056486183830ade11d42ea85c080fb352c42687c71086409c21e85f9051e012413a9137180249c4858807c8bab07842dec0051a962124453884d0fba210c40b831b060a01147c482b31e8e503c59d8d75020616f479145c1a1860e0c18283290636001401981590ade07847ff82b31ed2503c59d8d7502063d042dec2bb268115be23a905112f6352c42488a7109a1f74421881703ce3b4c0228e988a771d2c34d83418d8a0d04464438386523f1c18d8f79000a14ec0f5832902b20c6c193858507063f3c7e9808d1e66124ca818fb50bee2cec1d543838a7616140ac83831e620acc59d8f5687071d2c00282610d3611d4182856f0b7a17041c1456f8a76001434d8585026a00140f5832902b219b42b784931f8115be0028125060a17542b783fd0fda540c79545d58c763d4c59d8f2a8b0b3f14002832902b219b4182874b0b0a3ad41598f570156419c2e582ad073e384a2c2c69b024a07ac2fc81351f82124c7dc83fd0c7615be1e287f08683205c1a0453b83ce001229ac43d205111c630c8b74884b079c74e43e583760c143a48c8b056e3a521d6cf35261635d2004c2610e36322c34d8009004e1b147248e3f1c8e229c159863b1c46171c2fc8b3b1c350e0e32d8341878a2d0a113cb8516e906ee015838282b333d42f5906702b1028e20a80a283530214a338ec082b3430c2f5831b02b206ec3918341086a54c4ace8633044e16143d3849f0932020c2b7859503521d02113c5eb064e0ca418d815903761c8c1a084350c664454ace95312caa0eb429293df0736334c29d8226875b0e340ac8723068210d4a9880830d4a49d493e923705b50e0e013802f1bf90d060dd939d0bd60ca439180a30c6617fcace91132a6259541a08019093e15341c185252b4a3aa21c1c1e10c1e0d541c6838314425884a6c85ad112e235c51083ad10b64d9c63f43ad986a216c6134341a73a0c9c194815903761c8c00c860f06820e341c18d9101462b2449c8adf14fe) (q (ReplayFast.packedGroup 6 0x4b5a0a5c0c9014a007c34d8009000a0c141cf83a1085a3dbc21e8123079221d209ec01f000a002401380a5024a0984182813d008a01240a5881710fe2d0c19883a102b20e7c21641599ec24054790414b804e1f54421814b00d6220a022c3f9024a09843d787b50faa232440d8044827b0fe4025843924dd03ae002801f014a032409e8b43102e0ca43368009060a03aa09ec0a5073e0e842168f5881d71a6c01381250faa23240a683d90d8903260758305000a0294004801f21860ca43368fc50192079c092902909ea10f4ac040c98d36009c0928ed91d6e10f481484110246210c1e480c8824710f40fd40eb803e0ca4861866d014a001400483050e961a6c01383411915007e194801f1ffd02de15982b71d25007e194859d2186007c00280a5024a01f40198329060a41a46ce866d19ce03640f082b320523d6a00fd0c306523f1c19480eb0cda0014052812500660c1400f81e119ce40a200fc305000a0294092832901d619b405b812300fa04d400f82b31ed9007e091801f0076021403e90670232172404192cd2842408c8b984ff12fe10cc1c08f432c8d048e19480050246079c769412386520014052800901d6049409183050cda0adc29a8eda82470adc75c401f864e0ca4019807d01d6048c09e82630b920ca4075803302b6006403e831b010611343bb93f10eb6555c2398d5b003e479c876842d22a104f619480eb006601f419390670247048c1c7815b089a560c3028f5f0e761ec2091c15b010a006422695830c0a32b45b48cab0246119463c4123a8fe1b42075c01900fa00cc002831b06520c9c2f587230c5e55dc887906928ce560c0d4860524ca0fc41698469117a079c1598e92816f120c2c9402b851e22da004c13d00fa03ac00280a500660ca40048e5d2ade0c1434d85e10e96371c01794170e360acc01580b703c238ac6fb88cf0076212c9d591731c4d002609e807d01d655bc00280a5024a00cc18d8329064e0c1409181590bc21d2c114871b00120f94722422983c204d470241599c96399469085e30b25048e09e807d01d655bc00280a5024a00cc194830502b2392c2f182291c16079c091422980660ca4697813d00fa03acab7831b085a419c6ce813520d217242e580192372319c3bb8d4926f6056a0acc13d014a0c1434d85e10e9605640ddc8c90d89056609e807d01d655bc0528033000a205c5a1839f085a056415b8dfc82b31d2c1e2871a827b01f4075956f014a00cc00283291cd639240ac8e2f04521c6c448874d0faa1f64731881710de21245a1902f073e10b423d92fb027a149c7a58e5e82b30ca40198e6b000a01f4075956f1c92029434d830507422d0c40e88170fb6232444883d9016d03ae0528033000a0ca421a80eb1cd605640dd8e2f07422d0c40e884b1106137472441bb806603ac21a807d000a0c6c1948327045206ec067422983c2079c09a8e08837713740acc03301d60ca421a800506360c9c73181eb2186033a075c0a500660014182856f01d61d2c2f0802b1c0503ae1828005086a15bc052869b0e9607ec075807d006605640f081eb026a06ec26982b31c5507ee01784a4837704d46e341598ade10d4052800510ea4b14004c74b0bc2029403e8033000a0c6c18282b31c4641a41148008826b00ec3634123890e13d2015c02b03ce322a075c43501d6430c1948033063638dc00280a5024a0c1433681230e96392c01784112052210c1e4930682470ca4019831b1c6e00140528125060a048c725802f082240a44218817078a0bb2091c32900660c6c71b80a5000a0c1415986c51c26233c1cf884b1106390c7119221085a37f2075c32900660c6c71b8435000a0c1486181230e9603aa091c005014a04940198329060a392c2f1902903ce41a470540eb8bc21b14467884b1106390c91090691bf90296019831b014a03ac83481fa81d70c6c07580a500fa10d4ab78f79087233d47bf40eba18604d4002831b06523e2c01380eb0bc210444218123109e0294182874b094a16fc0ac9285056e41a474b415999ea0292091c31b06523e2c002802701d617842088849114e048c91981eb06360ba209ec53325f5048e002802701d60294307831b06523e2c18283550bc240a40918ce5082221343ee903310661d2c89a84a50dda496c34b887b10f220bc46a87110f260acc1d183da81d7029418d83291f1601f40198005064e38d4013841919ea3df47c085e5082221343ee80eb00763a74212914b1f1e132c3ad8f93040e1d342428aee81d740b4052c3290636001401980a5060a3e2c7c480eb21863de2075c0eb0bc23e1424181ba814b0c6c05284dd1ef10296002831b065200cc0758305014a04f47c440eb81d63e1a09ecf8b0d3200bc3a584a481d710f471840a586360a2203ec00506360ca4182847502b20e0c21a80a501d655fcada8849114e01f409e923303760ba67c2828989963e0a0ddc74b226a00bcada8849114e02dc34b82b3109a1f74ad6888f106607ac672856b001e4dd441883da827b11d42ea95b480fb11d41c1843502b20ca4075957f000a56d442488a7109a1f74421886f102e0294017840900660c6c18280452b5a3e5471a8d95027a07ac0f284251f2601f42498f25089a2f0427984fb25523e3a09ec475086a56d442488a7109a1f744218817008a00bc8198f8f027a) (ReplayFast.packedGroup 6 0x21c1aa86f9023b105c98a40ef80c6164c042808721d2186c88d811700fb3b3c15b8ffa80c7018c077807d01e30e94912407d80fa018c12584f705a646641e440ef80c6092c27b806328ce46643dc81f303fd01f6031824b010a00641aa813705a604748509467233203bc078807d2c220d4494c95770ed657ecb16846f20f6228a078c063026e0b4c125811d01e2519c1aa8085218606049d1961106a21dac37f8bd32c5a078c2268c8c83034664125923f028d04de031824b09ed018e125808500320d5408980d1019a031c09b8181203e4e8c8e391e908a258443b580210b6e34d403185252572526422186571c3d060609b80d120d2387c0c082d31aea0acc6bf4181810a164c32b8c52826f033481692c501a2092c2ca86bd026e018400c8d9307ca1ddc1d74137818e03340688113010a0f6c90e91c90b9218341d18137007a364c0c083588b2b044c2ca80c7019a092c1ed921d23921834097844d09ba54322cac061258a11322c9c085003230b4042801906ee0d7c50d4585967e3fea2bdc7752b4640d22b7c03103ea168a0d0c075047a225c44c87e1030e068410a8260826b090c09a4137849644a499781bb026e00822b5c65522b50aa615492a48ad32d94a6f8b9c8a7f1dac27e876e846311d4022839f0462534423a8231073e14fcac0828d0a833a142438f3e8a7f11d4118839f0a7d08c601a8449046114fe796828d2b010e7e08b904d014e02a4472907e8357088c0d5839e861337bc168408381060c22049c083012514ee0418d3a8a6b020c3df453381061ac20f9c08303e5149e04186c289eb020c49044a5810625420aec08302b91286041895e8167020c059408b8106022a23dc083125d11ce0418c6488d3020c33c4459810643e2228c0831a91054604181508867020c627442d8106393a212c08326a504de04181368833020c58743ff810636aa1fdc08317c50f9e04185a087cb020c90d43db810637aa1e4c0831be10176041805c875b020c64a43ab8106354a1d1c0831a3900de0418036873f020c3ab439781061d1a1c2c0830de10e0e04186a48683020c344433d810618f2194c0830c710c9e0418620863b020c2d2431b8106116217dc0830b29083e041820e825f020c097404d8106013217bc2cd297d0bb649d8aed15c615ec574405781061e743998594808f015c02342e98a520a945ba8b7116e646b4176894d048a0bdc12682e916920bec2d788971132208c45493551a8a0f5ca8e8bb50eca1d8c5938b6b0d1a2bdc07f86b90e122ce426a816f02d60cdc17181ba85f70744126854d0aa2080c5b684d124d90bde5ba83d90e250bb6294808513b609048d68b7316e22dd415293550b62226445482d317690ba61e38b74859f4d6400283f6851334e455c4261847a4762110c27d05b5072604186a8815f19c4250862b0c4a36a439f40a18142072405082c9015d0726041871f063a08846bd873501060c7409982af164a35ec0e4892e81430c7409982af0512028418e826107e60e5a050c083067a25443df912f058e0284348957685130fc40d8839c815f020c38f831d05b602bc1c483f117a20bec38b82de84c3404c592868f03ed08a6120823515d107eea2f861714f507ae35c81ba83cf020c1248d1e83cb54d42958d9283c710d4b3241dd90323f9c23b8ff68377001419741a9a46e56841f3415b8a0a449a0acc38505bd053616691a6829714fc35b40b7816e3dcc1588edc80b719bc02d95d4826b18746954127817a2a22092c3e31149048e21e8ffa814b001486640a181060b3c5f0409d8e123c3a046caab1af901f69518bc480d71e8c8d4403380663d6400290cd05623ada019c543008a39240198fbd000a433400f8fd3011a01ac86e8b3b1e660a3c53b82070efa35946a3406b8be20772019c005219a3adc050801f1fa600cc0228e491676150c133826523be46ac799808d0bb2172c00a81dd05760a3c1568a7700e244e43be867f04960b82022c00520c100ce0029061086a007c6c580451c9200148668eb703ce050c0128b3b04ce09948ef8f330b92004c0ee825d0092100c27d8032808b150c77f40339f920ffc09392d4803f00143dc40098d4e01dc03c891c800b01f40198419000a007c04e8033064e41a40464005803e02740198005218633d47da4005a18600cc834800900960fec00f809d000a009c052812504c201f418d830525aa3adc71980a105ee3ef200fc033003e00140048027014a01f419483050bca03ac683801902461c6c5aa81eb03ca078c03a807900d6253c4ad80450eb615dcb048d232176254c4aa89590e4e114c3c8853082470014052801f024620743ed83d91121048e00f80330bd602741828005014a002401380eb087210d42f2812516860f240a687db119e49ec38286330c023f6a075c5e52559032615b8eb0813b007c3a585e1014a00140048027060a14ec6454033814a007c34d80050012009c03e8305019202742f0874b01d600cc09182b31916078409a8f54827b006404289e4806704f4075801f013a1d2c06480a50d3601f40198005060a07ec38d82b303c204d4253413d803e02743a585e1014a1a6c0028305027a2d0c40b81ba827b03ac06480a5073e0e842168f5681d74b14064409d81924b14064803b003e029403e8005065219b4075813d013a052c5a1881d0fb6)))) (q (q (ReplayFast.packedGroup 6 0x8a60e2947d2c1e08a449d41c5838a0a6428e89c2853312ec08741c5821e134c56b81c515960dbc08741c5a48e043a0b8c10f038a2b2c0b8837b06c6270a0b8c10f02e22ba40e294e1159505c608781c51596141456b850f138605c400c8c09127505c6287810f0a0a2b5c57581c51596270c1bd817115661c040c4870515020fbc1378d6f0f6107162828ad7021e071449d8019010a2bac26b89c30c2e12f446f8805150209f603c8298838b043c0e2827d15d2143c269427d8a0a043c0e284d709222b5a0e2c50515ae043c2818ae9048a07ec2488aea82e3141456b810f02e2270c042893b1502515c2878ae882e3043c3778ad706d205c457586172c0e423c49d88df107e583c565827d15ae043c1b4817115d61bbc30b908f11aa208484688f1150105c6087817107c2006449d91d3047a2af43ef82e3211a0d843b087930f122b2c57782d51526039416083db05360a740e283b5157d0d860878019127636c430e8a80848f043c2d3879123ae13a449d801915d5043e123893b021e08a604289c2821f08a41aa8521021e2bac1b0952515950d860878aeb0a4208a45768389156605c41aa8a81275a13aa13ec2d31525091e11483550a42043c575879515da091c2778aca84531484087827d1596148c4e1822915660d84575960f107a226ca2d427d8a46270c290810f15d62bb413e82d3150213b4549427d927614840878aeb0a46270c1148ab302e21e545408365212108a657685630df209f41a8821b02de14840878aeb0b4e148c4e182292776225c3f08a810aca2a4c169893b00e60dc436d8a9e8acb14840878aeb15da13b683584ea84fb14840878aeb0b4e148c4e18229277622644548893211a158c3ca8aed04de09f449d82d315264dfc83c82c311de183c5718aef0f66550caab427d8a42043c57585a70a46270c11493bb1132061c44b87e10ac62a0457686f90f2a01cc8f0922920ca2a4c10a8ae30cf609f41b88a9f09da2bbca8985eb041d158e29189c30a422b2ca6f83771501148e291810f1879148e7458aec821f2bb42b18a810a46148400c893b048a043c2d896430b561d84577854d05aa2a4c07290190f9656448469181157d043e2918019127622640c38565021d148e00c893b00ee01cc56b85231385159607282d51525158e2908acb21ea158c571866f1596148457694df0f62159439e8a810df20d7c559456595962bb41e883cb15de35dc54f4563803224ec073852115961e645768a812a32270c2b1852315ad158e3cc80770189150640981c88a432bb428b8ae88a27160457743878a420e1a277c35507260e244e18ab3150201cc9e344ed95d62ba4a8888991152466c54092b50c3613ae28d8ad6897b12f4274cae9045207ea26bc4bb070e270a269c9c309770df4540438795ae0e1c1b7c36f0a322ba21c3cad715d6185c38284bb15ae2bac30b808512760e1c5598a8100ee515c57484bd2792237a25ed1fb0a062b9225dc6351f450dbe042893b09222bac1b79677153d124612282d51502346c549436fa16a2bbc3c880851276497c44c88a90c2e466a1b1c3ed0a262bb41b1836f15662a7c3808dcf0f6112265448a83125a2a1c12295e0809f17ec027448580364612241ca010cae2822237cbf70caa2fca22ac7cd27c50f062ad8b9286171e4450f41c3809a1cdc212403da34214940e1830b1bf600f20eec1dd16c10ede3c8807306fa3222192d37d05bd05b60b6832514fa0f045a34325879a0eda180c4e30071088637084550f3a163c8ff822129c64a2a110c58f08aa1e748ff83251a9e575c35592010eb20c0436b846f086609241ce822088df0c7c110c22106a111562c782e106031aac12687a107ee564418f9207060111065d38bf112d2480c5f94125a3fe0bd2001c0030249106600186368243000c09043e780061aca1f2c0030fa50f6e00187ba8793000c45043a5882a36ea099c133055d017602e828686b305f40f343419a9a0f9a0f9c60122e9000e00185ed20ce07ca049c0a70152024a0f9c003074a355c2768de106b210246ec81f31a7e2384424888f06810e9600183a5099e37521d2cd3f06b212f4439884911c237821accdb31a7e000c274800309de355c6ec8de103d212242cc85970aca000c445886f097a135c6ea43418b32165c0f6874f0acd000e1ac8de11bca000c6d983411baa12ec43788c909d648cc6ab434186b2000c2698db280070d641a08d3f1bc237942cc803b0996375425d83a50006355caa58dca874b12ec43788c924650d666f28de10bc20d0469f8dd906b236cc2418563111e2124825902f0052355c69383a3822e27b21accdd91bc237941a08d3f06b217bc1d1435988ea12441ac43a3807a4a4c2248ddd007a16642cd8d27099a11046ea8c8f1b7d0d6622a8dca86830adc6f041ff8bca586c83988450b7e40da0f9cd3f1bb212146d941e3805a178c976418181ea1064aae41379892234a08ec3572aea144208ac5411e5903be077837d27ed03be6208a5480c7018c07782d3022a021c08b824b006a025402984d506822b52077c11d00c6021cab78137023a03bc0318087022e092c04283552aa23a84041805311965844a65413780c6021c0428706823b03bc0318087010a0d5409b81812746149404380850b0e1dac08e418180c6021c042841726b904de077808500c6) (ReplayFast.packedGroup 6 0x146c51f80092a121e1442a89f12a42292a1e9c05b293a24743d095e700d2294411d8a530f2a186475787550eb6293c393854d1ae24ac468c91e1089e292c3ae89f0863b016c529851b14aa247430c87a129d601a44cb878f06aa3abc3aa875b149e1c9c2a6858114a24c649588d19269a19942278a4b149a431c4f8430b8dca04ca121d4e5026507ae8ef875a8267433412181eb0f42280418583f107aa0efc0348a230e6a46e489c813300990c2e3d08d3507aa01a2137c7a125e6136c3aa4243a3be4fc20f5ca01079628ba02dc05b140207ac00c83bf07aa288c137806883d7295c02d83d71401016e02d94e50dca01a41e2915f1445016e00c805b06160c7452a891d14a2090c4ee8381142a0d5452b8791048a0b541f889f104e20f1c51183d302d6458c2a681ea87a7295c1ec806886170c7452a805b14a2090c3d48019123a34d403482d5017a27c4072830a863b016c528824300322474a8f838f0dbe01a409b82d514ae02f44f8878d01ca287a13ec51b147d09be8af82212371016e28a82432bca28fc4ee8a550c3a0064004809904860b544f882590a06293413e8a4b0cde477425589fb2a62016c69e910b085a12ba121c24304de146ca4c426f84de2944a6f8a2e8487090c861831c852f1be436f8c5084df00643d3938f048709bc28b824284df28bc34782970e2a09ba14bca2f14a21e644ee8019123a2954a94958a84df188c314820f0e7a295c1de8a22848727743078019123a28bc1218a5504de142c9cf8d2a84df28bca4c8297003224741218a5525ba183c13782da852f006448e824314aa4b7441e87cf13ba183c3d38515147e467c525866f17ea01a469586eb009a1ccc1e98a5684df20f43e788391002277400c891d147e00248cf8297149609bc878431d947e006404c8d93001212ac52a87a329d241b4283831c8957277430e8e5888f740ac23d44a996fa2e0c1b0855f0a8e01a2248cc232c7d11ee10380688827081c209412585c21e8490090f7040e353c09282d08363189490641a5834a06c43394465810a101c074443b89be4dba212c0872141107669e84252216368c3394413a26201a2090c6f9238d04160828120866b068492f41eb8dde478c44b882311ae0cd417181eb0e19101e0029061219a1192202c3e5010a551a0a9c4fb20ea101c94a842b08ce054a1c3c601070d07fe38481fe87df1ef446c43e78bd6454a028c05101290f9601a910500aa104a1e0c013003a508464343b59d623b3c9e884370dee3af218ad0f1058a10ea06dc0db1b4614e2189c31506263c3a1d5d521202d0e1e221937a86df1014918846d298a192c33940098d4e00243a989dc846b1c148ca823500f23cba0e1c71d0e2a070a1b1d5332a710d862548b7b07822e62140d38312fa0a021afc00b2c290d260e88cd085bb0b7498d432f876652d2176c273013623da16bca090ca6283214cc24514550a064ac899306be260a123ce771df2121c786422b893241ec03442298c02593a0edc69b0622522a030c60d00c20eaa0e2ca6900d1047608e835510b200f40e2906104d600e41a4851123be31420e2c11d06420714959803d06aa076c741835083b707140e7cb3b15a9071608e82f106460c841aa8859007a04a401d90c320ce0b6c2e586710b9e34e4168847f06920d1c13d925718a2114406580ad29321ab462a9280823b0d5408e8177803227b486686bd065d047616b835510b204740b58e19065d05c67fb874b1ff100f61aa869102e234d446681772746071488d8039088e00f20e2c0190c5617a46414177838a05da0e5d069040d0716153906915a905de0b8869106aa34d428841718d221a3c0b8873d02ee0d540e28d3505b5071609482d5095505de1aa812900321a44347862902e2188c02687372a3e05dc0e2871903960d1cab4832e83970d5409486910d1e05c4026951f02ee1cf43af953f0c8a41a4861849903b50716afc961108f608ac2e1417786aa18a4861911d13dd05c63478773039104de700813599824cfa094d4ed0b1e538c1aa95e70a21043e009801b2786471a083c24b240e47240e7820681771e7483e40698176043c0e28229003224ec03489c3047a05c45728a8100e64f2c20d817315ae091c8a3861d15d22b8c438953b0f12144a05dc0691386043c0b88ae50452006449d8a8100e6071411e91a30fbe21e492d84b30fc2225c3f181872796106c0b986ed0e0a23e447d851515d20bb4a6790890f92153406f82251526041c1f180bb07ca1e449d3812910e214b434c84c10c261854573887710e61fdc0e585c715de199c1f340698452043c540817115ca1bb400c893b00d22b2c09a8ce880d308a400c8519021e1c143d482990c1e01a483682ec80d3043c54082990c2a184c30e822905aa2a4c00c851915d224ec0e2817115ca1bb447c8069051e0d84559817724ba04dc41388210cd2199c44088d50de646fc1408d0c86c301943d48253059e4a9a14cc229003224ec28c8ae9048a043c0e28171269a2b9213ec41d10d108a6087870515024ad457581c502e22b94376908f11ba237c44d883f04522b2c13e893b2bc654444e1838715d109f657581c5021e05c457286ed0e0a2a0495a908f11ba226c04289c304fa14549ba8ae884fb2bac0e2810f02e22b94376870515024ad484780851386237c402827d15ad)) (q (ReplayFast.packedGroup 6 0x430c002803b035603ec124851d0b46011c2b7827983a62c8a07dc06521861af401d80b900a243ec750847f246e03ec0878451119a12546c2933920820a0c4d88995136a24ac4ad8279130a26ac44e87e510790a0e17580c50506297a175cc9b19f2039c3034283818a324c1758cfa8347026c866800510b20b6a04dd0cd000a00ec00c933501aa35cc053809b05aa419c8618815007223940d0409ba19a41a404d8177834658fa04dc03b00320354053933501364334002817720ce170c2e48283050d0bbe1228d168357086c0d5425d8f1e261a0ecc25d03b108063b9820085830c4c676413987fe04e20d0c117210503a60d080e8853b004c24240b3844a02ca045c22501150a56203938880bf017c78e427f993e18d2138c2ef069902c6058853a84031dac29941cd8f360ea2059c2190165022e10c808a8363144446681a585de0d2a0d0c407013105ee5668c3080af1ccc3378c1f20a6119c36780570921055e05e89a10caa2692092c0c101862502050c157151602841ec8ba4814302845ce960d0249055e0508b9d2b0a04960508b9d02ae1624545879f16ca0f341dd82bd16a61cd498f812502af055c5b24125814216045ce40a1824a2e9405083d91515049609280a115160f3c1ea8b65057a059e37292f2824b028454583c516a502be39985772cc102860928ba1014202bc5b281a102ad0496057867f05c202bc5b2812502af0f445d24125810a02bc2d3817a815f04945c081571742195c057808505a6279c9698b1c815f059c5d287a1024a2e040ab8ba10cae23f44ac907d048a03040578b9722b616bc57f958f0ec6198432f8893112a22644428865030e123424595ef087a43642ef802908a6084c07188ab097214ba0b3c3d7057a00141e38b53024a2e042ad865902ae2e8412683f70ed248640b3808505a6279c9968b1c82cf0a6c5d08959018247da092c1251742055e0508858824b055c5d295e7024a0344480412582ae2e942c895e70f421e5433f824d05be059c09282cf1641049616f85912402034c0f8921d024a0b3413f804d0e5e1b84ac64167840a080c06980cb2a56050c1aa8673034a060c4f39149171d055e0d88b1d05a625640ab81cd232607440b341cd848a02e406980cb033a2e2407f8d3302cf0f1c5a9415783622c741698959048a1e5412689e702ae02e4069819d22d62e245b9867b01fe03e43ae812f039a124c101415783622c741698959048a195433f824d0b4e08042b5958f07ae197433183c7057a2e245a9913902ae059c07c827116e508064ac82450caa09342a68551172e074c10084d12bc2151422f8b88836319541e388ef16a6230c0e8889b03622564042927313ce153412085ae836319948f695eb017215348fa41a1abce2d942d381a105c20ee4a0e8b528343579c042817b825215a2057c55d0a9e2a2c5cb857d16ca53941e582bc8143169c1aa8569003225640508b81048a1ea416a8b1d018203948f287cb030e423444c80a3174a41f45cb854f0b5a1d84160829b053a48245a940a38f1a506a050c0a105b605ec0e8829503420e741cd80a3063e4fe480680af29d105ee14a80a105b619c41aa8b65213a20f43e7801912b206841ce839b082a028c9fa831f0da61b9c2c680b9019605ec24a92270bae11845c440a181420c2c5a940a181420a540d040a1836216340e882d50f5257fc8fa962527e6028434941b183a21ea490c91f10eea1ce40d8869283430d544f385f1063a2a2c0d083cf16c9068618e8019214a2dcc4ac823d0f520be45ce81a1116616ac5d28eaf0df90c7600c90a516e625649158b9d116656345d2430b877e0f1c60d82bc852b09240af858d052a2d941dc916316a50a560af858d0f5253c4aff82bd077e2d4a138cbfd173a497c44c818704e201d48b58261017208544638143040e03042c692bc84e327944f3861713b5090e4f2895700ea2dc203cc079124d04ce1b19537164d016e03b89b68013090c0048a5700b60f1c511405b852a27c40048a5704e20f64034830b0542016c2a695ff23ea59bc8a0405b826629440048a5700b6294c138891d07b201a418e955f05c60a544f8824d048a195485f83d72b1e15ac44b8a010ec6198c411951f15ee1a345258a55142a03fc384904302de135218ec30b052a27c40998a510012295c02d8a5304e2247412286e925f615ac331875d14950c2e0998a510012295c02d8a5304e224741ec80690caa4c4437483d72b1e28044ee951f14210a560998a510012295c02d8a5304e2247432a8665101a0f1caf5829b14464c44374427184e201a40048a5700b6294c4ee80630caa3e941eb8005140109f606380cd01ea095498884d52bee523c80f934284e300241ec8a56826704cc28a8a3e8267002452b813307a228ba099c00914ae016c529813306aa145c2818a55149a1bb432a8d2c826704cc48e805b14a6002452b827100d2265c32a80bd242a2772138c7ab1a6904ce21a8133048728bc00483d114ad04ce3d584072c290026121806900120f3c517400993ba016c52980090c32186c13e8a54801300241f8827114aa1b6c09942718266016c529800906aa0e0450a830b05a627c45f582710ffe0a52185c30b23fa2942185c91d00120e0450a9457147e1b9418e4009861642f4af3806914a208ec02d8a530f2a527448e83d314aa) (q (ReplayFast.packedGroup 6 0x1cbc1448778818f02d45cd8bfd16e206340588957066a45ac0948126816b031c2c180b51511031e93380c6816b02d4063c0b105c102d6b0680c6816302c454480b5018f0f645d140b1818e02c45b181b12c2a02d45d183c716a21df491c900c818f02c45b181b105a62c6c85e8b9b027a585c05096150ed202d45d180d1018e03340898b7f10da0f1c4498b51211a4d1c14d8a0b23f22e1a0d8c0b116c6101c0438543016a2e8c04282d307e60d7c4c0860501ea267c13e8107878e2d4205ac0b116c61e8405a8a890afa579c2c781f1080e041c1af80d1084e523a05ac0b116c602d40c8c3d5166102c6a5681b116fe00f41f68085032202c49c681b50b0651ba0dac19117460fb41de824f03a22d420d8c1911746092c068858d077a437c5a84191810a16240948190816302c45a883bd174502c61f680b101422c340d881b509c2137cb018d46836b07441f6824e816307441f680850e0a0f445d1858f196248040ac80b1020d06c61aa85170323537c5cd417b847e2ef496e40b5800a5272058c013003609ec8e3409b8cc61e548c540319b260654029809305c2026c6e28053086a364c04c81bd006a168c20291a527d2415c04980310d9a3a0c8d780b10cde19ac76481a3185102c604984351b26014c8d293e90132101474191af050200d403294f70d2658fc3c387a7236203148cb874b192643441bc8cfa813741846c940939b2610d40298099036e06f404993e9232e00c401a84050b460fdc3b591af01922b5415b819501663a1404d8ece8127014c2f98d928063011c21a80531b264b3c049803101aa02c40de8afd036a15bc2d1849503a2074c86e82df0b9e0c9418440b1886a364c04c80539b26045c058849f093210d400c846500a6046c04283e5010628cc05a8537267237bc8a840b19b2610d423280530162465c08b819127d2046c042817b07ca00d404195510242068c62982d30f4a06546ff87251b1a0ad41da41a391d61f1483d417b9b2610d40429378816310d46c9846500a6145c05840539b26045caab8d9300a606549b740b19b26045c0c8920b273a02c400c8949232d02c69ce850304ae021400c8d93086a02c4004846527d20df43d640b1a73a140c6c9843511d6560483d85b313f6137c1fd846b08da37142e885cb01621c241b7834529a1014e0c8808527d2364c21a83e5006a068c9059551262a014c3b5916f2c2a160c0d8817a834706449f48085217a23320c8c08527d2364c21a852507ca55449d188cd00a652740d193930ef6555c5198191232d068e00c88eb093e4af40d1431d8f4a54f2187c2ad11ed0c3615b8eaa8617555c3b6961485d70a340504217838203a20b4c0b900ca115205dc291051e0ce202bc26b20c2051c01c403d8a9a015c01e80bb175a579a05dc057007a0b6c0b480f30496021400c854d2402041c87b8013003602ec10b827b22a20d4ca7184a4842f53b41cd40bb8a9a05a402b8107003600f4900808502520b6c23a80bb021e0c54861846d1f2e11dc7ce416980ae15340b4820728a64d620b4c04705c102ee80d816901760b820b4c1d309a25432084c227217900f62a6821724ce015c10b803d0ab6042423a854d02d20d8214bc375014105a623a81d319a22cbc12683c3242e080c5a7816926964c4210bc03d0ab6085c08482e12342015a01ec1090a9a256c01e926716ce145c050851913d2302428a8b74844f09340e99217030a080a01ec1090a9a015c23a8361007a074c126921713da080a01ec95b173e2d9c8908ba32ca2089c4f48b6706aa0dec01e836d159e028414b8b34844f09143cc917c821311d4084836100ae15340e9824f19fa334486641098a9a499c04280190a2a145c0508109174627a45b382271825042602b85170142153428a92670032155418582eb02122db2185c5170142499c042801906162e544f08c1316bd0c2e93382eb83a6093a141c6531ff5093e125820302d6351a124c143049d015e02b860b0a9a499c6a0405784920a0c02b8c4d295602bc1ea8b2e80af1e7c2a6916f00ad042630b8b9480af0a0c2ab854d05d615c42a682830aae145417082eb079e252c5ab89370a32140c4ec8b5d0212015c5ad42eba4ce0f3c5af428384922a1c2a682832416499c050851514fe24b428c89b7181229f2141c2490a2e2a1a124c54d0aba2a143998249136e09044bb8a892776225c46b888901421d6c35c86e514ee0dd44158765231d09262a68a850e6625dc2ae82490a3a29fa124c55d151215345428085125a58c40508cdb266e1d6a0f8d49d04aa101c212800a8347064400c86351ff5064600c808501d218d43bb87fd129224cc1be956f2aaa4fa20c2c9ed02d607f40f8815f24e6041c1d6818514e20e6428d840682ef11f422d411d823a3c3c1878eee823b0c346da409b886e3a5c73a81911d85011e00c90cd000a026c42c8047023a00ec06b80a7269659bc4f686bd20ce170c3ad81bb0b920a1c1a38472823b006401d804701ae029c056934b2cde41a4866800501362164a749219258a419c2e185c9050e0d6408e86d518d503ee7768524808f41a486680050d9a011c866906902ed011e0d190670b9a172400c89ed219a1af40dd90c30ce2026c065922b000a2164834803b1d064e3ca748787008e00e4153921901f6230418140fb821e495a023d0670b96) (ReplayFast.packedGroup 6 0x3a6419d8e8507de1ee476741f986d23b4c0008705031a380c0cb8ea3000a0e64198802f08120c4443f881d1096586c21a93d10f020d8a0e6c36911060fbc4218e85102e0cec43f8e988057446c01580451d4500ae000819527a50006000819500550006015911b0056011476783691da61794015818d08123a8c1f28e85051a076c68288ab116222bc813884b114e220c73b84d1039a10441ad800104ed076e21a95550061073676992e11d9500ae1b48e03005210241b58ed3039a3b441af8ecf27a200ac73b84d11d961a640fc87491b1100ae1b4888303b6211474c88ad00560cec742435f803e07361b58e031d46065c73b956906d2102408280a11a9a138426885171d9a127c0e6835e86d7380c2f88ea3032e139c73b4369a1863ac2178c1a5287d0ab6516808505c20696a5c8a2d06d60d540d2804715a906960be8019054e46bc0d286ff1d0654c417882ad20ae00e21b0c0c519690d7e01e84a8820b0414767415b82b654d21a9c5031975007600e850708050d364bc89730aa225c21a5c409213e178c2ef81cb1ff50d1e0e58ed28247048c72d43459fc21a320cfc19f1aa904f615b813c8673157432b8c84866b1d6c197c4e103750ca62ba88e6864b00240a280688613185c30d80a086071274184914c85f705ac9ac42f38e963ff20b8cd1502e10bc62f4863285570aac701428fa186012213ace111e160a4477841059d460a4470140fd81923d32075c3f307e211641638381094903267b282911c51027ea4994911c3a0a3472c4049813e3e5c07e8eb120d23f0c0648ef913da045c7208291065a415402490cd01423f146bb96170ffa03446a040c981fa3ac48348fc30076027c7cb8049028603247209061022e06540dd82e120aa03ac050828d1e5a447c02a83e5068e0bc40108253064d03ae5618e8b034103267e2809f1f2e065c07e8eb120d23f0c148803b252243347e390550e9602846bb851f13d1027e00290cd01fa3ac2024cfc5008e0322012c02506aa00cc7b38ffb1e1a3ffc19f825f013e012479f833b1f120c440754049910621144568843204e0fe4012828f009209d41f788b7257e1ebc07281048557011415b8e5a834f16140d3828d1d0a3cfc2408f38843b021400c8ccb148e32d46638811199d07de3dc911b003e05446d285eb20d255a481681bb2aee07dc9df862f002e17fc155821d05be58548cc94670ed20cba10ec2f305a20c0c10e9601241d0aae2f58151003e40b400a8229218655dcab49069217a0aac15681a90efa4bcc99182fb260637a420942fb82a24bf2142ce5b056e380a0a8c7a5039655a439183f70436087428d828505aa1ee42958e2d0bfa06ecb0882d102a20bea142c7a50e460fdc10d83252c22180c142801320590c96391911b2c2e430c872803905bd0c7ea97846905a101e603c80b085af0b5c00443098c9219d2180ce851e7e3b8c79d92211e810376b1380dc8563006c00a8050853328f41ec89be84fb1994072829884f700141ce4251a8ba35e40c9424f815a55320f9c8a903bb198c13e41cb89be072c2718782839709ec0e5801904a1071616c81c48397077426f84e70395077613d91750e32077489e81f3000a093a0f9c71904f618d20eec27b22ea1c64a9885d309be07cc27185e709ce133c0ee83eb258e473c56241ddaa6207741bf87f7158907760ee80d90825093e13d91750c06093a144d0851cb509ee13d84470bce137c83388ea8503199413ec78f0d1509ee834832d09be104a127d11b060106c62da81b0848701cc1b8423f8946230ca8e421f8ab640820f8c78d0ab6488a0f7c0b9093506d6827875c83630fc412d41ad95a25184a1e81fb21dd067e2ac8735153504ee5048365179503de07b82a3214d04be1128219025e04ec0dd419182de13e20a0c2cb17ba017209ecf4905623a72093c3d71609041e4df821f136d031e1f8815c816b039c33182988163031c5d183d9018e2e8c97b80b112ae041c05a8b9b018e2e8c3c6813d13ca0cd45b88127014214140368b8c820f041c4f2813d8a3a0502083c13d024e02840638ba306d2041c5a041418162255c05a8b9b16e2031c5d1878d24be225c43e813d05be14245c68107168246fc8e0841b246e2e1a083caf7020d04f60638ba307ae2cc2093c0c717460f645448ba307ae050497f40c781620b8406381ad16fe00f40588127018e146c74580990486395a093c0b10b1e162c06c80c71512049c4ab8b7f017e3a2c28d80b10132090c701412795120f3c5b140c78162031c4f2912d1662049c1ea8a88824f163c0f540c7814202d45cd80b112ae06340638b7f007a4f8c44b87e1024e4a0c09e8b710132090c0cf8e570b1e559a09ec13d0a0a2e3209ec127250602c44ab80b5173602840c68bfd048a45247dd95670d7253aa093c0b50142031c3a18305024e0d5409e80b112ae2e6c5bf803d031a2ff41219020824f0c1405880a1031a1d0c093813d0132090c71c413d8162255c05a8b9b27c6225c43e8245086a14145c68fbb0fd24d349de85dd0e1e4b9c96141278162255c05a8b9b0142031c9f188950fd62dfc01e818d048a04a495c8a89015e02fc5ca8455038e065c0f740c7818e03362c594e2818f02c40c680c7019a064454440cd882a162c17082df049a1e84a7295e7073247ac90390f729d642e419486e10e62))))) (q (q (q (ReplayFast.packedGroup 6 0x111c024802908863e6c02581cb213e3e9421a8fa71b42011c08186550c9a195c20794311086213c02695690f723c9c778830503b24d4420091350d2e198c0ba404d96763d341598fa4807b006421a803d0c6a00f4834803d004a519cb088019086a14aa01ec43500a600f46a8803d086a009402986f9053a182407a93a32c2219dca3380ad1d7e083201ec43500a61824012948d010a00f429293a308520604042801926fe0b4ca4c92b9286e00ac64c8309067100f621a80530c1203d40128257208e00f43b587730e0208048b784f503ea0f0201ec43500a6182407a8025208e12b4a46803d00c6083201ec053086a182407a8025208e12b4a46801901620c24041803d247616cc2bd804d01ba1612041c085217a5262012c08708ca009202bd2e11fe1009601280851d41009686180850236045c0438057004a020c23a84c70345009602b8025223610ec02b911b218600c4042811b0562045c012808700ca555c0058001032a138483083e5031e00d404181210b9600e493e800918660d947a74057a236430c018811700ae00940438085003206549b78d4d2aae011c24f888911d632a43bb8ca31ad2002202bc517004b021c032802501fa04140058057217a0ab2082c0852236430c0ed4057822e0214861808722360064a688cab001232b461f80570eed03f608b802521864e7202bd20b004b015c07e80872236009202bd49d00ad03f602b90c3010e446c04281db293a0ab203ed22f1872470a02bc07d00ae021c04280351d424c543bd955680fb015c042807d1d420c2a03ec0872236021400c80fc80af015c00c80872236021403e80fd919a0d0a03ed0c3223602140ed8087022e046c861911b010a00640418a330eee068c95e8ffa80af021c02390c32236019404286090062002c10e86191f46018c1be8bb88017015c03e8047010a03f472d800b1c7204141ab88cd0caa2ecc567410580ae01f40058e391cb6011c0428655293a585c37d400b80ae01f4082825500160294850410580ae0214002839481fb015c03e80fd014a0aaa07ec05700fa021471c922f2c2e43a203ec087022e000423280852aa22b541ef8dff05a643a202bc08500ae01f41d380870236045c0c783e501062b542e59597212501f603e8056812f26046c190fe80fb01f40028e3880fb0d5472d82b7056600047148119022600ec0558b3b23d200848e3959713ae1dac3b983232c2a1d5416e4057a0c24334142405184f602942a1860500f9011e07e80190162011c08b906720d2172c04f8131012d011e07e801900ae0b4c0588047010a000456a82c507be164c37c9611021e519c01a805081fb006402b82d3008e152405285f1000a13dc125807d833e2a6a02bc04705b601f41c7805680fb011c038d61705b5011e00c804705a602c403e807f00e2045c6ba809781fa0acc2184071808e0064058807f2c2a1db4169807d00e20a3c204808515aa568494782a7034e591c24c9597292603bc149407f85a6001402b407d8032072c0fb4071828e418404f4057814a1c82023c0470032021495c80571f4a01ae833807e80af021413d40478032021495c80470002021413d83de808f0064058808525720b6c08b80a50bd63e94a4882c51e2900e605981ba804b0d0c011c04700020adc01c8023004a00047d28ffb2186015c16d86cd0f522164349806b032a0bdc6e182eb1e7d01ae0248fa51ff600641d7924f1cb610f4a024039800a1c84012c0010046430c15d807d007201142a185f1000a099c15b8049069619fc72d843d004a01c459d8f3e8073008c8618049000200e4475848729a201ac26f8dc280d7008c861803929a20004024848700fa01ac00c80a1024a0a341d78115006a447c02a83e505960d6201cc1cf0046430c024834b000200b403e8039086a103c42288ad13de17b403f8fff1f4a341479f407f856e000201cd0c30ce258fc03582d5003201fc0d28d311f4a0ad47a68b3b13de00e42e5803520ae2bf45a5809880ff430c0248019087a00c425f8d111cb62cec15a84a680fb008c03e402b820e45ec3954023803e17ac86181cf13dd000601583690812000421a93d10062054c0429554800301fc015800106d210240c98d87012e02840fc8d4d004620b4017826904ca380c73b85c90b963b4436681b70d923ecc058409783263b4c0e6802b00fe361c7518ecf06d204141468e851da2447c20283e5010e025c73b874b2269025e91c8097035e1dac74182cf05c107e60c98ed3039a00ac03f8ea31d9e07fc1b441cd80fe3a8c182831726b239da0c9c36900563b3c2ef8001065a477c73b8305227e133c765415380560da4204843527a212fc018407f800a00ac767800106d210242a191df008a099c1328e771da6380c9e885cd002e073403f833105fe3a62015c01f039e0d1c74295691cee3a8c2f5836902a60cc488d8e0300563af430083870886584431941539d0a17ac0a9818f1c05054e1b480011d4655a473b82511d3217ac14581f91d96064c75e86010886054a0c9c5e5087205540c94251862e42ca0fccea32ad239dc18b83690bca00048c1913f0e0a10d40fc402b851610e412840018056150c000802b065a55a46c341f987ce57c2015ce7700560da4766840911d6127c23d402b80021c140c683690056380c0cb8ea3000a0e6419884df03f2) (ReplayFast.packedGroup 6 0x11e015824d001e0f5c5f9816b22c60f1c630403da37208843ad402b800e0b82007c007001e32fc01e8ccd0e5200ac662878d0a9a266412280471956013caca85311966113c3ae8bbb01ca0132027c02b198a0914109804d818207c2023c58d15ba00f41ec8ccc807b162c655858f15ba15340158cc509be00f44cc80bf01b2000201ec03d18fa101ca4e403d810a0fb442d83cd07760d5461b8bf318c23304a12402b808e33342c08047199a1e7c8b789990a2e332c01e8add005631f4023851905e2022441c88d710fa1f8441b8a450472003c65f81c7286a0f742818cb902e630941e6817b234608bca8d83db00ce039c4284047805631f4685803d805631f42c4803c8057561456e83d92c1a3332007c04718fa003c0158ccd0b122b743cf83cd16f22fca023c00f005615c4666402b808e003c2818cb90ada00ac28b804d021231f2026ca4519961e240b9837b04920232023c519001d00de0158ccc801f003c63e8037199a15f4057803f95ba0f545f940378056003c63e8037198a07840e985792ca2089c69a8cd1148a2b0c3b48bf3199641041ba806d1971003e007803d87a23332007c3ed198a15dc39988891996003c52296511a8500de003899880570f6456e4019882a49f2003c025010a001c00285f100a201fc003400b8d3a1a7c1e44007807a013400c8007005600dc005803f0105002e015803d009a020c005804d010a00dc00382fd0cae011a01bc01905a605640158007007a013400c80830ffa0df4038894880570134042832d2472123c2e4802b05a65274b0a96170ed6500c37d84e102e100ae0058007007a013400c802b01ea00dc01fc7fd06ee258201bc00b005603d4012843105f63502015c32d00160094003804d008e0214a4c86570862370c050400b8bd61ee400390c3004a0064834902d28ce004c00a800b0a56180c88e8da5234e05340e181c905a6574483d862718d5002e01281cb003217ac1149569218601240268103001638447878ee3045a3cdc2f292d880170094026803d032e41a41424007807a430c024804d008e009400c802b006e001c30787b90bd60c14ab49069205a08a40e5808328ce000424c801303c6113c421884d109e409c3e3803f00a6065c0058e4d1cba38741be8365226a4d44027878b16b1014e8618049009a00940818e111e023b8c1458cfe807f17ac3dc80190c0644746d2814d03921d7cae8873722e1001e01b802b08ea00f48618049009a0094081834b00a6065c003827526c6187c0258ee31e0218349bf805905a643fc6a04007809a00f4029819721860124012834b006e00ac23a8103065a00fc91c9359091e025c26880071ffe3ff434082911a823d049b182d300862052003c307218601241a58475117e21244538029007a0134003806b00c63fea035d0c3009207fc026406385e61c3c7f7400780920df41488365000e3e1a029c0250056002c04f8b3b1c5200941598e5a806f00dc06e804c806f52740268085007a009407a8ddf119a28ec01b83232ca900de0b2834e805700dca4e803723a2430c031804d010a04a401e80d1086a03d46ef802b0a4a23341e783c5208a2d1a01bc03d218610d403180d100a601ac04080371a81034602380251119020606890c3009a012421a806300a60094023808504aa0b4c850937f219a1af406d80812c2e02149c34081ab120202068c43521860134024806300a601ac01b8025008e021400c81e50c1210ac217809f0026350494880db01030c7432a86fa806f009412580d11a6e466401b406ba186012403180db0b9201aa031c435010a006481690690bd609fc2fe81c9002a08a4aab93dc807b430c012808500c600f404083ed05b603cc07e90ff128d03f621a8049004a0064499939b0c62036e0128122810300f403190c30092009400c808112664e6c72d843d067e08a47fd4081804a167c01e80810d6a0094169803d00c610d4861804d008e021400c96152c2e1dac31a85250612014c72c84ff26fe0d44a498a7901930f6437d4081810a0a6201ec063009a011c042812901020324a4e82db13b2186c01e91d1286e28dca4487950ec6198c518875d2322113c9588a34807b430c031804d010a04a4064949d001200f406188cd0002141c08c803b01b50326040804d010a04a4a4e89be81030134042812900c610d4861808101920f3c1dc83cb056e26f44dc80010e6a41a46ac8053137614fc13840c9810a013409483ed241650dc1e78063008e02144e489b728e2535a040c085009a04a48618063007a0f3c89289b680c7430c024834b019202040268063010a006407e81cb03ee251a07ec0c9009a020403190c3004a021404f894705a6051c9bf90e315ee113448540c98102013401280dd013e2cec06482b3075d03d609a86d923bd037600c815901e6527401281cb205a55a483487b90bd63304009801528ce502c0dd80dd0f36083c18f86032c210376012906928ce17ac0428019119a443c7124081a1860124081800b02aa0202043c1fd1e19020e0128288809b03740438fa501063e8c2ed8435004a38e408190c3009a01249b48f2681bb021c0418025009a027a043c0251c72011c00c81031f4a195432890c3009a021c0248f2703aa3e8c0e586352ad21ee47d387051de20c1489a4087804a0064861948d0c624e62041c0251c72)) (q (ReplayFast.packedGroup 6 0xe045ba8ccf187618649d7419b8442040c11e80df199205e4007417f844208c471c417999021e5c5f4835281bf05a411381691492003c08182452776576c44b82150fc2037c5fb824316e9037e081800f048a4eec44c81870216576c10a81691492225c3f0819b02fe037ca8f8ae103d205e20bfcc8102d229248a28b7482d3147c06fc0df199e30ec17a8ccf0206003c122816881bf040c0078ccf048a037c0b4c47102d9037e0818ccf27c6227c41f8b7506e60edcac58bf71492320406f817915c2003459940df8a9a040c1c680df02be081c0b4827081bf040c12285a7001e2b8456c8561017a32bc2848cbb00f2092420d80df01ce51ac65b4179820602f40bf8cc303c2003c3ca918715fe57b444b81791a620f5410a88232abe2fdc1718af7187608845248e8b199e410c17ac36716e905fe0f0800f0f2a040c48489070aa635c444b8895113221f43f58187017a40e457f95ed02f234c41ea814300ca009c07080e317ee2bdc61d822114921cb40bf8cbb0de612dc8bc424b861202c2011c023049500c60118030801f008c00741f7804607da16bc02305ad04ee011813a835b008c0d640b1804602c2100c0230401055e011815685e7008c4a442f1804611ba0fcc02303f10bb6011848285d3008c174409180460242175c02317f90b860118712854b008c15242df80464d92088c0230221082e011820a85bb008c64b42db8046435216ac0230c690556011815485a7008c55442cf8046289a162c02313e50ad60118c068557008c52d42a980462c02153c02314d5037601180dc81b7008c06d40b5804602d2040c02301010a8e0118a08853b008c607429980463062149c023139501ae011806a8523008c610428d804628e2144c02315f509fe0118b0884fb008c5834277804629ca13ac02318e9091eac18247062e534200cc2b1003109ce1eb8bf884af139c70c40d584ae0352130ca0d029a01cc59a41b1876e1b0466a416da62e4eec3b288e8826f185c3c78137118a237ca938d0e826f1f443f38261042a18b203cc6ed202e0854124404f81b20002018c07700f100ae36b8031009e04dc0158d76809f00c41c782508063146c13980310057054401540318dae1d6c26e86d700621ecc29394ed0eb635546a681b104e6147c270804f0f363abc3988cc12caa141c20e8e3b0266420472c8b2917da186c5ff40318dae35546a6835504e6147c3ad94ed09c2013c13a854d0e6a13741c8803104aa2f6c560816d10b6106c5e689fc84e71b5c9f8827284eb1b5cb0442738a8258fa116c0bd0f2a08b2031cdc900c5067e0cf9346843f179438741bf8f1a087a0d8c1bf036109c60af90fc82f7008c0bd42698d72366a084c573021103de0c680f6846b187411a405f80be4dfa0abc0c302ad096e03a88b284af057c262425599ce0c6481f4251804600aa127c10700ee27a20ffc4a71e9a3da40ff8f64849729cc1e38a2684935764af7423987ae2c2a118c18d009d08be30b947a824b049403480bd01a108b661782132bd9011e0238b7482b30564a618672813b3c2c04e8ef0845304c47f58146844f2924110cb7500e6040a003c00726d900f6003803c843b001c1a6420f800e33da03cc00700f10836003824e8267001c09940f7800e03da0d8c007036108060038440824b001c0924157800e055a0fec00705d907e6003848883cb001c15441ab800e06aa048c0070121078e003847883b7001c4f641d9800e1a120a7c007029d07560038dec839b001c55741b3800e06ca0e4c00704e5071600382a28387001cb3741c1800e4cd20dbc00721f506be0038dda834f001caa641a5800e503a0d1c0071ae5067e003934a8327001c9684181800e4a9206bc00701ad035600380d481b3001c06c417b800e0b7a0bbc00711e905d600388f282b3001c12d4155800e249a0a9c00712cd053600389788293001c4b44147800e259209ac00712dd04c600389728247001c4894121800e253a08dc007128904660038988822f001c4c54115800e245a089c00712b9043e003891e820f001c4954105800e26ba081c007133903f6003894c81eb001c48d40f3800e269a06ec0071359036e003899081a3001c4d140bf800e25b205ac00712e902be00389548133001c4874097800e244204ac00712d5024e0038930811b001c4924089800e2452042c0071251020e003895a8103001c49f407f800e24d2038c007121901b6003893c80d7001c4d94067800e2462031c007131d0166003894280a7001c4d84043800e248a01cc49f0389009669c864305e90036027803504ca008c01c8305006a025402181bd004a168c25f911b036e06342028053216a146402c82312186024c0078ab700ce01241a5806b00c63fec78584f32b6a44fc421884d1fde3a040a4853d099621047f28ff5092a00346e0817680d7003c01280650a5218641b0899a80cf009425f90da80c701247ec8f0b1e7a0d2cada85fb0841016688d8025097e014c05890b50072101403290c301262dbc4a682e904fa02d47ec84c31e7900e60de8025006a168c57e911b038206dc202838b00464a449b780390c8d014e01282e080a3381c15b8e66808f0f6453f403f892a340c24f403781be0854965400f801e00dca718047007d00de0238036809f001c04c40478056003c0238ccd29ca56445f983bf18c1) (q (ReplayFast.packedGroup 6 0x42fc8f995eb0eca1d8c32e866300ae01be3ca8baf1816300c8c8950f246e03fc60b8c11083640d480b844f042214c2034c011009a053404a80578b163fda008c04d003e00440a6802b057a51ec30c811a80231e5412290bf2bd6563c0609021112e224c44a889f23e61d943b186630cc2197caf6888510162194109821501c2038c037848b091a0ff421e85df00d202ec297845d2542218c43080570fde0b9c00886a281775964902845c80d3097c15c40118bbe10f41fe806900ae0ae412f83a1002202ec22e885f1d02229c421821f110604b205dc52f0972232410f406990c6234422e821f0a5d015e404829f0571013600f879507b2195402b80bb048a094406890bf2bd6563c1a28897112a22648f983c70eca198c330865f0bba1f84411880b10ca22a403480c1037e013424680e100de10f415c84d9053d01a603488ff17522f54139824d01fe2ca426a898d02de0af47458ac32ac600241aa8bc70332472c19b40d18e8615341f487d7049a074c90b81db040502ee00f8057012a156c1ec80930caa16a41e3935728f6225c44c81530eca198c3328823115202fc08980ff04a2093426a811b02de263415e8e8b1586558c0918355028e02ec9f540578caa007c1ec874300ae0f1c12880d10126054c12680d30482147409140d3a77657846539473112e02fc089876510fa48dc07f950f083613540c8813480af007c1ec874300ae024c0a480d3024603e406981230caa51ec30b8d5e81f31534ae5821c81a719543ca9373113222a4a6b811a81a3015c06780d10b1a05c2068d3332369015e32a80cf003e09440698057057a034416f874d0e15015e561829500ad034e32a8251078e007c0af80d10a9a1544b2295ff03a62f5a068c58d1fed033e00f8245019e2ab432a80d101a6153407c8aa1033a07bc10440f9803e033c55680d101a615348c483c71531034e5568795048a42fc2b591f30cc62a3c8c88aa081a3033c5568655003e1e541228aa5081a498c2b583452b1e225c44c91f31536198c35c860f10fa22a45478aa114ee186c4c68a9d057a543c91b87b31546106c8df8a96819f007c3ca80bd07b2033c0688c17038e154c61782511ac22bfc0a18baf00ca2cd4130810302d24a9c745950f246e2f3c15e8c1108360d9c2dc40d1819e0f6422f80d106522f7a068c0cf07b247348c88bae819f0f6405e81e88067113c04d401f84a2007c1aa8033183a034c5d580d11586033a069c033183a007c1aa82990262199407288ef078e412445c8bd9154e423469a81d1216e1da460a40d18066307400f8355165e285c8ca8a0704a605f41fb876b235e0b2c1e38bd90d5e033e1ec8aa680672cbc00f83552c8200ac8ca8a06803f034c068843501f20a640988b2f219a09ac12891df003e150c1328015019e0af430c80330caa04847484033803e19b40198ed91cce3c5c05e807319c9033e132801704ce173407c854323be09441358b2f01a6034421a8299026200ac1c98389183a281c17f865500e60f64067412184de3072068c0d117e20a64597861b04a201540068e67056e433470340d197e2034409840f981a638e40988b2f00e601dc503851d17e1034e0698019057a03e45f88299026204dc50340f9857a0a6400c8bf10c2e01942848c0d23f6237446d8835115210fc8b093b50836301491b8baa81a7006410740d180ee2cba04ec0191c7102462c8803f23b5015e0998e5a80ab054416a400d80320032022c61d049500d62c0926704a100b66b58c2b253d0066016844502f648dc0c785cb006a147400c4035806a06ac830819504a205ec02283e500aa447c16581bd15ee23940f3832703ae04bc0ef4045831e172c01a81ab089200b402b80450a3a09440bd81b70342173c126812b03b1015e1d190d6805b011412880912bce1d0c2248049073e0004016844b086a147428d834b0822212445380570012034427084df099604940e6809d06fa0c947d3821f1f3d0346af3806901a2538c45140d1800207b47d0405780020124475848729a2138426f84cb048e560c6e18056812314741cf8449088a112c0bd923701f223ac28d92670002019409080d300ca499c0908009036e0ac4126838503a603447d18fa51f42024417981b105b503e6222817b246e1474158839f0892112c03284e10a36137c28a84cb01f215e4236907b027204861758b7d024203145bb413980ca0afc068c00906fa34d467580d119b21e1c06240f98002012409281cd01a6121c6e194d081a70494004806906fa055c7d2403fa9d609442be95e7049a137c85c90f7027258ec86180d3030a00fc4b180f88273480487b857d0f4209348ea8139040907f60e0854b03f908867868ff11ff6396c3658fa483d30a440a68c1d2bbe302a0cdc9cf0caa0a4a0bfc0df0caa003a0bcc123017a26e2081c14d00ee2cd206fc0df1992040c28c8a488207040c5ba837d199e037c28b8cc88207040c11e80df1992003c110817902fe037c85e8cc882ff05fc63180df1992066c0f482271a02160caff422781be332412c916c83d308840cd81e917ee0f54570417f844205fc0cd822703d3003c1c78ab703d1089e0bf819b0442040c11e823118764e94113423181be3324081800f07122dd466795e306a5089e5fb80df199230ec172913b278232ec2868cce83d3040c11e800f071e) (ReplayFast.packedGroup 6 0x2c01082510086195c00580c1006e00cc01a89e9131a230c3e7810b049e145406f403382f600cc01b8a6f0afa29940218657001603044f1898d1aba230c52c87cf021601dc521803f0eb900de02186570016030401980370212278c4c688bb1016012c1e38a2480974c4414d82b8806f00cc01b804b009a561452c404b80665614532403788ea00cc0bd8037078e0f5c512800315ee0c5201bc17b08ea0f5c01b4043806611d4128817b0086012c536810914ce0f1c1eb8a2900062bdc026831514b901363c58657047d012e01982510086547c00840438086145c0158a6e808729d401a8a6c806f000cab083148067002c060817b004a002c1228033008610d402580370145012e01280330016000432b816314be04a40528fa48087195c0058163048a290490a89de806f195c44c88a90d0e2254432800103c209142ad83d7068a3fdc24685dd19ca021a019c4750cf60004aa780298076035a012c00b004311d4060804e8017002c038802100120364061800080430084033800b079e01c2010c00b00e20f64083858b2b220f1408a401f877e000a005c00b0006007c083858f007a0efc08a401f801600461eb8002801709440058011020e09340b5858d22c60f1c08a4011849a56342c893e72bce1e84371832b007a4804ae782072a0e1cbc0bd802501964254010400b801205540058035020e0044084951f2ac2010c042809902f618643418315021d00460058035020e0f44033400b80165394083400b82d60554004808d0f2a195c2ad83d100ce0934a8f8085045e03d41e3811515ee0744aff877d011215e40c981c307c21bbc021903d0e5210643318665021e025c25880ff0846062c26a400384a2000c9338583002209440019267001600d428a857f0a320b5c00489ff13720a8c11b801e8023000c28b82bd0016004416985031546578c00f40118006145c15e80350022140c0148291001e0a743c48235003d00a60018517057a002c00f91952bc604dc5f7401f800600d422b400b8016145c001400b8236000c12882bd016a00d40a686190022015400582830129004628a800280170be4001c25102f6000c058800b056a000c05a801f002200ac745829104660a8a008c0b501ce0af43c882ef018a003c03980108017000c05880b5003e002c15e802b1d160a44151878d07b201cc16995630276096c986800f2a1e0a72005c003016202d400f800b2a1e48dc14e841b1f6e004628e82a28017000c05880b5003e003ca9081608007007c014802b057a00cc026803702464dd444c88a90006002c089811b00d204ca005c003005200ac15e801f006600dc0919375113222a44498867211a09040088657012a0f8c332825d1a1e02ec05f91c523f20b0c07694810536214c1ed8bbf02a5000e014802b057a007c019803702464dd444c88a91126219c846889710fa226c12880110cae02540bb8175009a19343288795026a07540b986ed277a106c025805702260f8c33282810006343c00586110e4e1fd420f93e710ba47e40768751012640c494d40578236457491b80be806f0134019802900560af4008801f048a01bca889203112e226443e818700ca0bb44f58057140a280c33d82bd0dda04cc048803702f20432032c01f005200ac0379511112e21f402682bd0022195c03a83b71652026c5958b2d277a106c91b804d00ca08043dc8fdc813700a401582bd003e004432b83b71652544444c88a9030e026c91381dd089e02e41d282de80df0134019802900560af40088657003e544444c818700de01d41db8b290176577459540bb8176543c59340bb805208042118091035242bc0d38ad480df480c15e89eb00ae280ca87813280af091428089d2809b0134014802b057a007c019812326ea226445488970fc209040088657012a015c03781352346465408d406f82f6046c034d50f22ba02fa02bc02b057a048c114801f04820524292885703121c04b2a84cf28310136014802b057a004400f82b708a900ce014802b057a007c02b806900de115402b801f002200a4034806f0492038c01582bd009a00cc0c686570ca2426c147406f80560af4037804d848a1864026406f817a29da034c0330022195c034851d17d9015e019851d029100ce014802b057a007c02b806f012608ec01981fa80df004432b8057012a01a6014958d0b22057c999820680af007c014802b057a185c122804d82da00ce1aa964104a100a6008804d003e00a417882b7029a544444c81870206042a014c04d029a0044a0880cf0cae194400f84350b1a1054019849f082e012405c840b10862414481814d2a22480c1248899175e0384071818708c6042c08f80290f5d00ce0089411009a0534067858d003e302c02b80b90066125a02bc04d029a039c124801e8023015c28e801f009a00440a682452bc2302ca39876524062ebc50680572a1e30440b983aa802300442a681ea80af00442a6805700561d6c0e582df1ff5015e026801f029a037c02b82bd0c2e2f0a02bc01100ae013406f8b3504a2040c30d8e8b158605440748e6680af01340a680cf07d10046026801f00d2563c00880570056037c30d8b3480af004400f806905be563a008c01f00d242fc44c88a92bd6198c32e87630eca09143ca91f300220134037802b057a2634594801f009a004403482450f2a)))) (q (q (ReplayFast.packedGroup 6 0x2c41ea807306fa000c002809c802f145400680170a3a272200bc00d00da0aa42828af9150e01ccaf18b03002e02741c7802b024e000a00bc7a5001a2a1c010835506ca201c55a4015804203c2006c00d049a005c00a945480370c347d74015802a001469a876b001a008411181d121260d442e580b3091e081c26f803e802f005c00a80051a6a1db40108034802f0034126822528a900560068003049a477c13393590b96173400a8d9709e210cc02580b6801b00340bd4001800205ea009c0212a29003601d80130002430c834800d089a141400b4013a186029483481db007600340108251219a1af418280131a6a00fc3b688f7027e01540124017804207f2008c001013a10d415d80211f323ca47d685df25c61042000c0110e0a0b5400d80110002010438282d5104900061288001002e42f400e95e7009a2da4b2a80cd23bd0076008870505aa05fc1748ffa802f0944007c005014a17c42a1826500062b5471d801705920abc075400180221c1416a800f0c3200747fd82b7014a000200ec0110e0a015a00dc01b003a0d5401682512c82011a016c01d06aa006c00682c7002200b41aa804500820084128825307ee1dac8d79641217a36648618b1f1bae106c02882b700c10146058825104a6008476c8e870caa2a340418b45035e0ccc03c8e9b172202cc18d4045804210c415b802d1cfd01063828044805b00ec05580d4803b094400d82c7003a0e0c1c681b90116000c8ef8e3a803b094400d800d2c820074861804700262b4a00ec01b04a2590400690c3008e4334569401b801a0b2416380110e0a008402d8525003600749d1802d008e01f43d095e702ca38e422c81e3008200c61ea8002805b0044382805b0a4a0084163801b003a4e8c861800d059252341ae80131bae00b427e824d07ea116402086fb07b20b8453c80510862195401840418dca0cd2016c01b21860044382805b0a4a0084163801d27460034a46835d002643ac37d83d90059004e1649067015600cc0808012805b0044382805b0a4a0084163801b003a4e8c00690c3291a0d746eb863f09f614d433980b3005a137c197402d80221c141ae82c70042514c26482e114f20c0c3b880ee803b00141f8801c80370044382805b0a4a0034010827b274601a4020802d1c72006c03280668037053c008805d0c2e07ec7d680630bea006a02ec01f00ea036c1e8806a805b0b743828a1902220604094925f0c2e27e4016404180b601a400887050a4a008413d93a305ba010450c900f0302079402e916b29c6162c004404180221c1402d852504f601a40d2814f001a0b1c0d68ad30542010427284e3099a1374264818302b200fa034c0110e0a09ec02382ad00ca019c02690ab2caa1b940a5406784ae53aa032cf510349016e02d825080bb09ec010910880b70b2416390bd07e60fc400285f10a86000c0ae8e3a803b008425083988037014c32a80dc802700842e58263061d004602e8011041600142f8854304a2000c13282670f6626a471d4011a186008402e82510f4a0fdc10d96111586054400881db00660724009936f067a00fa009c05d26be00460088be500b9004656a8011001a017412881511bae00843d283f70436584410c8ac31d16353418e8725072e13d437a801d0026006c032805b06420ec4047405b80ba09440a88011001a2b4c008805d04a205440068e8b158600ac033805b207d019e006828480b7065c127800b07b2016a032c00304da0bfc71d406180f6396a01fc2c1007d017602e821700ba082c00890c30a8600142f882550005017e1ea823880bb028402bc2d500420156006809e802b00cc3be4011802a00ac06f825100220124023404d88ea06cc027401585aa005406f804700230014008401585aa003401082510142027c05280050be22b54132801504dd011e006817f086205fc007825101fa01345b780472a222264454868715860ba2026d0bd04a1012e134813d04d20c6473740298c3209fa010c1cf004200348619067014a41a435e825102f6172416682cb0052093412c825307ea07041a08287009640d407d850502b6298a025c2510052093406c90c30042125201bc0a113d22e7c3f48b908053003483385c902f6094435e90690076076c8618021005200dc02581f50345012e16582cd0ce6050402e805f03121ecc22689f6806f05ec16582cd20ce172435e90cd0076076c59d81c31ab60a1c25a81ba8053125406b80d901525732010c029218609440bd82cd059600dc056849303b600ec833820d0042172c126806104f101260e581f68087147400f403f8376000a014c029006d00f60019195052d00a60568028806f23b456a4021841a5734128400980420022019c1db20ce00ec86685c915ee00cc0e081a5034e068c14383b3014e1dd401ac2d102f500ce052803b2bfe34d43b4858d033d00be163817a804b012401282b31dce00bc0ff402584423ffa011ca95160a480c13f401f8042002401282930b1a007c13b83d1051a09dc1eb80230692000a00fc02100120094149858d003d00961e7828d07b200d413b4021804200cc13b80250b1e007e01e82cf29ca007a01ac3d5078a000c0b382ce8067002c0108033054e091406080a30ab619640f8889501ca039c43282c5036a0aaa019c021006a09dc01983d9052500ceac282508043) (ReplayFast.packedGroup 4 0x334006802b039a00b2003c031004a1e84006800302f6004c0034031804a1b948ef40078eb61d54b2a800709ba53cc1ea822a8057008437294e3000e13842658301001e0a1414582be804b005c282800d0a3a146c012802b003e0f6413e8081051205cc64e80b08057009400b800d0a3a071428d85a70a0a1954af0802b07b200c44e28af115e6578c0fc4031804a005c01583d92406003400983c7152100ae006802507b20f1c03f4025802e146c006802b004a00c41e281168063005c28d800d0a3a00ac0129203017a0924073803100260f145db403199f6297c1db8b8a805709fc1e28274804b169c0068059161600741228013151a140457a4023951a01644e7961315e900760118058802f005c01283d9003a005c28a8021003200ac05e83d50062000c0198005009239fa015c1050056014a018c3c518de00ac6384025803a005c28a80a107b200ac5cf401d803a0f6400b401d803a010c00e851502f6141401286190a3a29840048a6f0dda03342c580032b220dcc009908f14b207cc46d4025803a145428e89e2803b005c28a8505001a0f6400e8025015e2e7c05e8031005b0034066804e804b1e3c07b861906fa00940798053255e051400186e525e60f1408c402586fa18643c783d500e6578c001809d275e0e04622401d81ba)) (q (ReplayFast.packedGroup 3 0x138c26e8171057e003c89892f3003900160038033001a001427384df0be200e2002c505002e146c003803325e60a94002814309c2004416c8d85093e337c8a480088023150c002c51b000e4bcc00680050376000c1ea805f0f72047440183d7005100160068017000e00cc28d92f30a0a169c00c843500260014778801b009219b401980491c72009c0bd80111d3e104442488a700421d2c15b92331cfe00da002c0050005004e01992f300260c14011801b07e20e6401784a480470c140bd802f0592008c18c8ef080470fcc0634013854a00848a780b7000a05ec00192db07aa017c35d8022800f009400c800702f6) (q (ReplayFast.packedGroup 2 0x4bcc001814309c21344936800f00160f6401e8af70df5002e2d3800b003e271c116400f8b4e003c005801f138e27344db819b2189003e01e8af714f20df488140038a36001c002800d006600640248015001e29e457b83130005003e97983130013000c57b80c8800b005c2d380070066003400284e5099a) (ReplayFast.packedGroup 1 0x251000214740038017001a146c002800309be133cac8926d001e0f540044003800a005c28d8007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32808 : (runProg 6 (evenMask 217) (s32808,get4 s32808 0) p32808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h82 h84 h86 h88 h94 h104 h106 h108 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,Z7841,(R u1 Z3 1)⟩,⟨Z719,Z4970,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5557,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z6723,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z166,Z3722,Z166,Z166⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5064 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1934,Z5716,Z1934,Z1934⟩,⟨Z2870,Z6922,Z2870,Z2870⟩⟩,⟨⟨Z349,Z4416,Z349,Z349⟩,⟨(R Z1286 u81 81),Z5187,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2241,Z5865,Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4832,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1421,(R Z5283 u84 84),Z1421,Z1421⟩,⟨(R u106 Z2386 106),Z6336,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3261 127),(R Z7603 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3572,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z746 79),Z4991,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1789,Z5585,Z1789,Z1789⟩,⟨Z2671,Z6781,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,Z5107,Z1063,Z1063⟩,⟨Z1990,Z5752,Z1990,Z1990⟩,⟨(R u49 Z2932 49),Z6973,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4745,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u82 Z1322 82),(R Z5222 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u108 Z2286 108),Z5992,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u108 Z3116 108),(R Z7305 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4873,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u30 Z1452 30),(R Z5310 u84 84),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6465 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),(R (R Z7669 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3620,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z765 15),Z5013,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 Z1846 108),Z5623,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2738 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3830,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1153 u24 24),Z5134,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2108 u42 42),Z5781,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2988 u42 42),(R Z7007 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z455,Z4766,Z455,Z455⟩,⟨Z1375,(R Z5244 u84 84),Z1375,Z1375⟩,⟨Z2341,(R (R Z6076 u40 40) u104 104),Z2341,Z2341⟩,⟨Z3175,(R (R Z7382 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u108 Z611 108),Z4911,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u30 Z1506 30),Z5480,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u49 Z2516 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3352,(R (R Z7750 u40 40) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5043,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1900,Z5669,Z1900,Z1900⟩,⟨(R u63 Z2811 63),Z6873,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3866,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5156,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5807,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u106 Z3008 106),Z7058,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z499,Z4804,Z499,Z499⟩,⟨Z1400,(R Z5264 u84 84),Z1400,Z1400⟩,⟨Z2368,Z6236,Z2368,Z2368⟩,⟨(R u63 Z3234 63),(R Z7459 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,(R Z4932 u84 84),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5532,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,Z7795,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3525,(R Z7851 u118 118),(R u1 Z7 1)⟩,⟨(R Z723 u94 94),Z4976,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R Z6729 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z176,Z3739,Z176,Z176⟩,⟨(R Z969 u81 81),(R Z5070 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1944,Z5721,Z1944,Z1944⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6930 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z4587,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1291,Z5191,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5871,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3086,(R (R Z7154 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),Z4845,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1427,(R Z5290 u84 84),Z1427,Z1427⟩,⟨Z2390,Z6412,Z2390,Z2390⟩,⟨(R u63 Z3265 63),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z750 79),Z5000,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z5599,Z1809,Z1809⟩,⟨Z2684,(R (R Z6786 u40 40) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z225 65),Z3774,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5112,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2024 u104 104),Z5757,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6980 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4749,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u82 Z1329 82),(R Z5226 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2300,(R (R Z6004 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R Z7341 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z599,Z4892,Z599,Z599⟩,⟨Z1492,Z5422,Z1492,Z1492⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6488 u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3299 127),(R Z7683 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z785 79),Z5020,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z1859 108),Z5650,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2745 113),(R Z6846 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z277,Z3842,Z277,Z277⟩,⟨(R u88 Z1159 88),Z5138,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,Z5785,Z2135,Z2135⟩,⟨Z2992,(R Z7014 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z482 u42 42),(R Z4772 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1382,(R Z5248 u84 84),Z1382,Z1382⟩,⟨Z2345,Z6100,Z2345,Z2345⟩,⟨Z3194,(R Z7421 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),Z4917,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u30 Z1510 30),Z5517,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2525 113),Z6600,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R Z7757 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z147,Z3683,Z147,Z147⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z5050,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1912,Z5678,Z1912,Z1912⟩,⟨(R u63 Z2826 63),Z6882,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1256,Z5161,Z1256,Z1256⟩,⟨(R u106 Z2179 106),Z5811,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3013,Z7095,Z3013,Z3013⟩⟩,⟨⟨(R u106 Z503 106),Z4816,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1404,(R Z5268 u84 84),Z1404,Z1404⟩,⟨(R Z2373 u42 42),Z6260,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3248 127),(R (R Z7473 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R Z4936 u84 84),Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5540,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R Z6668 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3449,(R (R Z7802 u40 40) u104 104),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z731 15),Z4980,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u42 42),Z5576,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2652,(R (R Z6741 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R Z188 u84 84),Z3756,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z990,Z5090,Z990,Z990⟩,⟨Z1957,Z5730,Z1957,Z1957⟩,⟨(R u88 Z2903 88),Z6943,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4736,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1298,(R Z5212 u84 84),Z1298,Z1298⟩,⟨(R u108 Z2276 108),(R (R Z5926 u40 40) u104 104),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z3096 u44 44),Z7160,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z568,Z4856,Z568,Z568⟩,⟨Z1436,(R Z5302 u84 84),Z1436,Z1436⟩,⟨Z2394,Z6428,Z2394,Z2394⟩,⟨(R u63 Z3270 63),Z7622,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z754 79),Z5004,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1815,Z5607,Z1815,Z1815⟩,⟨(R Z2696 u84 84),(R (R Z6811 u40 40) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 (R u22 Z1084 22) 30),Z5117,(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨Z2029,Z5762,Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4754,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,(R Z5232 u84 84),Z1341,Z1341⟩,⟨Z2319,Z6028,Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z7359,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z603,Z4900,Z603,Z603⟩,⟨(R Z1496 u94 94),Z5441,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6542 u40 40) u104 104),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3318,Z7733,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z789 79),Z5025,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1873,Z5655,Z1873,Z1873⟩,⟨(R u22 Z2766 22),Z6855,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z288,Z3849,Z288,Z288⟩,⟨Z1181,Z5145,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5790,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2998,(R (R (R Z7020 u40 40) u104 104) u118 118),Z2998,Z2998⟩⟩,⟨⟨Z486,(R Z4776 u84 84),Z486,Z486⟩,⟨Z1392,(R Z5255 u84 84),Z1392,Z1392⟩,⟨Z2351,Z6124,Z2351,Z2351⟩,⟨Z3198,Z7444,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z647 79),(R Z4922 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u30 (R u22 Z1515 22) 30),Z5521,(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u113 Z2530 113),(R Z6624 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,Z7765,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z154,Z3701,Z154,Z154⟩,⟨Z922,Z5054,Z922,Z922⟩,⟨Z1922,Z5704,Z1922,Z1922⟩,⟨(R u127 Z2841 127),Z6889,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3886,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1264,Z5166,Z1264,Z1264⟩,⟨(R u106 Z2187 106),Z5815,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3030 63),(R (R Z7111 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4821,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1408,(R Z5274 u84 84),Z1408,Z1408⟩,⟨Z2377,Z6272,Z2377,Z2377⟩,⟨(R u127 Z3252 127),Z7487,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,Z4957,Z702,Z702⟩,⟨(R u88 Z1649 88),Z5547,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2594,(R Z6712 u118 118),Z2594,Z2594⟩,⟨Z3464,(R (R (R Z7821 u40 40) u104 104) u118 118),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z742 79),Z4987,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1761,Z5581,Z1761,Z1761⟩,⟨Z2665,Z6764,Z2665,Z2665⟩⟩,⟨⟨(R Z192 u84 84),Z3761,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z996 u18 18) u24 24),Z5103,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5748,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z393 88),Z4740,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u30 Z1307 30),(R Z5218 u84 84),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5968,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3111 108),Z7297,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z586,Z4865,Z586,Z586⟩,⟨(R Z1444 u84 84),(R Z5306 u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6448,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7650 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z761 15),Z5009,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1822,Z5615,Z1822,Z1822⟩,⟨Z2700,(R (R Z6822 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨Z247,Z3826,Z247,Z247⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),Z5126,(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨Z2102,Z5776,Z2102,Z2102⟩,⟨Z2965,Z7000,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4758,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R Z5237 u84 84),Z1366,Z1366⟩,⟨Z2331,Z6056,Z2331,Z2331⟩,⟨(R u127 Z3163 127),(R (R Z7370 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4907,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u30 (R u22 Z1502 22) 30),Z5464,(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u49 Z2509 49),(R Z6564 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R (R Z7741 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z794 79),Z5032,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1894,Z5662,Z1894,Z1894⟩,⟨(R u22 Z2773 22),(R (R Z6866 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R Z297 u86 86),Z3861,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u88 Z1228 88),Z5152,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2171 106),Z5794,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3004,(R Z7034 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u106 Z492 106),(R Z4782 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1396,(R Z5259 u84 84),Z1396,Z1396⟩,⟨Z2358,(R (R Z6144 u40 40) u104 104),Z2358,Z2358⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7451 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4926 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u30 (R u22 Z1520 22) 30),Z5528,(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨Z2541,(R (R Z6639 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3417,(R (R Z7779 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z943,(R Z5060 u84 84),Z943,Z943⟩,⟨Z1930,Z5708,Z1930,Z1930⟩,⟨(R u127 Z2850 127),Z6898,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4153,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,Z5179,Z1273,Z1273⟩,⟨(R Z2214 u44 44),Z5834,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4825,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1412,(R Z5279 u84 84),Z1412,Z1412⟩,⟨(R u106 Z2381 106),Z6304,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3256 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z710,Z4966,Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5551,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6718,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3503,(R (R Z7829 u40 40) u104 104),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3514,(R Z7842 u118 118),(R u1 Z4 1)⟩,⟨(R Z720 u94 94),Z4971,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5558,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z167,Z3724,Z167,Z167⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5065 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1941,Z5717,Z1941,Z1941⟩,⟨(R Z2880 u40 40),Z6923,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z353,Z4417,Z353,Z353⟩,⟨(R Z1287 u81 81),Z5188,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5868,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3068,Z7148,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),Z4836,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1423,(R Z5284 u84 84),Z1423,Z1423⟩,⟨(R u106 Z2387 106),(R Z6344 u118 118),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3262 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨(R u79 Z747 79),Z4993,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1796,Z5586,Z1796,Z1796⟩,⟨Z2678,Z6783,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z206 1),Z3769,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1064,Z5109,Z1064,Z1064⟩,⟨(R Z2001 u40 40),Z5753,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2935,(R (R Z6975 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z411 1),Z4746,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u82 Z1323 82),(R Z5223 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u108 Z2288 108),Z5996,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u108 Z3117 108),(R (R Z7325 u40 40) u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z591 u44 44),Z4874,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1473,(R Z5311 u84 84),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6468 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),(R (R Z7670 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨(R u15 Z766 15),Z5017,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 Z1852 108),Z5624,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2739 113),Z6842,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3831,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1154 u24 24),Z5135,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2110 106),Z5782,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2989 u42 42),Z7008,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z459,Z4767,Z459,Z459⟩,⟨Z1376,(R Z5245 u84 84),Z1376,Z1376⟩,⟨Z2342,Z6080,Z2342,Z2342⟩,⟨Z3177,(R Z7395 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z612,Z4912,Z612,Z612⟩,⟨(R u30 Z1507 30),Z5510,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2517 49),Z6580,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3355,(R (R Z7751 u40 40) u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z139,Z3670,Z139,Z139⟩,⟨(R u82 Z910 82),Z5046,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1901,Z5671,Z1901,Z1901⟩,⟨(R u63 Z2814 63),(R Z6879 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3868,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1235,Z5157,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5808,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3009,(R (R Z7061 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u106 Z500 106),Z4812,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1401,(R Z5265 u84 84),Z1401,Z1401⟩,⟨(R Z2369 u42 42),Z6244,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3238 63),(R (R Z7461 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4933 u84 84),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5533,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3436,(R (R Z7799 u40 40) u104 104),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3528,(R Z7852 u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z727 15),Z4977,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1733 u42 42),Z5565,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2635 113),Z6730,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z178,Z3742,Z178,Z178⟩,⟨Z978,(R Z5071 u84 84),Z978,Z978⟩,⟨(R Z1948 u40 40),Z5722,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6936,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4617,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1292,Z5192,Z1292,Z1292⟩,⟨(R u108 Z2273 108),Z5872,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3092 u44 44),(R (R Z7155 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z562,Z4848,Z562,Z562⟩,⟨Z1430,(R Z5291 u84 84),Z1430,Z1430⟩,⟨(R u106 Z2391 106),Z6416,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3266 63),(R (R Z7617 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z751 79),Z5001,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1812,Z5604,Z1812,Z1812⟩,⟨Z2685,Z6789,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z226 65),Z3793,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5113,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2025 u104 104),Z5758,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),Z6981,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4750,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1330,(R Z5227 u84 84),Z1330,Z1330⟩,⟨Z2301,Z6008,Z2301,Z2301⟩,⟨(R u63 Z3128 63),Z7354,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4893,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1493,Z5427,Z1493,Z1493⟩,⟨(R (R Z2476 u40 40) u44 44),Z6492,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3300 127),Z7684,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z786 79),Z5021,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z1864 108),Z5652,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2750 u118 118),Z6847,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z282,Z3843,Z282,Z282⟩,⟨(R u88 Z1161 88),Z5139,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5786,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u106 Z2994 106),(R (R Z7016 u40 40) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4773 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1388,(R Z5249 u84 84),Z1388,Z1388⟩,⟨Z2347,Z6108,Z2347,Z2347⟩,⟨(R u30 Z3195 30),Z7424,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨Z643,Z4918,Z643,Z643⟩,⟨(R u30 (R u22 Z1511 22) 30),Z5518,(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u113 Z2526 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,Z7758,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z150,Z3684,Z150,Z150⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5051,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1918,Z5679,Z1918,Z1918⟩,⟨(R u127 Z2834 127),(R Z6883 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3881,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1259,Z5162,Z1259,Z1259⟩,⟨(R u106 Z2180 106),Z5812,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3018,Z7097,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z504 106),Z4817,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1405,(R Z5269 u84 84),Z1405,Z1405⟩,⟨(R Z2374 u42 42),Z6264,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3249 127),Z7478,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u30 Z690 30),Z4952,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5541,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6672,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3452,(R Z7813 u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z732 15),Z4981,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u42 42),Z5577,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2656,Z6744,Z2656,Z2656⟩⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,⟨(R (R Z991 u18 18) u24 24),Z5093,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1959,Z5731,Z1959,Z1959⟩,⟨(R (R Z2906 u104 104) u118 118),Z6945,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u88 Z382 88),Z4737,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u30 Z1300 30),(R Z5213 u84 84),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u108 Z2278 108),(R Z5946 u118 118),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3097 u44 44),Z7167,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z576,Z4857,Z576,Z576⟩,⟨Z1439,(R Z5303 u84 84),Z1439,Z1439⟩,⟨Z2398,Z6436,Z2398,Z2398⟩,⟨(R u63 Z3271 63),(R Z7628 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3604,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z757 79),Z5006,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z5608,Z1817,Z1817⟩,⟨(R Z2697 u84 84),Z6812,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3800,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 (R u22 Z1085 22) 30),Z5118,(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨Z2083,Z5765,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6997,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4755,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5233 u84 84),Z1343,Z1343⟩,⟨Z2326,Z6032,Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z7360 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4902,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1497 u94 94),Z5445,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u108 Z2492 108),(R (R Z6543 u40 40) u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3320,(R (R Z7734 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z790 79),Z5026,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1880,Z5659,Z1880,Z1880⟩,⟨Z2767,(R (R Z6856 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨Z291,Z3854,Z291,Z291⟩,⟨(R u88 Z1216 88),Z5146,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2167 106),Z5791,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3001 106),(R (R Z7021 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z488,(R Z4779 u84 84),Z488,Z488⟩,⟨Z1393,(R Z5256 u84 84),Z1393,Z1393⟩,⟨Z2352,Z6132,Z2352,Z2352⟩,⟨(R Z3224 u118 118),Z7445,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4923 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u30 Z1516 30),Z5522,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2531 113),Z6628,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3410,(R Z7766 u118 118),Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z158,Z3703,Z158,Z158⟩,⟨Z938,Z5055,Z938,Z938⟩,⟨Z1923,Z5705,Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6891,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3993,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1265,Z5170,Z1265,Z1265⟩,⟨Z2189,Z5816,Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z7114,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4822,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1409,(R Z5275 u84 84),Z1409,Z1409⟩,⟨Z2378,Z6280,Z2378,Z2378⟩,⟨(R u127 Z3253 127),(R Z7488 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4963,Z704,Z704⟩,⟨(R u88 Z1650 88),Z5548,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2595 49),Z6713,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R (R Z7822 u40 40) u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z743 79),Z4988,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z5582,Z1765,Z1765⟩,⟨Z2666,Z6769,Z2666,Z2666⟩⟩,⟨⟨(R Z193 u84 84),Z3762,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1023,Z5104,Z1023,Z1023⟩,⟨(R (R Z1974 u104 104) u118 118),Z5749,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2921 49),Z6968,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z396 88),Z4741,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u82 Z1316 82),(R Z5219 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5972,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3113 108),Z7298,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4866,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1445 u84 84),(R Z5307 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6456,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z7653 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3617,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z762 15),Z5010,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R Z6827 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u22 Z250 22),Z3827,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1129,Z5127,Z1129,Z1129⟩,⟨(R Z2104 u42 42),Z5778,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2978,Z7001,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),Z4759,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R Z5238 u84 84),Z1369,Z1369⟩,⟨Z2338,Z6064,Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R (R Z7377 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z608,Z4908,Z608,Z608⟩,⟨(R u30 Z1503 30),Z5470,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2511 49),Z6568,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,Z7744,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z810,Z5033,Z810,Z810⟩,⟨Z1896,Z5663,Z1896,Z1896⟩,⟨Z2774,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2774,Z2774⟩⟩,⟨⟨(R Z298 u86 86),Z3862,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5153,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2172 106),Z5795,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3005 106),Z7035,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z496,(R Z4783 u84 84),Z496,Z496⟩,⟨Z1397,(R Z5260 u84 84),Z1397,Z1397⟩,⟨Z2362,Z6148,Z2362,Z2362⟩,⟨(R (R Z3228 u94 94) u118 118),Z7452,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4927 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u30 Z1523 30),Z5529,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u49 Z2542 49),(R (R Z6640 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z162,Z3718,Z162,Z162⟩,⟨Z960,(R Z5061 u84 84),Z960,Z960⟩,⟨Z1931,Z5713,Z1931,Z1931⟩,⟨(R u127 Z2852 127),Z6917,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4155,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1282 u81 81),Z5180,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u108 Z2217 108),Z5837,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3056 127),Z7133,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4826,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1413,(R Z5280 u84 84),Z1413,Z1413⟩,⟨Z2383,Z6312,Z2383,Z2383⟩,⟨(R u127 Z3257 127),Z7594,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z712,Z4967,Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5554,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6719,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R (R (R Z7830 u40 40) u104 104) u118 118),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3515,(R Z7849 u118 118),(R u1 Z5 1)⟩,⟨(R Z721 u94 94),Z4973,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5562,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6727,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z172,Z3733,Z172,Z172⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5068 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1942,Z5719,Z1942,Z1942⟩,⟨(R Z2881 u24 24),(R (R Z6925 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z364,Z4419,Z364,Z364⟩,⟨Z1288,Z5189,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5869,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3071,Z7149,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4837,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1424,(R Z5288 u84 84),Z1424,Z1424⟩,⟨Z2388,Z6348,Z2388,Z2388⟩,⟨(R u127 Z3263 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z748 79),Z4998,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,Z5589,Z1797,Z1797⟩,⟨Z2679,Z6784,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z213 1),Z3771,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1065,Z5110,Z1065,Z1065⟩,⟨(R Z2002 u40 40),Z5755,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),Z6978,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4747,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,(R Z5224 u84 84),Z1324,Z1324⟩,⟨(R u108 Z2293 108),Z6000,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3119,(R Z7330 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z594,Z4875,Z594,Z594⟩,⟨Z1490,(R Z5312 u84 84),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6472,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u15 Z767 15),Z5018,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z1853 108),Z5639,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2743 113),Z6844,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z269,Z3832,Z269,Z269⟩,⟨(R u88 Z1156 88),Z5136,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2115 106),Z5783,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2990 u42 42),(R (R Z7009 u40 40) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z471,(R Z4770 u84 84),Z471,Z471⟩,⟨Z1377,(R Z5246 u84 84),Z1377,Z1377⟩,⟨Z2343,Z6088,Z2343,Z2343⟩,⟨(R u30 Z3184 30),(R Z7397 u118 118),(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨Z618,Z4913,Z618,Z618⟩,⟨(R u30 (R u22 Z1508 22) 30),Z5511,(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u49 Z2518 49),Z6588,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3672,Z141,Z141⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),Z5047,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1906,Z5675,Z1906,Z1906⟩,⟨(R u63 Z2815 63),Z6880,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1236,Z5159,Z1236,Z1236⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5809,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u106 Z3010 106),(R Z7066 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z501 106),Z4813,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1402,(R Z5266 u84 84),Z1402,Z1402⟩,⟨(R Z2370 u42 42),Z6248,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3241 63),(R (R Z7471 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u30 Z683 30),(R Z4934 u84 84),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5538,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,(R (R Z7800 u40 40) u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3536,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z728 15),Z4978,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1734 u42 42),Z5573,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2636 113),Z6735,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z180,Z3745,Z180,Z180⟩,⟨Z979,(R Z5072 u84 84),Z979,Z979⟩,⟨(R Z1950 u40 40),Z5723,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6939 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4733,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u30 Z1294 30),(R Z5209 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u108 Z2274 108),Z5890,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3094 u44 44),(R (R (R Z7156 u40 40) u104 104) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z565,Z4850,Z565,Z565⟩,⟨Z1432,(R Z5300 u84 84),Z1432,Z1432⟩,⟨(R u106 Z2392 106),Z6420,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3267 63),Z7620,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3587,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z752 79),Z5002,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,Z5605,Z1813,Z1813⟩,⟨Z2687,Z6790,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5114,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2027 u104 104),Z5759,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),Z6992,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z429,(R Z4751 u84 84),Z429,Z429⟩,⟨(R u82 Z1334 82),(R Z5229 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2302,(R Z6024 u118 118),Z2302,Z2302⟩,⟨(R u63 Z3140 63),(R (R Z7355 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4898,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1494 u94 94),Z5429,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2477 u44 44),Z6536,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3316,(R Z7685 u118 118),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u79 Z787 79),Z5023,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1867 u104 104),Z5653,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u22 Z2757 22),(R (R Z6849 u40 40) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z284,Z3847,Z284,Z284⟩,⟨(R u88 Z1162 88),Z5140,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5787,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2995,(R (R Z7018 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R Z484 u42 42),(R Z4774 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1389,(R Z5250 u84 84),Z1389,Z1389⟩,⟨Z2348,Z6112,Z2348,Z2348⟩,⟨(R u30 Z3196 30),(R (R Z7427 u40 40) u104 104),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z645 79),Z4919,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u30 Z1512 30),Z5519,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u113 Z2527 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,Z7763,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z152,Z3686,Z152,Z152⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5052,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1919,Z5701,Z1919,Z1919⟩,⟨(R u127 Z2837 127),Z6885,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,Z5163,Z1260,Z1260⟩,⟨(R u106 Z2181 106),Z5813,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3024 63),(R (R Z7100 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z506,Z4818,Z506,Z506⟩,⟨Z1406,(R Z5272 u84 84),Z1406,Z1406⟩,⟨(R u106 Z2375 106),(R (R Z6266 u40 40) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3250 127),Z7485,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u30 Z691 30),Z4953,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1606,Z5542,Z1606,Z1606⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6696 u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3460,(R Z7817 u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z735 15),Z4982,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1749 106),Z5579,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2662,Z6745,Z2662,Z2662⟩⟩,⟨⟨(R Z190 u84 84),Z3759,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z992 u18 18) u24 24),Z5101,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5746,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2912,Z6961,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z385 88),Z4738,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u30 Z1301 30),(R Z5214 u84 84),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5956,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u108 Z3105 108),(R Z7168 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z577,Z4858,Z577,Z577⟩,⟨(R Z1441 u84 84),(R Z5304 u84 84),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2401,(R Z6443 u118 118),Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7630 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3613,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z759 15),Z5007,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,Z5613,Z1818,Z1818⟩,⟨(R Z2698 u84 84),(R Z6816 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3813,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1086 22),Z5123,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2095,Z5766,Z2095,Z2095⟩,⟨(R u113 Z2958 113),Z6998,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4756,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,(R Z5234 u84 84),Z1363,Z1363⟩,⟨Z2329,Z6040,Z2329,Z2329⟩,⟨(R u127 Z3154 127),Z7361,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z605,Z4903,Z605,Z605⟩,⟨Z1499,Z5452,Z1499,Z1499⟩,⟨(R u108 Z2493 108),(R (R Z6544 u40 40) u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3323,(R Z7739 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z792 79),Z5027,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1892,Z5660,Z1892,Z1892⟩,⟨(R u22 Z2768 22),(R Z6861 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z294 u86 86),Z3858,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1217 88),Z5147,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2168 106),Z5792,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3002,Z7031,Z3002,Z3002⟩⟩,⟨⟨(R u106 Z489 106),(R Z4780 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1394,(R Z5257 u84 84),Z1394,Z1394⟩,⟨Z2356,Z6136,Z2356,Z2356⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7446 u40 40) u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4924 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u30 (R u22 Z1517 22) 30),Z5523,(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u113 Z2534 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z7767,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z159,Z3704,Z159,Z159⟩,⟨Z940,Z5056,Z940,Z940⟩,⟨Z1924,Z5706,Z1924,Z1924⟩,⟨(R u127 Z2847 127),Z6892,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3995,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1267,Z5171,Z1267,Z1267⟩,⟨Z2204,Z5824,Z2204,Z2204⟩,⟨(R u127 Z3045 127),Z7117,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4823,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1410,(R Z5276 u84 84),Z1410,Z1410⟩,⟨(R u106 Z2379 106),(R Z6288 u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3254 127),(R (R Z7571 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z706,Z4964,Z706,Z706⟩,⟨(R u88 Z1652 88),Z5549,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2596 49),Z6715,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,(R (R Z7827 u40 40) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z744 79),Z4989,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,Z5583,Z1770,Z1770⟩,⟨Z2667,(R (R Z6772 u40 40) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z194,Z3763,Z194,Z194⟩,⟨(R u22 Z1025 22),Z5105,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1975 u118 118),Z5750,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2926 49),(R Z6969 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4742,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1317,(R Z5220 u84 84),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5980,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3114 108),(R (R Z7300 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4867,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1446 u84 84),(R Z5308 u84 84),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6460,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7660 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z763 15),Z5011,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1834,Z5619,Z1834,Z1834⟩,⟨(R u49 Z2707 49),Z6839,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3828,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1150 u24 24),Z5128,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2105 u42 42),Z5779,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2986 u42 42),(R (R Z7002 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z4764,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R Z5239 u84 84),Z1370,Z1370⟩,⟨Z2339,Z6068,Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4909,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u30 Z1504 30),Z5471,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2514 49),Z6572,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,(R Z7746 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5034,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,Z5664,Z1897,Z1897⟩,⟨Z2806,(R (R Z6868 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z299 u86 86),Z3863,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5154,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5802,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3006,(R Z7036 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z497,Z4799,Z497,Z497⟩,⟨Z1398,(R Z5262 u84 84),Z1398,Z1398⟩,⟨Z2363,(R Z6164 u118 118),Z2363,Z2363⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7454 u40 40) u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4928 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5530,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z6643 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R (R Z7781 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z164,Z3719,Z164,Z164⟩,⟨Z961,(R Z5062 u84 84),Z961,Z961⟩,⟨Z1932,Z5714,Z1932,Z1932⟩,⟨Z2855,Z6919,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),(R Z4245 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1283 u81 81),Z5183,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u108 Z2223 108),Z5856,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3057 127),Z7134,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4827,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1414,(R Z5281 u84 84),Z1414,Z1414⟩,⟨Z2384,Z6316,Z2384,Z2384⟩,⟨(R u127 Z3258 127),(R Z7595 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,Z4968,Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5555,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z6721,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3506,(R (R Z7831 u40 40) u104 104),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,Z7850,(R u1 Z6 1)⟩,⟨(R Z722 u94 94),Z4975,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5563,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6728,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z174,Z3735,Z174,Z174⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5069 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1943,Z5720,Z1943,Z1943⟩,⟨(R (R Z2882 u24 24) u40 40),Z6929,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z4585,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u30 Z1289 30),Z5190,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5870,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3082,(R Z7150 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z556 79),Z4838,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1426,(R Z5289 u84 84),Z1426,Z1426⟩,⟨Z2389,Z6404,Z2389,Z2389⟩,⟨Z3264,(R (R Z7615 u40 40) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z749 79),Z4999,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1798,Z5598,Z1798,Z1798⟩,⟨Z2681,Z6785,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5111,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2015,Z5756,Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z6979,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4748,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u82 Z1328 82),(R Z5225 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2295,(R (R Z6003 u40 40) u104 104),Z2295,Z2295⟩,⟨Z3124,(R (R Z7336 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u108 Z595 108),Z4890,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1491,Z5421,Z1491,Z1491⟩,⟨Z2454,Z6480,Z2454,Z2454⟩,⟨(R u127 Z3298 127),(R (R Z7672 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u15 Z768 15),Z5019,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 Z1858 108),Z5648,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2744 113),Z6845,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z275,Z3837,Z275,Z275⟩,⟨(R u88 Z1158 88),Z5137,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2116 106),Z5784,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2991 u42 42),Z7012,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4771 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1381,(R Z5247 u84 84),Z1381,Z1381⟩,⟨Z2344,(R Z6096 u118 118),Z2344,Z2344⟩,⟨Z3189,(R (R Z7416 u40 40) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z622 15),Z4916,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u30 (R u22 Z1509 22) 30),Z5512,(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u49 Z2524 49),(R Z6596 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R (R Z7753 u40 40) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z146,Z3680,Z146,Z146⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z5049,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1911,Z5677,Z1911,Z1911⟩,⟨(R u63 Z2821 63),(R Z6881 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1254,Z5160,Z1254,Z1254⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5810,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z3011 106),(R (R Z7075 u40 40) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z502,Z4814,Z502,Z502⟩,⟨Z1403,(R Z5267 u84 84),Z1403,Z1403⟩,⟨Z2372,Z6256,Z2372,Z2372⟩,⟨(R u63 Z3247 63),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4935 u84 84),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5539,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3439,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3539,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u15 Z729 15),Z4979,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1735,Z5574,Z1735,Z1735⟩,⟨Z2647,Z6738,Z2647,Z2647⟩⟩,⟨⟨Z185,Z3746,Z185,Z185⟩,⟨Z980,Z5088,Z980,Z980⟩,⟨Z1955,Z5724,Z1955,Z1955⟩,⟨(R u88 Z2892 88),Z6942,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4734 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u30 Z1295 30),(R Z5210 u84 84),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u108 Z2275 108),Z5918,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3095 u44 44),(R (R Z7157 u40 40) u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z567,Z4855,Z567,Z567⟩,⟨Z1433,(R Z5301 u84 84),Z1433,Z1433⟩,⟨(R u106 Z2393 106),(R (R Z6424 u40 40) u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3269 63),(R Z7621 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z753 79),Z5003,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1814,Z5606,Z1814,Z1814⟩,⟨(R Z2695 u84 84),(R Z6791 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3797,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1075 u81 81),Z5116,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2028 u104 104),Z5760,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),Z6993,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4753,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1337 u94 94),(R Z5231 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2318,Z6026,Z2318,Z2318⟩,⟨(R u127 Z3151 127),Z7358,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z602,Z4899,Z602,Z602⟩,⟨(R Z1495 u94 94),Z5430,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2478 u40 40),Z6540,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3317,(R Z7687 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z788 79),Z5024,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨(R u22 Z2763 22),(R Z6854 u118 118),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨Z286,Z3848,Z286,Z286⟩,⟨Z1171,Z5144,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5788,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z2997 106),(R (R Z7019 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4775 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1390,(R Z5254 u84 84),Z1390,Z1390⟩,⟨Z2350,Z6120,Z2350,Z2350⟩,⟨(R u30 Z3197 30),(R Z7432 u118 118),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z646 79),Z4920,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u30 (R u22 Z1514 22) 30),Z5520,(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R u113 Z2528 113),Z6608,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z7764 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z153,Z3697,Z153,Z153⟩,⟨Z917,Z5053,Z917,Z917⟩,⟨Z1920,Z5703,Z1920,Z1920⟩,⟨(R u127 Z2840 127),Z6888,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3885,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1262,Z5164,Z1262,Z1262⟩,⟨(R u106 Z2182 106),Z5814,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3025 63),Z7104,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4820,Z512,Z512⟩,⟨Z1407,(R Z5273 u84 84),Z1407,Z1407⟩,⟨Z2376,(R (R Z6268 u40 40) u104 104),Z2376,Z2376⟩,⟨(R u127 Z3251 127),(R Z7486 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,Z4955,Z693,Z693⟩,⟨(R Z1631 u24 24),Z5545,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6700,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3463,(R (R Z7820 u40 40) u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z741 15),Z4983,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1756 106),Z5580,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2664,(R Z6746 u118 118),Z2664,Z2664⟩⟩,⟨⟨(R Z191 u84 84),Z3760,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z995 u24 24),Z5102,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1972 u104 104),Z5747,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2917 49),Z6962,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 Z391 88),Z4739,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1304,(R Z5216 u84 84),Z1304,Z1304⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5960,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3106,(R Z7170 u118 118),Z3106,Z3106⟩⟩,⟨⟨Z579,Z4859,Z579,Z579⟩,⟨(R Z1442 u84 84),(R Z5305 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6444 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7645 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z760 15),Z5008,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,Z5614,Z1821,Z1821⟩,⟨(R Z2699 u84 84),Z6817,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 (R u22 Z1096 22) 30),Z5125,(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨Z2096,Z5767,Z2096,Z2096⟩,⟨Z2961,(R Z6999 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),Z4757,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R Z5236 u84 84),Z1364,Z1364⟩,⟨Z2330,Z6052,Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4904 u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u30 Z1501 30),Z5453,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2504 u104 104),Z6548,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3324,Z7740,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z793 79),Z5028,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1893,Z5661,Z1893,Z1893⟩,⟨(R u22 Z2769 22),(R (R Z6865 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R Z296 u86 86),Z3860,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u88 Z1218 88),Z5148,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2170 106),Z5793,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3003 106),(R Z7032 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z491,(R Z4781 u84 84),Z491,Z491⟩,⟨Z1395,(R Z5258 u84 84),Z1395,Z1395⟩,⟨Z2357,(R (R Z6143 u40 40) u104 104),Z2357,Z2357⟩,⟨(R Z3226 u94 94),Z7450,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4925 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u30 (R u22 Z1518 22) 30),Z5527,(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6632 u40 40) u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3413,(R Z7768 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z160,Z3706,Z160,Z160⟩,⟨Z941,(R Z5059 u84 84),Z941,Z941⟩,⟨Z1929,Z5707,Z1929,Z1929⟩,⟨(R u127 Z2849 127),(R (R Z6894 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4121 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1268,Z5178,Z1268,Z1268⟩,⟨(R Z2212 u44 44),Z5831,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z7129,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4824,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1411,(R Z5277 u84 84),Z1411,Z1411⟩,⟨(R u106 Z2380 106),Z6292,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3255 127),Z7577,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z708,Z4965,Z708,Z708⟩,⟨(R Z1655 u94 94),Z5550,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2597 49),Z6716,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R (R (R Z7828 u40 40) u104 104) u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3561,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z745 79),Z4990,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1788,Z5584,Z1788,Z1788⟩,⟨Z2670,(R Z6777 u118 118),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1049,Z5106,Z1049,Z1049⟩,⟨(R (R Z1976 u104 104) u118 118),Z5751,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u49 Z2929 49),Z6972,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,Z4743,Z406,Z406⟩,⟨Z1318,(R Z5221 u84 84),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5984,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3115,Z7304,Z3115,Z3115⟩⟩,⟨⟨(R Z589 u44 44),Z4872,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1447,(R Z5309 u84 84),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6464,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z7667 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3619,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z764 15),Z5012,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5622,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2719 49),Z6840,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z262,Z3829,Z262,Z262⟩,⟨(R Z1151 u24 24),Z5129,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2107 u42 42),Z5780,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2987,Z7006,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z452 65),Z4765,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R Z5243 u84 84),Z1371,Z1371⟩,⟨Z2340,(R (R Z6075 u40 40) u104 104),Z2340,Z2340⟩,⟨(R u127 Z3166 127),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4910,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 (R u22 Z1505 22) 30),Z5478,(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨(R u49 Z2515 49),(R (R Z6575 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,Z7747,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5035,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1899,Z5667,Z1899,Z1899⟩,⟨(R u63 Z2808 63),(R Z6872 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5155,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5806,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z3007 106),Z7055,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z498 106),Z4801,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1399,(R Z5263 u84 84),Z1399,Z1399⟩,⟨Z2364,Z6168,Z2364,Z2364⟩,⟨(R u63 Z3233 63),Z7458,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R Z4929 u84 84),Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5531,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z6644 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,(R Z7794 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z165,Z3721,Z165,Z165⟩,⟨Z962,(R Z5063 u84 84),Z962,Z962⟩,⟨Z1933,Z5715,Z1933,Z1933⟩,⟨Z2859,Z6920,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z4387,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1285 u81 81),Z5186,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u108 Z2224 108),Z5864,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3062 127),(R Z7135 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4829,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1418,(R Z5282 u84 84),Z1418,Z1418⟩,⟨(R u106 Z2385 106),Z6328,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3260 127),(R (R Z7598 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4969,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5556,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6722,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3508,(R (R (R Z7832 u40 40) u104 104) u118 118),Z3508,Z3508⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32808 ok32808)
