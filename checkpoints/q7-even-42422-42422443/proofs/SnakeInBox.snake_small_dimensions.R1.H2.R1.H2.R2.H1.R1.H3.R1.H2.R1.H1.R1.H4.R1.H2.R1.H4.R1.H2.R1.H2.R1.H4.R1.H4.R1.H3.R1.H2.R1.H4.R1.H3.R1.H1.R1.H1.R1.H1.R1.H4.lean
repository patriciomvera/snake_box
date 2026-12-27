import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 13154222148) (lf 57349)) (node (lf 88859811120682653817520134) (lf 837755296490520604) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14765629636) (lf 9298239979323086733370) (lf 14765629636) (lf 14765629636)) (node (lf 1657395039200706664) (lf 91268592222216) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 64325524299797) (lf 8265123215508996046876) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901719) (lf 8265123241897275113548) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955257345633878072) (lf 909818389160312844) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7748434236364146507923) (lf 8053391395) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 1080976068271767592) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 9932890132) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 828753598149492774) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 810727101253877776) (lf 51131384569869) (lf 51131384569869)) (node (lf 7896134315035445444742) (lf 8043645206227906461748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 1004413780731969604) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 1098976173398622258) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3342675) (lf 134153975529546) (lf 1597575)) (node (lf 1333122668064743432) (lf 7084360458003596869660) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12470512453668972421186) (lf 8265069192104676802624) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880275) (lf 9002812823478508863496) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 65424633258023) (lf 1008901980485435432) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 1135024762164019286) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 491532) (lf 16846119099) (lf 16846119099))) (node (node (lf 188423) (lf 1135014320695902262) (lf 188423) (lf 188423)) (node (lf 1581247) (lf 1080987063388209192) (lf 1581247) (lf 1581247)) (node (lf 140752589668512) (lf 1004423674323501094) (lf 140752589668512) (lf 140752589668512)) (node (lf 3162371) (lf 945847187119161382) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 7600842263873569800208) (lf 270351) (lf 270351)) (node (lf 128106595147973) (lf 8855401024664405458996) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 1099000917913403462) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440943) (lf 882806689282687032) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 15570141288) (lf 13221666949)) (node (lf 12953444497) (lf 8264979100320919928860) (lf 12953444497) (lf 12953444497)) (node (lf 16443400341) (lf 1135012667536113728) (lf 16443400341) (lf 16443400341)) (node (lf 16980549875) (lf 74774038937608) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956871) (lf 918841536031588368) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136309) (lf 1080963973643681832) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555702301) (lf 1004403881100640264) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224719069) (lf 127550597431308) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5972860937) (lf 1080973874818842696) (lf 5972860937) (lf 5972860937)) (node (lf 614467) (lf 8265006131814288850990) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1004410480989077554) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 107758045659178) (lf 3260685) (lf 3260685))) (node (node (lf 1826967) (lf 7896026197850478526480) (lf 1826967) (lf 1826967)) (node (lf 120410416455883) (lf 7527172402059630149686) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 1826924) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506487) (lf 1044936275868319800) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 133603213615283) (lf 8265042150715703230492) (lf 133603213615283) (lf 133603213615283)) (node (lf 103366625961301253300994070) (lf 981894677983346760) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880279) (lf 945830695786921992) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662170760) (lf 98959536488483) (lf 87970662170760) (lf 87970662170760)) (node (lf 106115288719541) (lf 1008911876090232872) (lf 106115288719541) (lf 106115288719541)) (node (lf 139103053766813) (lf 122607492284428) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 120956211920916) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 119859854639194) (lf 10537361555) (lf 10537361555)) (node (lf 8412634141899923931268) (lf 981880384332185646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 122607895248952) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 990889780730888242) (lf 3424537) (lf 3424537))) (node (node (lf 12953329821) (lf 8855337954478412857360) (lf 12953329821) (lf 12953329821)) (node (lf 59928551710789) (lf 8265042167208377647162) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194343) (lf 828737101985054728) (lf 16175194343) (lf 16175194343)) (node (lf 3522881) (lf 120952453791804) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3391821) (lf 107759388000324) (lf 548869)) (node (lf 127005875298439) (lf 927827290380107804) (lf 127005875298439) (lf 127005875298439)) (node (lf 12322848423038629232654) (lf 8265042170506912530496) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1990771) (lf 828737101985300488) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 12416622771) (lf 1080949680529866780) (lf 12416622771) (lf 12416622771)) (node (lf 8120901705) (lf 1008918474770874444) (lf 8120901705) (lf 8120901705)) (node (lf 8389615675) (lf 91266713174028) (lf 8389615675) (lf 8389615675))) (node (node (lf 3557007381) (lf 878301994572759086) (lf 3557007381) (lf 3557007381)) (node (lf 68723570860061) (lf 1080977167783411752) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 122605479493652) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 7453367402570055188518) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 900799095143464976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 9298023803242437673012) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 1004418178778546244) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375401) (lf 909828284765143096) (lf 3375401) (lf 3375401)))) (node (node (node (lf 873778601320824964) (lf 3490135) (lf 1098989367538155594) (lf 873778601320824964)) (node (lf 1433647) (lf 7896017197248293535772) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 8265105220901695832128) (lf 14698602707) (lf 14698602707)) (node (lf 16309182643) (lf 828737104132898824) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797112474035109892) (lf 3408255) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101717107957927) (lf 837768490630152232) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1135026961187274842) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019261) (lf 107758045659148) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5838921751) (lf 900827140743299136) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 1135039055815114792) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 105015708942378) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 1044926380263669798) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614215221262) (lf 783705508053106704) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127556839325892) (lf 8855446060660679245876) (lf 127556839325892) (lf 127556839325892)) (node (lf 1925227) (lf 1004423676739420234) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 909828285704781880) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 120953527566424) (lf 1543577607)) (node (lf 1974417) (lf 7379562406379015110684) (lf 1974417) (lf 1974417)) (node (lf 16443285653) (lf 918844283200045128) (lf 16443285653) (lf 16443285653)) (node (lf 139104664461493) (lf 107761266884616) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 11745222791) (lf 11745222791)) (node (lf 3825655849) (lf 900822184887795752) (lf 3825655849) (lf 3825655849)) (node (lf 12839366271999406604316) (lf 122604673794056) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 140754468946140) (lf 97866467393556) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10330428900450144256008) (lf 981896882039767116) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1663171) (lf 8265042160611307880494) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 122607492595762) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 15570108458) (lf 3408145) (lf 3408145))) (node (node (lf 1318945) (lf 9297996761853464100880) (lf 1318945) (lf 1318945)) (node (lf 120410282221707) (lf 8855401025763917086774) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314408012) (lf 1004423677276291154) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3440955) (lf 1044942872669356092) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2751602697) (lf 3309933) (lf 2751602697) (lf 2751602697)) (node (lf 1089973376486105234) (lf 7600977378459460927516) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 135804116164759) (lf 9298167929425630068808) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 74774039166984) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 107215269134376) (lf 5570207763) (lf 5570207763)) (node (lf 12886417588) (lf 918844280247222312) (lf 12886417588) (lf 12886417588)) (node (lf 139103322218701) (lf 778252) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056439) (lf 990873288056700948) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 138546787582019) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 1080959576134516782) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986798631) (lf 122607895412792) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 882803389405626418) (lf 3391773) (lf 3391773))) (node (node (lf 1008911880453062800) (lf 8265060158517142978576) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59928551710733) (lf 7600977394952135344186) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 9126903816) (lf 16040911055) (lf 16040911055)) (node (lf 3227973) (lf 1044956066809086012) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3457359) (lf 120959567364166) (lf 286739)) (node (lf 126456052375686) (lf 1080949679992406044) (lf 126456052375686) (lf 126456052375686)) (node (lf 999912930287337614) (lf 7600977398250670227520) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896979) (lf 74774038790152) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 16443154611) (lf 819750793317302312) (lf 16443154611) (lf 16443154611)) (node (lf 67626206978123) (lf 8265105228598277226574) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 11945787404) (lf 16980599027) (lf 16980599027))) (node (node (lf 12147925139) (lf 95665565229102) (lf 12147925139) (lf 12147925139)) (node (lf 68723570810909) (lf 1008923970718318632) (lf 68723570810909) (lf 68723570810909)) (node (lf 12986944728738600517664) (lf 122606687060006) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8657838145) (lf 111061815083046) (lf 8657838145) (lf 8657838145))) (node (node (lf 87971467575444) (lf 1008885487810969616) (lf 87971467575444) (lf 87971467575444)) (node (lf 57730333745223) (lf 7600977391653600460852) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 1099000917779185732) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522857) (lf 990893079265771576) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 14093746258) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 7379517370382741323804) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698569875) (lf 8855419045659984740416) (lf 14698569875) (lf 14698569875)) (node (lf 68727597867109) (lf 9002839845076273135624) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973575) (lf 109964249595939) (lf 1140973575) (lf 1140973575)) (node (lf 135801968418983) (lf 1008905279020367912) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 1135039055815180400) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 720908) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 1008913531800387648) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 810743598491795502) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892581) (lf 1826858) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 882806686598234154) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 7896017190651223769104) (lf 1564833) (lf 1564833)) (node (lf 127556839325832) (lf 1135006070466347060) (lf 127556839325832) (lf 127556839325832)) (node (lf 7315742763) (lf 1564760) (lf 7315742763) (lf 7315742763)) (node (lf 3326259) (lf 120958627840056) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 4765048839) (lf 4765048839)) (node (lf 30240126951443) (lf 8043645193033766928412) (lf 30240126951443) (lf 30240126951443)) (node (lf 134154513055892) (lf 927851482454802504) (lf 134154513055892) (lf 134154513055892)) (node (lf 2023543) (lf 891787498916200456) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 918841536836894748) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543157) (lf 1080966172666970152) (lf 4362543157) (lf 4362543157)) (node (lf 123709890977997) (lf 14966390792) (lf 123709890977997) (lf 123709890977997)) (node (lf 1056887) (lf 101165002326036) (lf 1056887) (lf 1056887))) (node (node (lf 10330573028833030750216) (lf 1135019269370642508) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 11953832472922519257092) (lf 8855355985369596788782) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443580645) (lf 105015708975160) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 7248478250) (lf 3522833) (lf 3522833))) (node (node (lf 6509830173) (lf 7896071233846752313360) (lf 6509830173) (lf 6509830173)) (node (lf 129206509461643) (lf 7379562422871689527354) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211051) (lf 14966161496) (lf 7584211051) (lf 7584211051)) (node (lf 3277117) (lf 990900775847247932) (lf 3277117) (lf 3277117)))) (node (node (node (lf 79791760605864921497911300) (lf 3375473) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638579221) (lf 8855355975473992138780) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 7896134317226884448332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077753) (lf 1044909887589253128) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 112155286634531) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 1008916274136809512) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832738461) (lf 1004393986301149204) (lf 14832738461) (lf 14832738461)) (node (lf 2023663) (lf 990873289130475540) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 6862891436130552741904) (lf 14698373275) (lf 14698373275)) (node (lf 118211393167559) (lf 7379535397975390371892) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257863) (lf 122609103093820) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 9002920932959310135346) (lf 3522845) (lf 3522845))) (node (node (lf 1482885) (lf 8265105194513416765456) (lf 1482885) (lf 1482885)) (node (lf 59929625468941) (lf 918836586618650682) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974385) (lf 74774038544392) (lf 1974385) (lf 1974385)) (node (lf 3162439) (lf 1099005860212703292) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 108858899628102) (lf 1204357)) (node (lf 57728185999369) (lf 7527055294175667142684) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728595) (lf 8855355995265201438784) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 97865662087176) (lf 16577896691) (lf 16577896691))) (node (node (lf 42332338626571) (lf 3219847) (lf 42332338626571) (lf 42332338626571)) (node (lf 16443154581) (lf 918829986595848232) (lf 16443154581) (lf 16443154581)) (node (lf 121510733439179) (lf 981902374564741206) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 12348489740) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925125) (lf 918841538581725238) (lf 12147925125) (lf 12147925125)) (node (lf 532543) (lf 1008926169741606952) (lf 532543) (lf 532543)) (node (lf 140752589668572) (lf 12819152934) (lf 140752589668572) (lf 140752589668572)) (node (lf 17248952545) (lf 11140792358) (lf 17248952545) (lf 17248952545))) (node (node (lf 120956816408724) (lf 6641611572038928285712) (lf 120956816408724) (lf 120956816408724)) (node (lf 48933166948361) (lf 918833288083767348) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404873) (lf 1004418178912763974) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260715) (lf 7453367412465659838520) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 16375513176) (lf 10000343173)) (node (lf 1071961176664227982) (lf 819740902141902876) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482323) (lf 1008911877701107776) (lf 16443482323) (lf 16443482323)) (node (lf 13724936103172250681396) (lf 945830694041911304) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3154239495) (lf 878307490117713936) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651826838) (lf 837769590141796392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 1004384089891045384) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658288700) (lf 16375513100) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5972877333) (lf 107215269593152) (lf 5972877333) (lf 5972877333)) (node (lf 1153027620231119008) (lf 7600896323561772761134) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 14966161450) (lf 1925351) (lf 1925351)) (node (lf 3383707) (lf 111055640952874) (lf 3383707) (lf 3383707))) (node (node (lf 1564827) (lf 810727105817378832) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 7527136373262611120182) (lf 58829979639883) (lf 58829979639883)) (node (lf 137454927306954) (lf 14967079004) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359031) (lf 945857082723811384) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 102816619602099) (lf 9298023790048298139676) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 8855401035659521736776) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 127552476479496) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784712) (lf 107212853674012) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4362543145) (lf 918839882200645672) (lf 4362543145) (lf 4362543145)) (node (lf 16980353243) (lf 105012488142856) (lf 16980353243) (lf 16980353243)) (node (lf 974959) (lf 990873288056471572) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 1008923977362178134) (lf 3959660571) (lf 3959660571)) (node (lf 13758963909) (lf 927837188803641390) (lf 13758963909) (lf 13758963909)) (node (lf 2007269) (lf 12819300408) (lf 2007269) (lf 2007269)) (node (lf 3293461) (lf 828760193877082162) (lf 3293461) (lf 3293461))) (node (node (lf 4362346513) (lf 864770301345923088) (lf 4362346513) (lf 4362346513)) (node (lf 8634004080183119200394) (lf 8855301948771138011194) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927727) (lf 134155384815724) (lf 7449927727) (lf 7449927727)) (node (lf 3408193) (lf 14764703804) (lf 3408193) (lf 3408193)))) (node (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987412501) (lf 8043744272225569259548) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769431) (lf 8043744298613848326220) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943288) (lf 9932275724) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 123151745089571) (lf 14161207443) (lf 14161207443)) (node (lf 137451705688242) (lf 927853678659469352) (lf 137451705688242) (lf 137451705688242)) (node (lf 1826911) (lf 122605479100436) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 828753594928267302) (lf 1958079) (lf 1958079))) (node (node (lf 33537319477261) (lf 8264843985735028801552) (lf 33537319477261) (lf 33537319477261)) (node (lf 118210990497927) (lf 7379562419573154644020) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 14965997628) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 127555295051826) (lf 3490079) (lf 3490079))) (node (node (lf 30239724216359) (lf 1134986279257047056) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960038027460) (lf 9298140900131284402234) (lf 120960038027460) (lf 120960038027460)) (node (lf 13577380161132323242088) (lf 81372987424776) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293511) (lf 115461874925636) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 134153572876356) (lf 90117)) (node (lf 100617059360903) (lf 864776894657396764) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 1135009369001230394) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 747672310840082440) (lf 16175194345) (lf 16175194345))) (node (node (lf 1006739467) (lf 3228021) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950966136882) (lf 9298140883638609985564) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 66526963769417) (lf 981896877006602316) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056315) (lf 11140382732) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 8053612584) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 112158239719464) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 14966489108) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 11140562982) (lf 8658067553) (lf 8658067553))) (node (node (lf 85835946946058649289785356) (lf 819734300642836496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486430125394151096454) (lf 8265006135112823734324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 13154902084) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260711) (lf 1044932977333436466) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3359063) (lf 945866978328461386) (lf 1204363)) (node (lf 58827831894059) (lf 7379508363183486566428) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470404365078690807826) (lf 8855365002464456196160) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880243) (lf 828737102253850632) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93694038668630720082395158) (lf 1080959575597105192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855819) (lf 1008926171352268890) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 5906071564) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 450583) (lf 1008913531397734458) (lf 450583) (lf 450583)) (node (lf 1564859) (lf 123153356161064) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 122606687453222) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 1044926379995103270) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 7895990169053459496976) (lf 221207) (lf 221207)) (node (lf 110514274869385) (lf 963869284357554228) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 13556768842) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457327) (lf 108863999754296) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1613957) (lf 3375457) (lf 134155988795496) (lf 1613957)) (node (lf 16174817455) (lf 8855274910680699322396) (lf 16174817455) (lf 16174817455)) (node (lf 16443482309) (lf 7896125307828606435400) (lf 16443482309) (lf 16443482309)) (node (lf 139104664576181) (lf 1098953083654209544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892722831) (lf 1008913528579162128) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558569) (lf 100063611633704) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057693) (lf 74771019038728) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975708) (lf 747678907909849108) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5973155861) (lf 109964249989192) (lf 5973155861) (lf 5973155861)) (node (lf 680003) (lf 864786794020339758) (lf 680003) (lf 680003)) (node (lf 1089999768121016514) (lf 1004411580500721714) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293453) (lf 107759387836458) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 7084387473004291375120) (lf 1564815) (lf 1564815)) (node (lf 129206509478091) (lf 8855337975369133785142) (lf 129206509478091) (lf 129206509478091)) (node (lf 68726792429645) (lf 16375513183) (lf 68726792429645) (lf 68726792429645)) (node (lf 3522871) (lf 13153894460) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3195245) (lf 1122313) (lf 1122313)) (node (lf 133603213598867) (lf 8855337961075482624028) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215151126) (lf 9298140907827865796680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 9002956938666584981512) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 98960543219752) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 1080969471201902632) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305037) (lf 105015708942348) (lf 15101305037) (lf 15101305037)) (node (lf 2105583) (lf 127553281785876) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 1135026965952036954) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 8855446057362144362542) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1004423675531460664) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 97863783120946) (lf 3490073) (lf 3490073))) (node (node (lf 15100813469) (lf 900799098364952592) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 8855337977568157040698) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 74770817318920) (lf 16175194319) (lf 16175194319)) (node (lf 3547567) (lf 127550328864828) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3359055) (lf 1098986069003272260) (lf 90119)) (node (lf 100067236438150) (lf 963856087935942684) (lf 100067236438150) (lf 100067236438150)) (node (lf 12322920488879339945998) (lf 8855337980866691924032) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986913395) (lf 74770817564680) (lf 7986913395) (lf 7986913395))) (node (node (lf 2885804043) (lf 3375481) (lf 2885804043) (lf 2885804043)) (node (lf 101716973740181) (lf 9298239962830412316700) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900407449987498056) (lf 9298167931624653324364) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8255332443) (lf 101158828195852) (lf 8255332443) (lf 8255332443))) (node (node (lf 10182836931262867980292) (lf 918841538044854318) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738221977629) (lf 113257751363624) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 1099000914557960212) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 107763280150566) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736230924) (lf 918813493921382416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933166964805) (lf 8265042163909842763828) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 122608700555332) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424553) (lf 12348522552) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1089541) (lf 3539287) (lf 1044946171472969802) (lf 1089541)) (node (lf 25841409253391) (lf 8855247889082935050268) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 8855401031261475225664) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 8117396129536604045320) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797112474236461060) (lf 3441023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 135802102669491) (lf 864790088797028392) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1080987063925211232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 1044942872669356044) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 918841539252813888) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 138546787581992) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942183) (lf 14965768234) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 9003056034351061729318) (lf 3260675) (lf 3260675))) (node (node (lf 1319067) (lf 7084360451406527102992) (lf 1319067) (lf 1319067)) (node (lf 110514207752328) (lf 1008905280631341108) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449976939) (lf 1099000918181838922) (lf 7449976939) (lf 7449976939)) (node (lf 3227955) (lf 909828287046959160) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 127550597431384) (lf 2617319431)) (node (lf 131954281660560) (lf 7527136358968959959068) (lf 131954281660560) (lf 131954281660560)) (node (lf 134155184259268) (lf 9298077857433082495048) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980549813) (lf 882780299661443080) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706439) (lf 878307490923020316) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 918836583665713192) (lf 66524279136297) (lf 66524279136297)) (node (lf 105181121531399715726917660) (lf 1004410478170505224) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139105000128732) (lf 801722103438393364) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10330573015638220111880) (lf 1008918479804039244) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 1728707) (lf 8855337970971087274030) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1004423675128807474) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 884778) (lf 3440913) (lf 3440913))) (node (node (lf 270365) (lf 7379562399781945344016) (lf 270365) (lf 270365)) (node (lf 129206375243915) (lf 9298122883533751631926) (lf 129206375243915) (lf 129206375243915)) (node (lf 13429788191944845590604) (lf 122609640243282) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3506491) (lf 107759387836476) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899086345) (lf 3342701) (lf 4899086345) (lf 4899086345)) (node (lf 1089973376620322962) (lf 7896125283639350624284) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804116066455) (lf 1080973869785677896) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 1098953083654438920) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5570224147) (lf 109955994943523) (lf 5570224147) (lf 5570224147)) (node (lf 1531963) (lf 927851479636181032) (lf 1531963) (lf 1531963)) (node (lf 123709890863261) (lf 1826828) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056431) (lf 1044916484390453268) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 138551552344184) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 1135002771931463726) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 1099000916973879352) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 882803390747803698) (lf 3440925) (lf 3440925))) (node (node (lf 319523) (lf 8855355968876922372112) (lf 319523) (lf 319523)) (node (lf 59929625468997) (lf 7896125300132025040954) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911023) (lf 74772696367112) (lf 16040911023) (lf 16040911023)) (node (lf 3260741) (lf 120953527566396) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 127556637229126) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 85769960357916) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998050958) (lf 7896125303430559924288) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896947) (lf 1098953083654062088) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624369291) (lf 3506553) (lf 13624369291) (lf 13624369291)) (node (lf 134702322573461) (lf 837765192095219752) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398212635) (lf 963883578008715342) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 97862440861708) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339626117) (lf 107214061633582) (lf 99516339626117) (lf 99516339626117)) (node (lf 11658900736126696767540) (lf 1080981565829988392) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 106390194929471084095537184) (lf 1004410480183771174) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050865) (lf 909818390100131878) (lf 17249050865) (lf 17249050865))) (node (node (lf 990879889489084564) (lf 1080943082922639376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933166964745) (lf 7896125296833490157620) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205487820872) (lf 1004413780866187334) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162411) (lf 1044936275599523896) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 14764703832) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 7527091322972686172188) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309182611) (lf 981890279936835648) (lf 16309182611) (lf 16309182611)) (node (lf 68727597867061) (lf 882780298319200264) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 79167521841168) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 1080962874132037672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817037) (lf 122604673818632) (lf 53332555817037) (lf 53332555817037)) (node (lf 68726792364093) (lf 14764703756) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 1080971125838446656) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 7896026214343152943150) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925349) (lf 122609640030250) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 12348489770) (lf 3326211) (lf 3326211))) (node (node (lf 1826977) (lf 8043591143241168617488) (lf 1826977) (lf 1826977)) (node (lf 127556839309448) (lf 7084387493895012302902) (lf 127556839309448) (lf 127556839309448)) (node (lf 7181262891) (lf 778328) (lf 7181262891) (lf 7181262891)) (node (lf 3375413) (lf 127555697705016) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 92487031319406406334308386) (lf 8265006121918684200988) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1098999269451923604) (lf 9298086864632337252424) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147507) (lf 909801898767892488) (lf 8121147507) (lf 8121147507))) (node (node (lf 10035172900632860393480) (lf 963877533110681628) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023605) (lf 102262634922024) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218715) (lf 1004418174752014344) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 828743702544842772) (lf 1056879) (lf 1056879))) (node (node (lf 10330573028833030733832) (lf 1008919579315667022) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 97926681079912863791333380) (lf 918829989548884014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 122607895019576) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 127550597431338) (lf 3178773) (lf 3178773))) (node (node (lf 270353) (lf 8043645186436697161744) (lf 270353) (lf 270353)) (node (lf 129207314768011) (lf 7527136375461634375738) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211047) (lf 134155384815704) (lf 7584211047) (lf 7584211047)) (node (lf 3309885) (lf 111056580591676) (lf 3309885) (lf 3309885)))) (node (node (node (lf 110510650499207) (lf 3408241) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325255864371) (lf 918820093944234012) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553853078) (lf 8265069198701746569292) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528305946681) (lf 9003056017858387312648) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 112155286855720) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 1080973869248479272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 122605478952980) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 828753594659717158) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 7084252365015470014480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486189767) (lf 7527109350565335220276) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257831) (lf 516156) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 115460666966066) (lf 3359007) (lf 3359007))) (node (node (lf 1876149) (lf 963849493148254224) (lf 1876149) (lf 1876149)) (node (lf 12249124504285601153092) (lf 9298077849736501100602) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129856946281) (lf 1098953083653816328) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211591) (lf 108864805060676) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 13556711498) (lf 1597573)) (node (lf 1333096278779019272) (lf 7600842270470639566876) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 63228026216531) (lf 918839885153534016) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846332147) (lf 7748434226463977652232) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559941) (lf 3375485) (lf 15944059559941) (lf 15944059559941)) (node (lf 1098979476296319124) (lf 927837185984806952) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139091) (lf 8855446079352376918102) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 101160975794188) (lf 16846315707) (lf 16846315707))) (node (node (lf 810733704834072708) (lf 1008913531129298998) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516155) (lf 1080983764853276712) (lf 516155) (lf 516155)) (node (lf 123709958095008) (lf 14966636582) (lf 123709958095008) (lf 123709958095008)) (node (lf 17248952513) (lf 127554489745446) (lf 17248952513) (lf 17248952513))) (node (node (lf 120957017759892) (lf 6715398548333900709904) (lf 120957017759892) (lf 120957017759892)) (node (lf 57729259970569) (lf 9298077846437966217268) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 122608834773062) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309867) (lf 107764488110136) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122437) (lf 3244381) (lf 127558113624156) (lf 1122437)) (node (lf 1581231) (lf 7379535384781250838556) (lf 1581231) (lf 1581231)) (node (lf 14832787605) (lf 9298167925027583557696) (lf 14832787605) (lf 14832787605)) (node (lf 13724918087124272316468) (lf 74772696760328) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301723143) (lf 900799095143424016) (lf 5301723143) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 864791188308672552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 1004393985495842824) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672121417788) (lf 120952453791756) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5972877321) (lf 1135014321366990912) (lf 5972877321) (lf 5972877321)) (node (lf 1597507) (lf 8264979110216524578862) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 134155384815658) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 491562) (lf 3211529) (lf 3211529))) (node (node (lf 1826971) (lf 9297969740255699828752) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 8265006136212335362102) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930667) (lf 15570108511) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408183) (lf 1044936275599753272) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 100617462112403) (lf 7527172387765978988572) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426915254343) (lf 963880279473832008) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896951) (lf 9127690248) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224996691971768328) (lf 1135014318951071772) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524816023593) (lf 927847081589604392) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832853149) (lf 1098983321566609416) (lf 14832853149) (lf 14832853149)) (node (lf 909375) (lf 107762072190996) (lf 909375) (lf 909375))) (node (node (lf 6107144219) (lf 117660831383638) (lf 6107144219) (lf 6107144219)) (node (lf 15369576645) (lf 8265105211006091182126) (lf 15369576645) (lf 15369576645)) (node (lf 1876165) (lf 12348809272) (lf 1876165) (lf 1876165)) (node (lf 3326229) (lf 8117396152626348228658) (lf 3326229) (lf 3326229))) (node (node (lf 6509830161) (lf 9298023783451228373008) (lf 6509830161) (lf 6509830161)) (node (lf 8634058123378647646346) (lf 864793391090106426) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449731119) (lf 666607512983797768) (lf 7449731119) (lf 7449731119)) (node (lf 3440961) (lf 15570108476) (lf 3440961) (lf 3440961)))) (node (node (node (lf 109960357789828) (lf 3506545) (lf 109960357789828) (lf 109960357789828)) (node (lf 33538930286613) (lf 8265105201110486532124) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288983) (lf 8265105227498765598796) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955258445950812216) (lf 81369766199308) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013756563) (lf 123151745310760) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 963882476215304232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794719) (lf 1004410478975811604) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 7231952430489609371686) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537050976269) (lf 702640714760290320) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 7527136372163099492404) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 14966161468) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 11946262578) (lf 3522847) (lf 3522847))) (node (node (lf 56628003282983) (lf 783712100156768284) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758972100) (lf 1008908579166224442) (lf 13758972100) (lf 13758972100)) (node (lf 1657386792662171752) (lf 8117233999950018412552) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342663) (lf 13154058308) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 990899676335767620) (lf 155653)) (node (lf 127005875364007) (lf 900805692213231644) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 7527172407557188288576) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952553) (lf 747672312182259720) (lf 17248952553) (lf 17248952553))) (node (node (lf 1812045835) (lf 3277173) (lf 1812045835) (lf 1812045835)) (node (lf 93091568025198314593337364) (lf 1008892086491807772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288969) (lf 9298140910026889052236) (lf 6510288969) (lf 6510288969)) (node (lf 8389615731) (lf 91265370996748) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946329107) (lf 138546786926627) (lf 1946329107) (lf 1946329107)) (node (lf 33539064504349) (lf 1135019264605519912) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 122605479329812) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 91265371176998) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127537679366701088780) (lf 837748699420753936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466154191170060422) (lf 8855301945472603127860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243881) (lf 13154115652) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309863) (lf 882806686598266936) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3424599) (lf 1044946171204403274) (lf 1597579)) (node (lf 10994736874783047434250) (lf 7527082315773431414812) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512451469747699730) (lf 927847084408291392) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315731) (lf 7231952413996934955016) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407855638) (lf 95665565057064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 9298167939321234718810) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 120952453562380) (lf 2072701) (lf 2072701))) (node (node (lf 712727) (lf 107214866939962) (lf 712727) (lf 712727)) (node (lf 1564855) (lf 1135030259721961512) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 1099000915765919782) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 91266713583654) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 8264925050528321617936) (lf 221199) (lf 221199)) (node (lf 128106595147913) (lf 8855419039062914973748) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033582792) (lf 14966931530) (lf 131957033582792) (lf 131957033582792)) (node (lf 3506479) (lf 891813887195267128) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3408225) (lf 16375513196) (lf 1105927)) (node (lf 1581201) (lf 837755300651417628) (lf 1581201) (lf 1581201)) (node (lf 14832672917) (lf 8265060189303468556360) (lf 14832672917) (lf 14832672917)) (node (lf 16443662517) (lf 7305793433487435923464) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 85764591607836) (lf 11745222795) (lf 11745222795)) (node (lf 4362543159) (lf 1135007169977434152) (lf 4362543159) (lf 4362543159)) (node (lf 68725718491165) (lf 105012487749640) (lf 68725718491165) (lf 68725718491165)) (node (lf 140754468946164) (lf 828743699055067156) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5973155873) (lf 927853686511222860) (lf 5973155873) (lf 5973155873)) (node (lf 1614019) (lf 9298023799943902789678) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 14966734898) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 720938) (lf 3326221) (lf 3326221))) (node (node (lf 1826959) (lf 7379535378184181071888) (lf 1826959) (lf 1826959)) (node (lf 113813212455051) (lf 900819989085880374) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788193594314408036) (lf 16376389748) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 107758045659196) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1140924423) (lf 3244397) (lf 1140924423) (lf 1140924423)) (node (lf 837769598330101906) (lf 900805695434719260) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 103367511432038939215052822) (lf 8855446071655795523656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 990866690986934280) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 105557411561507) (lf 1812111379) (lf 1812111379)) (node (lf 12416630964) (lf 105561169854504) (lf 12416630964) (lf 12416630964)) (node (lf 16980386013) (lf 14965768204) (lf 16980386013) (lf 16980386013)) (node (lf 2105567) (lf 9932996628) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 123158389522528) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 1008901982096457774) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 1044936275599810616) (lf 7047274535) (lf 7047274535)) (node (lf 3522841) (lf 107764085456946) (lf 3522841) (lf 3522841))) (node (node (lf 15100813457) (lf 9298059812248247402512) (lf 15100813457) (lf 15100813457)) (node (lf 59929625469003) (lf 900822188109135930) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943823) (lf 882780298318807048) (lf 16040943823) (lf 16040943823)) (node (lf 3178821) (lf 7248478268) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3408207) (lf 1044942872938086468) (lf 155655)) (node (lf 126456052433063) (lf 981870486713860124) (lf 126456052433063) (lf 126456052433063)) (node (lf 12322920488879339913230) (lf 900825486644019264) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 9127149576) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885902347) (lf 3408249) (lf 2885902347) (lf 2885902347)) (node (lf 134702591025331) (lf 1134992876326813724) (lf 134702591025331) (lf 134702591025331)) (node (lf 1794139) (lf 1080976068808933452) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 344076) (lf 8255266907) (lf 8255266907))) (node (node (lf 99516339626131) (lf 1008913530592428078) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311925) (lf 1135020364117164072) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313305) (lf 1004400584578973734) (lf 70925010313305) (lf 70925010313305)) (node (lf 8657969249) (lf 882796793678037030) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230805) (lf 963849490866176016) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 8855337974269622157364) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 1004423676336767044) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457321) (lf 945857082320977976) (lf 3457321) (lf 3457321)))) (node (node (node (lf 872488965) (lf 3211609) (lf 14093582418) (lf 872488965)) (node (lf 61026049777679) (lf 810733702887145500) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 963875881427320896) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 8560117987306438590472) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 900818886352863272) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 9298240000213807661152) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 13288128524) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 927848738507571264) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 7084360467899201519662) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942187) (lf 122608700391466) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 11945787434) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 7379508356586416799760) (lf 1319063) (lf 1319063)) (node (lf 1044945627757707400) (lf 1080962874669400116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255283307) (lf 14093639762) (lf 8255283307) (lf 8255283307)) (node (lf 3277107) (lf 115461069619256) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 134148204101720) (lf 4764803079)) (node (lf 1466419) (lf 7600923335263932383260) (lf 1466419) (lf 1466419)) (node (lf 120960373522580) (lf 8265069196502723313736) (lf 120960373522580) (lf 120960373522580)) (node (lf 16443547829) (lf 882780301003620360) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892968591) (lf 918820090991108124) (lf 13892968591) (lf 13892968591)) (node (lf 8120639543) (lf 963872580610506792) (lf 8120639543) (lf 8120639543)) (node (lf 12839492374438441746460) (lf 1004411577682149384) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 140754468896988) (lf 828743699323617300) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10330573028833030750228) (lf 1080976073842098252) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1613893) (lf 900815591039369262) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 122607492759602) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 16375513130) (lf 3457297) (lf 3457297))) (node (node (lf 2214830097) (lf 7527136352371890192400) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 1080963974181027894) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358860) (lf 1099000918718709842) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3522875) (lf 909835981346619452) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 40134926016521) (lf 40134926016521)) (node (lf 1482805) (lf 8043699236229295472668) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 9298239987019668127816) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440393833) (lf 8560280116893024223240) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570453523) (lf 109955995164712) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 963880277192015912) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 14965997580) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 81371108933652) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 702640709391581200) (lf 12550627467) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 7084369478396991160372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 122608700391484) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 108863597101106) (lf 3473693) (lf 3473693))) (node (node (lf 352291) (lf 918813496874467344) (lf 352291) (lf 352291)) (node (lf 51132458639373) (lf 8265060181606887161914) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 990866690986311688) (lf 16040714415) (lf 16040714415)) (node (lf 3293509) (lf 1098999263142838332) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 13288439878) (lf 1106053)) (node (lf 57728185999399) (lf 1134992876326158364) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998018190) (lf 8043699256020504772672) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332435) (lf 6789203534629336137736) (lf 8255332435) (lf 8255332435))) (node (node (lf 111061010333835) (lf 3539321) (lf 111061010333835) (lf 111061010333835)) (node (lf 12416622741) (lf 864786790262095912) (lf 12416622741) (lf 12416622741)) (node (lf 104576584825608357357961242) (lf 1008919574282502222) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 882806686598234124) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312389) (lf 1008913530995081268) (lf 10537312389) (lf 10537312389)) (node (lf 11658900734477227950108) (lf 117655797940264) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 12987084341976450695200) (lf 1004411579695415334) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 909818391442309158) (lf 17249050849) (lf 17249050849))) (node (node (lf 990879889489084564) (lf 79172890591248) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259986953) (lf 8265060178308352278580) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 13288333382) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195179) (lf 101162318004280) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 15570108504) (lf 4630618117)) (node (lf 11745419407) (lf 7896026204447548293148) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 9298140903429819285568) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 891787497708158984) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 79169333821456) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 98964099989544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 122608700391487) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 15570108428) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 963870385950048390) (lf 105561169854499) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526433) (lf 8264961095818015064110) (lf 12953526433) (lf 12953526433)) (node (lf 1990885) (lf 14965997610) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 101160975794218) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 8264952072126085890064) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 7527109351664846848054) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1826904) (lf 16040943819) (lf 16040943819)) (node (lf 3391797) (lf 12348915768) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 8855301932278463594524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134155184144532) (lf 8043744296414825070664) (lf 134155184144532) (lf 134155184144532)) (node (lf 8121147495) (lf 9127526408) (lf 8121147495) (lf 8121147495))) (node (node (lf 1224988445433233416) (lf 981891931620196380) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825639465) (lf 1135009369000722472) (lf 3825639465) (lf 3825639465)) (node (lf 123709890977949) (lf 122604674023432) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 9932603412) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 113262784872526) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 9298077843139431333934) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908965) (lf 1004410481391730744) (lf 1908965) (lf 1908965)) (node (lf 3195157) (lf 828760191998033970) (lf 3195157) (lf 3195157))) (node (node (lf 532513) (lf 8265006115321614434320) (lf 532513) (lf 532513)) (node (lf 8634058124478226456770) (lf 7600923351756606799930) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211023) (lf 122610311331932) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 14093533244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499205) (lf 3441009) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538661834773) (lf 9298077833243826683932) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 8855365009061525962828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 1098953083654602760) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 117653515862051) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 109959216431144) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053652125) (lf 1004400583371014164) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023615) (lf 11140415526) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 7379400270195359711248) (lf 1286173) (lf 1286173)) (node (lf 113812943986823) (lf 8855274923874838855732) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 778300) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 11946098738) (lf 3440927) (lf 3440927))) (node (node (lf 15302295684) (lf 1008885489422041104) (lf 15302295684) (lf 15302295684)) (node (lf 12249124504285601153036) (lf 9298086856935755857978) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 70926084186217) (lf 666607515668217864) (lf 70926084186217) (lf 70926084186217)) (node (lf 3227975) (lf 891820484265033796) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 127556905664586) (lf 1138823)) (node (lf 1333122668064743462) (lf 8264925057125391384604) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 50033618214931) (lf 9298077853035035983936) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662547) (lf 8560090965708674318344) (lf 16443662547) (lf 16443662547))) (node (node (lf 42332338626565) (lf 3391869) (lf 42332338626565) (lf 42332338626565)) (node (lf 1499191) (lf 963865983540641832) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 1008923972329013334) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 1044936275599491084) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 1080971125167358006) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 119854821228584) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 1004418176765280294) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248821441) (lf 11140956198) (lf 17248821441) (lf 17248821441))) (node (node (lf 270363) (lf 7379481334988652527632) (lf 270363) (lf 270363)) (node (lf 57730333745161) (lf 927840487338524724) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 1004423676470984774) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326251) (lf 882806687940509752) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221568645) (lf 3277149) (lf 14764834908) (lf 13221568645)) (node (lf 1433745) (lf 7527109337371195686940) (lf 1433745) (lf 1433745)) (node (lf 16443400389) (lf 1080969471739166784) (lf 16443400389) (lf 16443400389)) (node (lf 13724936101522781798452) (lf 990866690986704904) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301985295) (lf 900799095143686160) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 900819985864507432) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 1004400582565707784) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 7248478220) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214764553) (lf 1080973869248479267) (lf 2214764553) (lf 2214764553)) (node (lf 565315) (lf 7527136368864564609070) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1004403883919212594) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 120952453562410) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 7084369458605781860368) (lf 1237135) (lf 1237135)) (node (lf 99740291179273090748661770) (lf 864791192066850870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478797) (lf 15571083368) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424567) (lf 101162318233656) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 133602945179827) (lf 7896107269240841109532) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106488855) (lf 8265123239698251857992) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 134149546344456) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956873) (lf 95660598951971) (lf 9731956873) (lf 9731956873)) (node (lf 8120705081) (lf 963875879145439272) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766861) (lf 1099000913752653832) (lf 139103053766861) (lf 139103053766861)) (node (lf 115457138689183988937637950) (lf 909808494495481876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 1135024766928781398) (lf 3959644179) (lf 3959644179)) (node (lf 13490495621) (lf 963865985822670894) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 14966784056) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 11945869362) (lf 3375385) (lf 3375385))) (node (node (lf 6510092321) (lf 7527172381168909221904) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 7527172404258653405242) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 747672307484426248) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473729) (lf 884796) (lf 3473729) (lf 3473729)))) (node (node (node (lf 109960827576454) (lf 3539313) (lf 109960827576454) (lf 109960827576454)) (node (lf 64325524332597) (lf 963856090218020892) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426882121) (lf 8855401037858544992332) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643491687329514818043960) (lf 828753594659684364) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161240211) (lf 131948911853603) (lf 14161240211) (lf 14161240211)) (node (lf 137451705688218) (lf 981896874993221672) (lf 137451705688218) (lf 137451705688218)) (node (lf 778331) (lf 1004411578487455764) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 101166210285606) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 9297861653864642740240) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 7600923348458071916596) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 134155384815676) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 134152364916786) (lf 3162407) (lf 3162407))) (node (node (lf 56628540137479) (lf 810733698323644444) (lf 56628540137479) (lf 56628540137479)) (node (lf 14765629642) (lf 9298167921729048674362) (lf 14765629642) (lf 14765629642)) (node (lf 1657395039200723052) (lf 666607518889443336) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3424585) (lf 120959433146436) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 1044942872669519940) (lf 286725)) (node (lf 127005338427527) (lf 918820090991149084) (lf 127005338427527) (lf 127005338427527)) (node (lf 43435743043599) (lf 7896107289032050409536) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663541480) (lf 9002758780282980319240) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 2885787659) (lf 3309941) (lf 2885787659) (lf 2885787659)) (node (lf 11363716797751741530132) (lf 9298167905236374257692) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120967257) (lf 8855446073854818779212) (lf 8120967257) (lf 8120967257)) (node (lf 8389615707) (lf 1044926379994693644) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946329093) (lf 138546787147816) (lf 1946329093) (lf 1946329093)) (node (lf 68723570860085) (lf 1008919572671741992) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 1004423673115541524) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 990883183661121574) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 864770297587630096) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 864790092555223092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 14966882372) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326247) (lf 891813885987225656) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3473751) (lf 111057922883658) (lf 1597587)) (node (lf 10994736881380117200906) (lf 7600869292068403839004) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668770955282) (lf 9298086860234290741312) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315699) (lf 101164197019656) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797112474236461066) (lf 3383707) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 93696104730989123407757334) (lf 1135002771930857512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 1080983765390327898) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 13153894412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691175955) (lf 900825483422728227) (lf 3691175955) (lf 3691175955)) (node (lf 1564847) (lf 131949449314344) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 122607492284458) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 1098969576328855590) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 8855220860888101011472) (lf 188431) (lf 188431)) (node (lf 128106595131529) (lf 981883682867068980) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033566408) (lf 1004418179181199434) (lf 131957033566408) (lf 131957033566408)) (node (lf 3522863) (lf 111063023042616) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 115455969394770) (lf 1006706695)) (node (lf 1974465) (lf 9297996768450533867548) (lf 1974465) (lf 1974465)) (node (lf 16443482261) (lf 8855355999663247949896) (lf 16443482261) (lf 16443482261)) (node (lf 16980549861) (lf 7453367386077380771848) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 85766403588124) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 864793387331960872) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441861196) (lf 74773166522376) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1153060609606975708) (lf 9932455956) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5973155849) (lf 963882483530252364) (lf 5973155849) (lf 5973155849)) (node (lf 1630403) (lf 7527172397661583638574) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1004418177570586674) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 14764703786) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 7527109330774125920272) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314784459) (lf 918834387595395126) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429734148749317144652) (lf 122609640079442) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3391803) (lf 990899676335603772) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1140924421) (lf 3260781) (lf 1140924421) (lf 1140924421)) (node (lf 1089971177462849682) (lf 9298059818845317169180) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804116164807) (lf 1008916275747618888) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 1044909887320686600) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 105557613084712) (lf 3422724115) (lf 3422724115)) (node (lf 12886417590) (lf 1135012667535654952) (lf 12886417590) (lf 12886417590)) (node (lf 15101304989) (lf 122608700391436) (lf 15101304989) (lf 15101304989)) (node (lf 2105535) (lf 134150351650836) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 1135030264486920288) (lf 14698127515) (lf 14698127515)) (node (lf 56630687948871) (lf 9298167915131978907694) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927719) (lf 105015709368376) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 7748515314347014651954) (lf 3375389) (lf 3375389))) (node (node (lf 15101075617) (lf 7896125277042280857616) (lf 15101075617) (lf 15101075617)) (node (lf 51132458688525) (lf 9298059835337991585850) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943791) (lf 909801896485683208) (lf 16040943791) (lf 16040943791)) (node (lf 3195205) (lf 134148203937852) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 13288276038) (lf 155659)) (node (lf 126455515504774) (lf 1008892084880736284) (lf 126455515504774) (lf 126455515504774)) (node (lf 1071978770998051014) (lf 9298059838636526469184) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 1044909887320309768) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 3424633) (lf 5033517067) (lf 5033517067)) (node (lf 12148170901) (lf 810743593928343592) (lf 12148170901) (lf 12148170901)) (node (lf 51133398278219) (lf 1135019264605880396) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 5905924108) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 95665565057059) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311901) (lf 981902372551442472) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555800609) (lf 1004403883113906214) (lf 53332555800609) (lf 53332555800609)) (node (lf 8657969217) (lf 108862791794726) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682645) (lf 981863889644093456) (lf 121506840682645) (lf 121506840682645)) (node (lf 40136939708425) (lf 9298059832039456702516) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 122608700719172) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506473) (lf 101160975827000) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 127557442535506) (lf 1409359877)) (node (lf 11142328850567594852390) (lf 9297969746852769595420) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309248211) (lf 9298122889031309770816) (lf 16309248211) (lf 16309248211)) (node (lf 68727597867123) (lf 828737105475076104) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1140973579) (lf 3539327) (lf 1140973579) (lf 1140973579)) (node (lf 100617327796375) (lf 981883680853491752) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1135030259722158176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 13556596748) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 981891934036115520) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 8264952088618760306734) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106994141370981130044981282) (lf 122609103093802) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 101159096746026) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 7527082309176361648144) (lf 1319055) (lf 1319055)) (node (lf 1044945627757707400) (lf 9298239976024551850036) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742795) (lf 14966997074) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 12348751928) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 1099005860212736104) (lf 2617368583)) (node (lf 32439284441139) (lf 7896071240443822080028) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184259220) (lf 8855365006862502707272) (lf 134155184259220) (lf 134155184259220)) (node (lf 1135041812513980596) (lf 108860778528776) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187857) (lf 918820090991370268) (lf 1187857) (lf 1187857)) (node (lf 35737953542185) (lf 1008908577555300392) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305051) (lf 9127583752) (lf 15101305051) (lf 15101305051)) (node (lf 1056891) (lf 7231952420594004721684) (lf 1056891) (lf 1056891))) (node (node (lf 10330573028832359645192) (lf 112163273244748) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 11953940561512800755778) (lf 8265060175009817395246) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852564549) (lf 1099000916571226162) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 127550328864810) (lf 3490065) (lf 3490065))) (node (node (lf 4362346525) (lf 7600923328666862616592) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439435) (lf 1135007169977974838) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 122610311200856) (lf 1957999) (lf 1957999)) (node (lf 3178813) (lf 13288128572) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4899282953) (lf 3285391) (lf 4899282953) (lf 4899282953)) (node (lf 33538930286643) (lf 8265060165114212745244) (lf 33538930286643) (lf 33538930286643)) (node (lf 999917328870719638) (lf 1135017065582624840) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077785) (lf 990866692060708872) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 109964249595944) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 981894675969933352) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353229) (lf 134155384815628) (lf 16980353229) (lf 16980353229)) (node (lf 2056383) (lf 1098959680724205588) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 6641530507245635469328) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821732469624815622) (lf 819754096281436212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 122608834625596) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 909824987169898546) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 9298077826646756917264) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 8855355991966666555450) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855513644349823500462) (lf 1044909887320064008) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342661) (lf 127550597431356) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 1044943972181147718) (lf 1138821)) (node (lf 57727112241161) (lf 7379481341585722294300) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 8265060184905422045248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 801715504489578504) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 3187075) (lf 15944059559947) (lf 15944059559947)) (node (lf 16443187381) (lf 900815587817930792) (lf 16443187381) (lf 16443187381)) (node (lf 104576584825608357357895706) (lf 8265123247394833252438) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 909828284765110284) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147990677) (lf 878307492667850806) (lf 12147990677) (lf 12147990677)) (node (lf 11658900736126696718364) (lf 1135024762163740712) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 12987084341976450662432) (lf 1004413778718703654) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050817) (lf 115459861659686) (lf 17249050817) (lf 17249050817))) (node (node (lf 120957017759898) (lf 1134986279256391696) (lf 120957017759898) (lf 120957017759898)) (node (lf 57730333745221) (lf 8855355988668131672116) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751456828358694338600) (lf 14966898758) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244331) (lf 1098979471933276216) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 884824) (lf 4630683653)) (node (lf 16040452263) (lf 8264961085922410414108) (lf 16040452263) (lf 16040452263)) (node (lf 14832787653) (lf 8855446067257749012544) (lf 14832787653) (lf 14832787653)) (node (lf 112434676557187077582389300) (lf 9127297032) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301723147) (lf 878301992559493136) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 1135006070465789992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 122604673400840) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 884748) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1543675913) (lf 105561169879104) (lf 1543675913) (lf 1543675913)) (node (lf 17248559289) (lf 7527109347266800336942) (lf 17248559289) (lf 17248559289)) (node (lf 1876163) (lf 122610311200810) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 1044936275599491114) (lf 3482023) (lf 3482023))) (node (node (lf 1269903) (lf 8855247882485865283600) (lf 1269903) (lf 1269903)) (node (lf 50033081294923) (lf 837769594302578742) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 14764728412) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 134152767569976) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 92487031319405306755432466) (lf 864776898415689756) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 8265105225299742343240) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 120955406614536) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784716) (lf 1008913529384468508) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8120639541) (lf 900825483422728232) (lf 8120639541) (lf 8120639541)) (node (lf 14832853197) (lf 1004423672310235144) (lf 14832853197) (lf 14832853197)) (node (lf 1007727) (lf 81369766526996) (lf 1007727) (lf 1007727))) (node (node (lf 1946378259) (lf 981902379597906006) (lf 1946378259) (lf 1946378259)) (node (lf 11953940561512599404548) (lf 8265069182209072152622) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 1004411580903374904) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 101167015591986) (lf 3277077) (lf 3277077))) (node (node (lf 794657) (lf 8855301925681393827856) (lf 794657) (lf 794657)) (node (lf 8043708269824413548682) (lf 8265006138411358617658) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 1099000919389798492) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 720956) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79174032212100) (lf 3457393) (lf 79174032212100) (lf 79174032212100)) (node (lf 64325524299827) (lf 7896134290838605381660) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332287348809) (lf 927853681478058060) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950943320) (lf 828743699054886924) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013723795) (lf 117653516083240) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454618) (lf 1135017065582231592) (lf 104466155454618) (lf 104466155454618)) (node (lf 9298167940976811278492) (lf 1004403881905946644) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1958111) (lf 97867675353126) (lf 1958111) (lf 1958111))) (node (node (lf 15944730714125) (lf 7526974222785304559632) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023060679) (lf 837768494790950964) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 122609640030268) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 120958225186866) (lf 3473695) (lf 3473695))) (node (node (lf 1368103) (lf 1080943083460100112) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 981886981401952314) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132323242088) (lf 7453151213295266594824) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260743) (lf 111063828348996) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 13556875338) (lf 1204359)) (node (lf 10920940896786378440712) (lf 783712105122873372) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 63227757748243) (lf 7896134310629814681664) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443662515) (lf 801715507710803976) (lf 16443662515) (lf 16443662515))) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 981880382318559272) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 1080981566367072342) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 101162317971468) (lf 16846250171) (lf 16846250171))) (node (node (lf 188435) (lf 107214598504502) (lf 188435) (lf 188435)) (node (lf 516143) (lf 1135026961187029032) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 122606687289382) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1157563658807279808) (lf 134151559610406) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 270359) (lf 7527055287578597376016) (lf 270359) (lf 270359)) (node (lf 12101532535098123534344) (lf 8265105214304626065460) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 131957033582820) (lf 122608834936902) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359023) (lf 8560172056890246201400) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1220741) (lf 3293533) (lf 134155183489116) (lf 1220741)) (node (lf 1974447) (lf 7896044218846057807900) (lf 1974447) (lf 1974447)) (node (lf 14161584277) (lf 9298239982621621616704) (lf 14161584277) (lf 14161584277)) (node (lf 13724936103172250566708) (lf 1044909887320457224) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731956875) (lf 900827137522073616) (lf 9731956875) (lf 9731956875)) (node (lf 3825655861) (lf 1008906378532012072) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057741) (lf 860288693024784392) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067245789) (lf 1044956066809085964) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3825377289) (lf 1080973869248479299) (lf 3825377289) (lf 3825377289)) (node (lf 581699) (lf 7896071250339426730030) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 122607492366386) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 13153894442) (lf 3244301) (lf 3244301))) (node (node (lf 1564823) (lf 7379517363785671557136) (lf 1564823) (lf 1564823)) (node (lf 99740291233316286277107722) (lf 9298023804341949300790) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930661) (lf 884831) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473719) (lf 1098979471933505592) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 13355901063) (lf 13355901063)) (node (lf 102816485367955) (lf 8043681221830785957916) (lf 102816485367955) (lf 102816485367955)) (node (lf 65426781003799) (lf 8855419050058031251528) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986667575) (lf 945830694444744712) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715081) (lf 95662008287272) (lf 10805715081) (lf 10805715081)) (node (lf 8120639529) (lf 981890277923356712) (lf 8120639529) (lf 8120639529)) (node (lf 121510733389981) (lf 122605478772748) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105595) (lf 9932832788) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 1008926176385433690) (lf 6107389979) (lf 6107389979)) (node (lf 13758931077) (lf 8265123225404600696878) (lf 13758931077) (lf 13758931077)) (node (lf 7449944167) (lf 105015709204536) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 97862440943666) (lf 3408153) (lf 3408153))) (node (node (lf 10805813393) (lf 8265042144118633463824) (lf 10805813393) (lf 10805813393)) (node (lf 1679437) (lf 8043681238323460374586) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 74769609359368) (lf 16175194347) (lf 16175194347)) (node (lf 3506497) (lf 16375513148) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109960827576452) (lf 3178869) (lf 109960827576452) (lf 109960827576452)) (node (lf 64325255864341) (lf 9298122869240100470812) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401673) (lf 963882478497087564) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445145505848) (lf 882796790993436684) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161436819) (lf 131948912074792) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026805) (lf 1008918473160097832) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 1004413777510744084) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 828753596807315494) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 783705503087001616) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489772093634) (lf 7896071253637961613364) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266164902) (lf 1004411581708681284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 97863783350322) (lf 3211559) (lf 3211559))) (node (node (lf 88859811084653856798556166) (lf 819740897712603164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960038027460) (lf 1080966173204283450) (lf 120960038027460) (lf 120960038027460)) (node (lf 1657395039200723048) (lf 747672308961034248) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162443) (lf 127556503011396) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p30178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45b601b8354a2d7042c3cb8354a2d315442cf853b0c9d1e2e448878a9053213441447bd91221ef28b3d08704a945960b28190a2c700dc8b0c63b06aa457e3f68886a2bb138c5d5515b8eb2221a8acc0610afa0e1a062c0c9018a00a21aac33d06a9455e29e8021041d455627d87110a251476272851ca2a7073c180915182b2061a8a7c16f017e071a8a6c1d1109e061c3b8c7e30ee144e60ee9138a2971a5c17c451789f6145a2f0c5730b45177e2f085df0a85451e423888f9122223a6fdc2df05ba0b3455d4deda28e37b40bf81811bb537b66fd817b1bd945262b9859ea28f37d46f1817d1c79451601c8076a2871b8437486c2a2830d2c1a28450a27f1c4c362513d8a0e19941bb8472a27701a44f1513989f61c4428990c7066144de49c8301124944d6591806913e90bee19182faa26700ec02b80768f3b1f543ce5131a2620b641628ac2a2632b941648bbca25f006c0108076a25b007c03b512b82da0bf2894c0570421449e2bd85770df509560f78254a17b1a5c17d4bf1983629cc1808bf0a10316c40f690aa8f3f1c4c85e43398e2e0ce239ac5730419184e840879e8ad302cc11942a18ad2184c150852f04021cd442c42fd86460bf2892c3230d2e0bf2891c165032d448637f86330d71447e04385b1014244765b790168bd717ac2f38542a02f07b404382268a431c642904ff5a02e401c1ca8ff4a02f0e6c1c79016a237122462b5119890211ec23f8c669cef44640a381411ced446674d813f1cf521ce5d68ba710e62ec288bc39b0a920d525b7c7930e792db615f911716da0b745b75117858a0b345c35115807e046a889c7010d71444601a8356a21f0c8c30d861f05f1023e0f6808f044d0d5e2a683568fdb21043f6510d8ab6442e02181f4a2131564327475990821d6242ac6050c061bea3cbc7ef0eb71f543ad47398a7214ec35146ef8afa1ce2103c6ef0dd6081c11c478186421c740f383388e9b1c5c364412783b61c3427d85d7063e02cc17588431092229c43c87730f3e22943a68877220e08cc06b80d90bfa17fc2b2804b010e00b42d88545044e1e6c3cb884111121cbc42a8781002614bc10081270cb606a436e81550d060bf2883c5d7063e02cc11848738e021a1c2e084b90d7617f444e889f10e54416382832ea20713ec3868514a2030a6487a50af8a9642ba87fc7a90ea543f61a385090a0e0e1a879c71d21e543ee0a381411d9d43e604782248f53225c3d450f7852a43d601f81f4a1e7140c0f38520a1e343c4800854f208943c62a5854d200543be07f8434854b0c74152473b8e761f9a862c319218943b60188352a1d707b40f78f2ca1d33fec1f78eb0a1cf059c0b183d68387229c3cf41b18362070c07050e589f614540c290e3908a438644f87688b9b121c2e650c38cb2430a869d08110151a4634986910a853abe757900121a63fda757ceaf07c60f8475b4eafa03e0fbc75750df8b6e0f5434c8542a1bb0c8419c50db8aa2167a86cc1a501ad435e34a84e10d9143560ad8496a1a70fa41f08ea6a1a3175c2ff50cf8bae07e411944138a12033420950cd9c92396c1f78de8a197432c80083ed1d6d432e1f583f11d4d3ff6759903d07de3ff2864c4fb03ba431428a90c78fbe212e426884aa18b077419950c3863a07e42eb8233034e0a9a860c68f02be0bca85fc3230d3e42f62ef86faa177140c273851c833707d4021803f08a906660cc81ab033542ae29790ab0b9542e613c80e7021542de2b5805106dd1cee44c873aa16b1a5c37d50b39046229c3ae50b18d5a0fc42e5434f867a0d3a857c6af0b9542b629790ab90c2225c42850a98d5a18f2853c33d06ad42962d885c6a1471abc29250a186a6427e2e5909d8fd221964448864a1371abc31e472d8e5a221431e50998cd204cc15b50978a9e00dc1ab509581d2042a849c669026611c2848c1d10352144c3b988a710851d5e4378756a11f049432b8151211b19fc845c763109a224a2e6c31d02461964153867f0f72229c445407f8d2a12aa03ec07f002a01f22e4c5030a4114962e685250b914226077811aa10b1a7c17c40f1800e001484240ef81e203bc0e350878f52225c43f44138bda104a366c5090bda105a365c6cb0dbe1b3282ec29320b9421630782548f0f142420947358e6a1e1a841c7850ff321043fc5081914e21c23ffc8970ffd41fe2248e788fe315640fa47238e461fc283dc007000a09dc83d4793912e1e4a40ec72d103921762b1836c8e4f1c9c42e507d8b2e14ac31a507b85da183c12b47ad8e5a1eb283cc02d00623a9a3f9c7270fe5201638085fe8eff22643bf47318e62201283bc77f11321e5283ac7070cf51df644b877c8f571eac839c8890f2d41c62b28596a0df036c836c84920d721e43a65069825a04c40145067825e04ac01450658d2a059c25550638166036239cc06104210cc618c83308e6f175c38684fd0166076c28a884310921ce439b88310e9a21dc24b80d707d217f2830c28b20bf03cc13342bf85ae0b4415f8bbca0bb03cc82dc61f04cd41660d681b5032d415e644847b18fd3eae0b1816707b53e6682b8fab07de3e6282bc3e907c63e8282ad05520ae3d5c13b8fb6a0af09f41378f7ca0ab3d747c582731fbd39461c6839b072e39421a8c33d06a1414e8298ebd07da4122829c3ef07d63aea828c1dd065d) (ReplayFast.packedGroup 6 0x21143e290e1110a0bd4179818703121aec35c9091010e16c430780e7013e171c43087930f52214411282550cba176442951c98baa4722913c0b5081a0e542ff52258166488e19891d501ad098e34d816904c60bea910c5d7243f47748de85fca43b1aec451c7711145486e0c491a101ad486632086c2a42f130c8c8521582be125a909c35907f5484602b820ea333466428a50d9a1b20622907c573041d48360928150a4171c14198520989d21462276c1e309da147a903c71923bd48160b384aca407175420552018afa0e128ffc4eb23fb078c28d51fb836e03828fcc4e323ef079428d51f582b612f48f9c687092d47c6258851aa3df078c273851aa3d317548f48b30a3db13bc8e151eb878212b28e6c1d1239947a65ce91e78782104a8f2c4e30a3d478e1e091e182e21a8425651df89c61462300c6f108e517ee30086d30bf547760e791d8a3b7079c28e51d98e1e0cc28ebc1e50b9147563a787dea3a71c4419851d1807607d28e7c6470d85473686290e30311472e42587a4a3231c448c851c9816a102a8e3d06b01b1471643b85fea3870d6420051c18312438c28a51bf8baa0d9420651bd8fc221f28ddc7210fc946e60f2851ea36f00ec8c251b5a1c21d7a8d9c1e50a3946c68d48516a35f1d8c3ef51ad8baa17fa8d5c5152353212c43d51a7848a01f28d2c5db0465468e06c91170bfd4686835876ca33f20743f5519d8d0e12528cdc10b001e02a28ccc6bb232f22144225195a18a464e83680d8a31f463c19751918662463e3ef918d909614528c5c7ed0ef146261d99187807e46162aa81f4a307214c421518182ce2e9a8bfc733108545f60298055038d45ee3978778a0df41bc862514f83522162898c0d70bfa445e3a8887ca223178c20a5105803a01da87cc23b166143b62a79160a1cb10ec84950df8bc6181a86ac37108e5432e3438878a19302d406c50b98e0642c62618512a1531f3442750a181fe18a413446bd910a1af2848c6b90a961aea093c323024d423e27d9090a0fb0cf485050518a8e41f239bc4b30e6d0a860f582a09ffb07448724dfb8596430a457c481211d22b62a590a89157152c85848a9863243222e6c2cd0b99229e8658ffc8a3b140c28e48a58a0a453a44fc3ef2221227601891168f3f1a4c3cf4569863e15a217cc32705f122666fd9130912f0c648824357867a0d5a448c33d21d922262d990f890f313f486a485d867e2172426c34921bd210601b90b886670c641994231863e08c2113c1ed044d08960f68224906f0764831451589f614521b5c33f06d50dbe19f836e854f0c74153420183d608020ffc1eb03fd08ce18f8232877b0d041de42a3863a0a8a117c31f045d095e0f7825684a707bc12947e386324142197c319065d0cb618c832c86570c641954353867a0d4a212c34308490db619f836c88430d0c21044238686108a24bc4fd092d102e280840a8eeb1f8c3ba47e18fc61f823e6c7e30f991f0e3f187c28f4f1f8c3d347918fc61e423b2c7e30ec91d463f18750835321340d4476f909a1dba409c84d10251f5642688368e9f21343a74763909a1d8a009c7d500251d163ea87448f631f543d8472f90821cba41fc841107d1d0e4208742903f210440f487790f221da408c87910211e8e43c87a28f1b21e43c647b791221eda412c89110491ff644887fc910b227c44e4833913e20ca404c89f10111f1e44f87c68f6b227c3da4853914e214a399c8a70e6520c645388309047229c411480b914e202a3e2c8a70f891ee645387b890df21bc442483d90de20f2417c86f105d1f4643787d09077222441d48019112200239fc8890e7d177644c85dc905b22644164851912e2142390c8970e41205e44b88168dbb22bc36e486d91521b7242cc8ad0db9215e45586dc90a7229436e45dd90da1772297c8530a5d2146428852e8ef72164297477990ae14ba0d4c77903511dde3bb81a88eeb1dec0d447738eea06a2399c7730351004e39980128e5f1cbc009472b8e56004a394c72900251c9639280128e431c84009476983a213ec28a8845113e1da40ac8187113a1a2435c8843114e1f1413c82f386360bca17ac31b05e9125627e849488c713fc231446189fe1182232c4ff08c910262808408881b140420643bf86820efa213c343084d144e27d85128a2313ec288515583ba45528a5c323229501fe282807e8a43140c290433986420ce285ec323217943160ed9102840f1c44862408f8b66023a064c0c9040d439e1a490e6a1df18a48775097867a425a8bcc1e32175430618d90c0a16f0cfc85b508586464212832c4e120c908e61938238882f142420b4361868a0d82253c505094d0f761a483dc87af0d241eb43d586920f52208c5090821103e284840e882b142420a42b5864a0ad215cc32505710aee19282baa2ef0c8c17c42f786460bda21ac34b08690e161a3838488eb141c23a44738a0e11ca238c50708e10ace19282b2856f0c9415b4387868e0e1a1c1c34707050dfe1a3837e87030d1c1c043d986920f621edc34907b511b6283846c88df141c23744af8a0a12ba255c505095512a628284a8895b14142564fab86923eaa28dc5030a35146628185188a3f140c28f5159868e4562880c5592201424e2839092a1330c9484c5175807244b408d51738aa2193a8b8c14d22df211c3b0c8910ec1)) (q (ReplayFast.packedGroup 6 0x74493052bb8d0e1aea92bd257030d4ae695c8a85098a322295cc4c3097e29ca95bc12b05654ad620592b390222122958c13308e54a9e28991970d714a2605a80b316b146663819198a50b4a1421486e909554a1e1a5834909514a1621484a908e20f24834524b803e046a407d24b101d4a0e3ba8814a4df018c06c4bf78d121a1c5fb51a181b246840c3525b9146062292bc76f0f9548760ac8689243a06223b4c4c30ed14886393852e8e63103420585630e620efa90fc7590f3547ae2149092a3cb07dc10f51b9806a0d4c8d9c0a523031d143f750d3844e012c397879aa0ff1c9c3f34bb18d3e0bf25d6c03922fa00a25d5c039174f45f403b4b9d8ec21f6c1994b9983ca14825c3c7150a312dde34a91ea96631c6428c4ab58782146c28c81ab0dbe12b2516c375082121ce0f3871d23c913ae2758a2d03be09145c38ab510e613b45d58b9d096246040cc90d3173121ce2758249175a08f459885d7048a2e1c51681df17622e9c5d5907f173243e4439830316ee139c89150f982ce13540cb507f974e43e45d54ba789d62ad41228b87145a077c9378b9c945b28b42758245170e2ad483f8b9923662eac5d3915d09d546ce2608b9ca2bb1c548d9507f945a13ac5d391b9175607441228b87156a487c5ce84b1030205fc200907f0d952e9e5168bb1174e2e645d884eb048a08f41248b8716622eb418787050b8248825d3cba7145a13ac87c8bab0986495c7ec4ba7945a2e9c0e8915c974f28b45d3926122b9495e18792a6a1f347e42754ba7909e1f849058b87048a13aa4dcc37508291cde277874c89d74a1c5c390f909d613b45d5871109ea2e6439b8bad25064a2455a4737937243e427584f517324a1c5c384ed17561c4439b8199156a4a2455a84ed17562e1c8c084b303662e9c174906505b210fc74c83ed1f352e7638892888e6f13b45d584b109c22e9c39b929716ed1cde862884310621a3c0af922f0e6e125c5ce92ab166113d627a819921a71b2c2248400a17720cc42244eba1f22ec48698bad09d62e8e0f18719217513ae5d884eb1732434c5d68ab5250e2e1c38290f917564a0c94444eba1a62eb487c8ba31756078c2759256a1a74a1c5c387051372076487c8ba31756140c0f191ff17324a142e08b7706460594891819109aa2e9c92d82f705fa03cc375869b04ce4a7c05680cd21a62e725d1d287170e1c144dc81d921f22e8c1818ab516ee059417e86a1174e12d4944c2d911514a1e11d8b31156a091c5d690f913724a1c5d884ed1756076c386925d218a12c49445287848e2eb411d8b310bae26e40598ab521f20784943870117561c7428f84eb173217042fe887b0e9e49b60e9806901b149a6198818923d31dbc3ef51db816a035a87cd1db170e47a45d892b1173243e45d58715145a26e404f8ea106022ddc34b926ca1f326e4516809f23b62e1c0e6871121f213049348baca56347a45d8910d255f13bc200525b8be2092a904c7152411487e7509191096205f4365840108923b528f4d1db170e26e451681cd24161f7c3a791e9175a08fc55a8b3100d220da8f4c9b9039a482c3ef884b24c22eac382830f1d42027c5cc84e31fb212f40be8ba71daa496c90f922123d1496e7ec86ad080211247ef51db945a091c11d8bad156a2cc49578bb10e2e496c8ed8baaa4b726e40e6870d24ba496c86252af937208ec5988ab5048e2eb451681cd0e02497493090f317554ab62e0926a89db1c5427652ab876a104a954c8231086145a395c121023e09543d6872aa4b3056492c52a7848a2e1a952c16102c600a28c0c4b10966460292cc30924b14a8e0918150a543059c0cb529f838e0abc11c50d38baa0edc869529d83ee0ae2869c5fd21a6102a406c83310194a6e38e851ea533163c03691a2a52f0594892529586c6160403183aea52705840878194a523145c8b78152a51f057c3478736a51b1b8437486c8a517172c435c74510d54a260cc91010d954a1e5d689b91662092c38681db03c249bc55a925d21894a1638785c10d120c0c92984b109724602941c4bf09662ec45d3871321ad4a0633086faa4ff0edc93ec5db0815188e31186faa4f7176c118527983c2448a93bcfab082d2e8e8c891d3174649d63ef92739096145a398c7310ef1416601a80a8974712c482c926f096a06ac5d3847b174649c621484ab0dd211c2937c4b1096a46068c08196a4db1394364451d8e2a1472935c0b30bae44c2905c30f241549a628a8849047e49a287cc4c1013e073438690c520de212483580d7034a3ff487c8b87027e22a287cc1cd013e1304862884920d6035c05990f8a4d32cc48359264a4cf073493085d986121762932c0b301ad498e3788238a4c3130c92fc7030a294976424887720d6210c0e180b30bae43442b4821701b1485e1879216a4b712c425b86c90d2a2e9a92cc68905e9495e38c851ea4ab1c14929c33124a31aec927c8850fb149361ac83b2a4972094232524980d60362923c695248b059c8f5524383ba4642920d1b10bf948fe28b916f02a148f608a819290c71c9c431523b876a102a91cc70f243d46e638a84e9237148de0d29222a46b01ac24280db246741b428b523183861d1a917c68f076e125a916c32f235e0542915d0670571485e0e79216a453197c09484648bb31a240ac831b09861c0c0e884fb1086) (ReplayFast.packedGroup 6 0x1f943f78793102e500c1498d4b01da185c212801310a21164022855d21fa3672213cdbd08921104a008da50b6650146c4848f26ca201c401879d103a109c6a09403052550162d983e70a9200d485387e50f261ffc9b294030526351c6bb82ed011d0a4e30f80f3052609a2a01c2eb202d500637681bb1a5a34bc6998d370a9200d424793e30fca205c2138d270c3e03cc14993ff85fa09a29fec7ef0e8a02a29fdd33523020d5a9fcc88f10ad4fde3918817084a108c29583b706d54fd686e93b4a7e701442b5836ca7e3121c64953ef8e5220041de53ed83ae1c2428993eba28e19fa9f4c2df115d4f9e02c90fca7cb141c28493e48e5b1cb43f553e580b20e8c1c053e387c6429a9f0c35908fa31729efc53f086902ee30f8268816f02dc05d8720a7bb493c35b53db8a0e14149d953d98a0e1414284837f070214e400e83dca7af156487b53d587da429a363c64b0d8d4f4e8ad863ca4f702f493d53d183a24f3e9e28514a79b20b43f353cb81d218348bd53c98e1e17540ec91c5a38a0cca9e3c70d218a4f168d485fea7871c3c19651c5a38a1f729e0c1dd0e221a1c25a830d26364efe92786b8a77b11f42418b10a777140c283848719394ee61d4807aa76f03d421a4b9f89022e7a88ac0f322294ed615b8898a7670d2c87753b1848a0ba29d7c29d04a949a602c8380a46f131404f81cd0e020c3c91b9268a75b195c092870b05ba0ccc3ed8761104a223c0a88465072a19fa3f6c6a102e20bf2078c54f10fe221c3d487ed01e20d52929c7050d0e494a9b6c54d26d94eae17f827921814ea624384bf0cf6451c289520180c248029d3d1470cf542d638990b4a1ff43fc12b507fa0fe16528fdc3970a9219d410a859693e706ac8fd49f193e227ca99fc547267d4e9602881fea6cb02241f39364a747095c3d59330a743185430b82f28eaf15c41c1474182161d5c3a0481f8dd6129a3d7c81f0f5d4e7e3788606a73b1094006836ea7370a040bd9094a7331a5425353978c6a17042c943bd811216bc1de53958502426c0bd88870eb242529c9c2a904214e4634b86c4a71f159496147258efe1c921dec3e907794e361548266a7170e2c9c4c3ef06a5192632486c4a5d319a4974538782da0bda9c2c48915094e0e12b8841061218f29c0c70b065e2fe433d537fa4161ccc3eb537d839e49a2213c0ed0c2e109a9bdc00f04ad2fe63f08894948f2fe45fe84b7148d1dee12b87b10ef54de6385867b112a1f8419953778e160cca027c1eb0116013c009537594662ee41808bb4a6e71c843a9537190fe18da9b7c53b0a6a168a9b6d0a7213a171a84dc60d21354dae232836308294da612485a0a263170489853678b6222aa9b2c48f077d4d0e42d85949a334ccc3cdc79b0e864cd20d8d3430df21b9c3038d1926420c9c19081b104954d8e3f28354a6c31cb43fb535f864a0c8444c535d8f7a1dca413c811104d4d6e09292e126b3422c0a64613a63a184c2b45357810e0292910d2210b2d4d562d88850a5bb4d4c96e8c7aa6874d0c68c5351a6a22f1a9a9c4570902415a939d2730f814d4616282cd18354d162a3827926894d3e1b78425269b20743fb534b88f6328a4f8c481090e27c24f9c9f308f627d29a4c32506420b9a9a3c501017a06a29a2c60f267d4d0e19283270e694d068f48186a67f19bc31d533d81fe18a4135533b874e4ce601e8360a66f000c00282270f56095a3d3c7a70db94cd604380a8a6670bb4998c5b1202d4cbe1cc8354a65b0e542b1804d06dd4cae30b80ed08494ca600c81f4a64f183c31d5325864a0c84171532380761fc2990c325064e4c7e02b820aa63b175c2fe52f589024bd298dc30d112d4c6618d868910a54c5e3dc87d6a62b1c3c911c1d924454c4e3f086dca623288c5c7830916e1188e3138622a61f1a2435d530d813e07340c4530b8dc211ca984c1af0f0d49be2c0926f075d46368c688589dd705ec775527d817a49f295ac1db016a4ad428b47638cae049438481d7029a1d743b188231126119433f8363075b16041d6530782e21a8425552a78e064a9a982c1d700d64a42981c0bf018200a2980d1d506654bfe0ac868905e513a627492fea537079c94d52ff8e2a1b2297ec66705754bee38184b50a294be60ed91daa5ef076c28b52f5824a195c231521d898a0c2490e52f38f86213a978d0670052096c15b52ef9c5e050476952df859a4b7a88dc2cd0246196415351198b1a3f0264ed11922363272971c48525c539ee0bf81811cf54bb62c58b2aa5d716348d652e9826611d291fc1d7247d4b9e3439198a5cb075c0a852e388f6121c62d52e18cae19ea96fc12325b105860b08190a5bb121c82b40f981fa03e40e3439f8b1e0e7a541c4bf098212cc54152db885211b28b7c1170321414e8b78148a00b414c80252d98e12075c243923ea5af0754186870505a20cba96ac7050d0e12e492949b98196178c4dc52d382ca0bf2951c06b25454b462f680cd08294b3e3e387d8a3a707748e952158d1e4852923c4dd248d4b360b290bca5970d6427792ad87820fe22d3c1cd0e02027c95645a58b4a14c42d350d9839a1d3c3b790d8a4c3027c0e69261259341b406b52c783b613ec06c874720d61ccc42481390a2d4b162148470a2ff13ec23d812522fe145a961c04b04014b060358150a57f04240e58186a57b))) (q (q (ReplayFast.packedGroup 6 0xe5c1a987eb10de143c3ff91011a751ffe35686348a1f18243ce8d3322021834287404588b636f402286090f3a324c880850f9ba6143c6eb404598a2116c6de85450dda1b9488086c312d232643ff804492d316c40f6854504a236346c883f10d5a25a48554c99867a16c40f68cb4992716c40f6854519320cf464980451b92183465ad18b113d32662d881ed0a8a36241288c991b19314622d8c5099330d0c1f886ad0c1a42aa628cdbd18a219bc69a8d8b1b9e324e19e9367213a227a628cdbd18a234d46c58dd3006a0fbc14c8c9307120e349ec8d9a992716c42a2907d148e1a94304910898a336f433a8c511bae4f5c6b14c519b7a44042874a478b6207b42a2833d06a61f943f4885110ca160c2e3450f87e215146c88d3b006a0e5c2d8907d0d6635f222dc4491b8a34c437686e508921114361843f1b7a116c886450d8ab643da22dc5b103da151437681b3037609b4147829522de0bf4286845b0686183431d887f1106214443288ab0089116e28185051aee37246a386af05da291a149cdbd1a120a4c2a485471932363a149cdbd000234246498dcb1a72314428785050a12116c1ea85a9196a363c01a936303da0a4a65ac4451969116e0008d0908b600d4678445b87be36f40008d0918a2116c1a98cf19b1e0fdc65acdd51a721bb43728503036606ec2829101221a3764361828f05fa35ec0cb8d4d05da1ac45234c998892376222dc7eb10de34246498dcb1932116c8808dd90c1a18ea22dccb51bb2116c33882951ad132d62ac8dd10cea43dc6b44c999a1209b422d91011bb1116e3f28c931b960d0c69c81ed18a2143c28285090c1a21442d483dd003a1f9440b8723007e07d429890fd1b3e116c22c8dd0992700fc628843f0f3a363c2208dd10c1214d42a480351bb219bc8b0826d03e9143e28385090aca158c2874c838046046a149c3430f26214480b86170c1a0bac6a682931bb131461c493d91b3e0e446e848078fde1d149ab4493a7fa429a248c1cd234100262238d02800f0e6c44840018002340c6de8dc10a8a10ec222800907de001c6d38491100d001e0008d031b8216bc044843b088a00241f780071b7a1514281850509261fbc3f4874510ca02a42e581750d4a3142004cdbd0a8a36041288d8906820fa4880800898c30bb49d140099b2218346b680091a5931461fd84f690bf1594025821703fd201e1a191011b5635c4697860d00131abc8404007806a001c2228d80800f00d46e083e90b5e00240038dbd0a8a10ec22282511b1244046c8860d21561abc6b6450f9b3e45646914493a7c63692009c1dd0e220ccc8639154800b46041a94001836606ec00980011a0e33fc0c9800508a90f9e28385090aca158c678915919f900161f38d0b1b7a140c682866f100e124c002835914e612dc6444493873a0e4465c93e519f9001653284b718cd000600080051b4a143c1f38dbd1b6a10fc2818507100e123c42f849306b2415a42fc39d0722334c9f28d98900f140c28385051946320c64c835908ee124a287c001002600146d283e7087e36f468f85030a0e14146e98dcd091e143c64b93e11901143e283850508f2120c62a835918f1143628686710cde3582286cdd30cea35aa249c5030a0e319c23d8c5a8923141c28485650ac6345c8ac8d9288bb4a0c205445b8a5a14a49ce4407816a076c202d23301b1094628385090aca158c68991591afd001600080131b7a00146c08d911b1619bc128845b1a26101c2028d8a880f15940f5866f0a8e0d042478d890f3a201c3048535080d116e6c88d8b0cde151c1a085070a0a14248ac8d7f0ac610142478d89069643bc3ce8d41100e182429a81ef080f214443f863b04da4742202c5030a0e14149a58c9884a336f46c88d8b0cde02241a08cb50a06141c27c85050a12332c016839d04a2344c8ac8d7f075e31446338c6118b6101c202850f0a1a124c248845d08b6453a128cd8b073a364433785470a0e14140f58565042e012c2cb885b10be1df4390886f271e112c1a590ef0f3a350430482510c75001600980011b7a324c0028d1f8cde36d2002c7ff0009344628385091a3e45646cd4c939b7a324c2b28563084d324e6de8dd3000a19d46b5844b0f3a14d487b4c7f80ae01ea3ffc5490a5615942b18427006a141c28493d50fd621bc31a86b11a2245646b744278a0e142469291591b41001601a8549067a141c28280051b564f543f287ff084e112c1a590ef1a9e07bc42885af1bb1201e28185070a120ee464a847b19251e762838505276d109e28385050a5a18249b293b71b99001601a854927aa1fac437844b0a92141c28280f5086a182429a863b04da43d2000c0131b7a141c2828da91bae02242a38001000a36342138dc9069643bc07a8d4b1b9e10d430783970cde14d48b0826d0335109e6d48013011236f46eb8001000a106422540059b7a375c2a3843f1b92373c3378005073a0e4466b93e51b39001602283410a06141c2828509000a11646ce915927ca348466b81eb0096085c2cb885b0e4210749a540058a0e14142848c9918b6324c1ac83b718fd00060228001000a00d40168d8d19ae10fc9f28dc91b9e3674306845907224d3a022c5070a1215942b18d2122b23672009cd031b7a11242209401010e07b42138dcf1b9236a46c683430b66152401a83e3214e) (ReplayFast.packedGroup 6 0x15c02a82baa5471c240eb84870a2d4a461f088908ff31e143fc90b6a50710ec236527f87d2102a922c481241948ce0ee9232a2ab07548aa5235a2e2145a1dfc68b077d4556243923291131e4c44447e3a2aa431c3f152338e2249d43f1522f82b2423a8c1c68f23051d5e24180aba7d6145a053c6590cfd000e0558003014d01c601880708e770e9402c875680e301c439d8890a44f451c28b522582ca0bea905d3f90cfd17de2fb867f23f7223c43a51cf909221dc2fb51a1a6e6042a8c8c1df0321463630780e704ad41fe83f8352a3170a2417d517f81ce18728b3c88b0cf50a4e1a18292a2c712049ad516183ae4a42894c1d722fd442e0e99234a0fb153483e50fd806a4e2a87cc47d2759426e140909aa1df152c9ca50cf896a4b9a85ac4852609184e2eb8612a103074c951506f83b248923b4c3070ed134460e88d109a0f076c6834a7b896e29ea308c4790c21324e13c8c92a0cb0c8c85a50578aca47ea80bc03327353c3e01a93d49c8b0c7c9a34dd7817a49fa6eac15f245d373e278923c9b9713bc8e74dc983b249926d4c1db2321369e18f90ce8b9b1c242e64da5842e4e3a6cfc30925fd13a634b84e89b3b138c28d4d99839e482a6c9c1e321f12dde26e8b769b1b137c922489f867a227a44ec33d113922260f688888fc71c443f14d898a0a41926c0c5630aca3c3a003c549000d35c604385b1044935a62a7932e9ac712641ed4d4b878a031c2084d478cd24ac269cc56d0ade1bea69bc553267534be26d8d2e9a6719641524d318a2a4acc2064d2f885234960b384aa9a471bc4375862b0bbd348602f83809a3f06d40d681929a3b016c0e34409816a102268bcd1f1a2e34741ca8ffe9a2f345c7244d1f9a3e345c7224d1f9fe634761cd838f2025345e72c838d1c9d345631182689a2707540a64d11896e144a63dd353090e31ea53cc47914f1206e41d881a850b093c1424d0f8baa02d43ef87dd0e9e204c43b922701b134362f28542956b134455a4d0781664b2486248a98e2222a266bc0b50baa1032669c09309420f6a659c6e30dd61b0a64cc69704b20bec0da82b2992f12cc8624c7983c2437253dc15b14f5316e0e8818698ab076c97d4a7b83a2062253cc70925c1187630782548c231c240eb92a925e90dae6da836b0c2218562218db88c23143c1c8836b0a06141c0d981bb0a0a12c430884590c2a11240c9861d14f231ec25d8c9694f3141c28284c1096e31e230ec5030a0e14145358a79096629ea30ac4590962141c0d981bb0c3a185422481928c3b116428185070a0a0d6462a84b718ad18561ac8a5c8c230dac21e8dae86d716041b58bf68b27116499544f98c3a10d21b5cd1b06d6143c1b185070a0a160427c861d086a006402b93b889f336d428784f908b236ba27cc50f18a20d8c28185070b0213e41d48c5689f331442838581090e326462d436b82060dac258844d0a0e141430e8435003213e466a813f196a358227cc5050c3a141c21a80190286050465a8cc086d70dac21c8dcf0282335a1b5c50f06c616041d78d8718a2152401b83550fce1c9c3f288170e46140c2838db50282334c22c80e918ae075c12884f9090e050423d859319a632cc1b584250baa1c343088615231933c630f864e9977187c9ff48239046222a65ac559052e07d264cc3630751324e073860f22ce4d12295d0dd1131143e6cb85070a12456468d4427852e4c8a128c5810aba15942b1850f19324f9c5fb85650ac6143c64c825104da15748e893230a6a109c13f8279192632d42954523886a1142287c50f0282148a65acd150aaf0aa4133801f272514ae2838509197509462b1856504a23442220c29722190f9e01b83550fca1ea4073911b04a909461f38cf10ac615942ae84410a46040c0a0825108a232649f28d1500ae4e4a291c58117ed110628385050b020d2c8778bf704a3158c2b283e7084e19bc291852b0c7621fc3d4855d02823264220825127ca34546a1912901ce4eba220c66f0a4614ac1cb916287cf158c2b285230a56157428385050aae32d41a590ef088210f430e83e704a210d401b839701c6007c1aa90fd0fca050468a8ccd1a861ea468645579a1e341c2ab910a9a1f0a5c6784d0da75e44a2683ccf10a4614ac12883971a0e111c1f380e9006e0d543f28817084a120414b84ea9a0f10642c0844d19ff040c5fb4cf18b022fdc2b285631926050c6884cbb9a8645646864cb58a0e142468e91591b3132a62ac829123a132662838509199a456465d4c938a0e14246ab91591a1d2e7e2438b9e98a30e441c68d8a97ef00046754a4783b641ba4b4c1ed0a8a4d523ffc0f3051e09a429a81f48ef70b443b8c14d235e0cba22dc4b319510a4e07686170ef50006681829308b6361c0008d30808b16ec2c940019b7a0a4c2a2803507de000422d80450ffe0e5c1a987e910ca1fbc3a287e50f260cf44b484b109f214140f680870b62291c99880a520fa4cd42e3885106360bac5fb8159061207342f985f50ac2061c3b886dc92d31ffc21d85450c1225a401a83ef072e0d4c3f287931b5e183430b84471a9e34ec079828f26620bac13447ff88761ffc6e3860d088e374a4b4c43b1b1218342238d908fff362c69a833d0a8a07b42d8889f0fca2144287c5650ac63442022c45b1b7a31440228d351a5a00d469b83f10a8a)) (q (ReplayFast.packedGroup 6 0x4f12a53c58b0bfd518e48b9462a94b1c3c19954a3890230a248bc2dd122d528638785fca35346a42fd549f83aa052aa4ed275040d49063869240a937121c2448c08a93307743888517218e474a766c1411d99525e8de91d8a92b06b40de80e0a74b121c5304bfd868e0d141d54a4197fa0c0c1878a4097fb2ff41808a86a68f03fc22852278d0e056c25e8494a15320244224c03a57a42a492c4a4598060c0c1878a4498072a341808c02a38315d49d24a798e124d1a3e6c70908f2489c53c47c392e2276a36ec31b0cb20b0412786dd0f861f34699cd3303460bca361c4d90d85465e0ed91c08cfb18cc33e92d6a243465c89051c1813e13048e0467d97f219f297fcbf925fd5236244948ca927276c18889aaa9234284974548f80a20802a46c06b029d3e660928f9925c1522e08b8198a163045c9c549c38dfe121c858477189021dc24b8c97112e60c244e1542385ae121ca115489899e4a6aa43c5c1261d481626a9204a8cb1c2ca3248a38622228a0c5c109031550bea178c1c92e30c0c1878970a90b18cc37f81d905a64c6c5fc92e0a90707540e58972a9033ecc3378fb6a8ff3ebca3ed0390ce240d2a3dc4b514a151e60ee8516a31f221435a46438e22463a0a9c6eb0c86054c2ef40ab8e12195c23c80aaa8ef51dc16882d713b151de27582dd135550ee12c943b05f54e569ca85c8a8eb51d4186830f12dd51d64be830b137551ce385870713ad51c637586e30d8951be26b8522a82b1bc4a0a8d0ca8db11ec5ae546b890e12045ad40f581ea112aa34c3071475519e72a944b1f5d18ae21f862aa4331bac3719218a8cb1bfc61d546392720b1448f5461860a2f6aa2fc30517a1517612c9386a8b73f0474e83ef1f3d516605d9455a142114222dc45b28a92f5e385832e94a7294c5eb830918751f8e3f18a7528af0c0c51e47e38fc60c045f94bf586022fd2a2ad2b9195d116e95c8c8f2572116a8c1c31b23050a8e09182a2993f0c0c51d4c9b993e121c2408c9a829b04240a650cf8b82433aa29c7090e1630da9a5c70b26954d3e385934ea01f39548078395206951462e08c1a9f933f241cb839d1c653f267e483991c7d513e72a8ffb071e403aa26ce551ff60e6c81a544b827e3b7aa24cd471939511e2ba837e97b330fc52a830917b1511637586e30c821b12a21ca59096e30d264ed2e31939190e321913e8d03503c340542b8396294a3b8c1250ee1062e185942b23d2062a887d10f2211320626284bd190132ce3238cb288671bac37885410c5610cc01454418b6a0f62a1fc61f221150f65918477162950ee0da82b6a873112c07a811aa81b04cca0682baa86f135c25354358dfe121c25f8512a30713ec8c18d1091471a1c25e815b114550ce0d682b6a3f747ec33e543190521f7a9acc657024a4d6433f542f897a3052650c4bf194148961309224922f0b3448b542d8c961b12a15c1cf06160cba451c18711464482a14c2d109d5509e0ac8e44a84b0adc15a812f041d508e381810909860532a10c63314f1507e0da807e852707bc149541d86b21152a0dc41925e9506612c82faa71713c40cc5147a28e19f20a6c1cb0a26211c422876121c24e2c0a654178ada167a92bcd9f0612056492b459d8ada1672a0ac371085534362f48d0ca76f12040e993b6a8270b443b854119f7a3e741f78e9a8ee30754084830b0ee1503e1a5834708d950361a586290a85502e1a683faa813097415b46d18d1e057c24a4681a0d211ca33ec6810da219f2215c42b08d9501e26e84aca31f0774185918e9d530fc4754438da06a3fec1c6900e9baf37544068dd6a2e312142448cae86cb075c0919170825302f40948364a45b1a1c0ad86b91146061a8aac1252459197e2788400881b0b748aa436586ca197c20646bd8dfe4b5c18686330d7950167d98fa3071a3e6aa01c6ff097e121c0eb92a70daa4ea2a00c16709be12b2270c4e124094ede03593b6a36b46d40a4537382124dca9ffc7090a2d45c68b88510a7ab042416b84870e124f5491a53fd9e920e6c79f53eb82660aea9b9c31126e545368a68514a7c7075c0e98990a7c31c2459353d988f62c529cdcde91d6a0e6c75347f98ff24e6a407c1ab09551036407840ca65f4cbc632848919554ede09293b7216605423f1c4c3061e1f8a2fbc7070bed4ede2448125276d4f560d18ffca773048c699518f8982463a7fac7091fe94ede1b284658cae1192446c88511193fd60eb8ff4a75f1c3428b5273824605327fad11b090e49ca728cff51ca14eb6242848718194e9e32c82cd0cfd4e961b885ee8d7b1af43ec4f99a116054274bcf991d3e3a541f08e96a7471a9c429539d82660ae29cdc56b27494e560d68472a05706b42e4500d8726404a760d02b1d820f8c806538f839e0c3c44b525b90661f62324c15b24b64aea0a9c6eb0dc619220a7c153033e053a9c5c1a3030d4dce26192bd21c6062a3b4c7030ed1327e655847b193d4d9e02e8210a6cb2b8c1628ac0a45b0754916535ba1420aea9aacb2709022c4a3abc7090ead4236030820ea10319648469080a69f07549a5c32f17f219fa9a3c633274e145a99dc63325c139467338e511c954cbe242848718d54c160eb84870cb2048c3848517108e1d843de888f1a66053413c867aa5ff1bfc319867aa5cf005c00e807aa5631964091914ea553) (ReplayFast.packedGroup 6 0x12f49be5593816a4c52ac8c4b3076e5632ac7c66305720aec12e82e8ab1b145485d8496ab17084c10b867eab131a5c3a654878e02521a8d4d1a921890a0e1838282a46307e405985d70ad248c406c558785c24e7237bc6eb0dee1b8c69c90daa78b175c38693c52a3d5606ac08eb8ab0b24ac01455838b1a087a0a7c14f173b07545ce554581da5512ac0d00307de4112abfcfff07de41028c0c6f10aee0ae2051d1810145413e2a685490a9e413aabec2d9187955ee81b901b07d23ac2abcc5390a66167aabbc53d0a6e167aabacd47211a4e72ab9c25b056555c62a985710742168aab7d2a503211c96021855b06c107fe39281fe8efb00cc0bd80a88bb70c245e941298bb604a212ac5b10b9508062b2829f042a165c42d877d0f5208040068254aadb21ac99a556b83da021c390479d8f3a112a699d1b311211ece508810915650a0e160824f0d1218cc69987b3050534ce3dc87c51a65431e84680cd00c1078ea8f90c7294906560b381e309aa0652ab4c1df032d55862b8837e82df05bcab0483b90761322ab3c29105f55596170878083170b440c5556397f219e2a91c6e30dc2548aab0c16b0051557e214842b25b611bc3748665036a41a42a183d3095d50de1e39436aabb178c2ce555b88de11b40de86f1082942061669080a4a3494419751e9a3d20cbaa92c7152a4917a61b985e908291a6634c869d0a8555662a78f0eaaaf030c20a555580b2206a330c56f0cc2150aaa9c5710b45554611e908caa9f2074210554d80b20e8c03d554b807a0e8c03c554986e20eaa40dc03b00f5108630684fd09fe1082263c4fd09fe1834263881b0841131e27e84fb098d467e27e84ff0c1a467c1ab44c78d5a131a8cfd19f0841108e27e84ff01d2108aaa3c71921bd02363c9808d044e057439055458c2e0952aa1c6af0a961712a81c0bd2a0555068e885312421029e0fc80a7043a1e4444a5081891242029f4c1d300d24fa21c1c489274d01860308382aa7f01ac4c0457d80d226b21c1c57d070554f63328472aa7714e429985a2aa7301a450246218c4a188437d55378cc21bec3128474aa6b27740348ae8aa67186c30c86fa8f5f183c076861d0f5e10928d2c10d022603126b0c0bd2349357e6b08d5f038d54be388952eaa631b6433f552f83ba5272a96c333034e1f6c3b092c0aa570d8c96845fd8baa17f2980c1d9260154a60ec80b50e1e17548d155278cae120433f552589ca1462a91c37121aa06f420a552183b201a4980d30101b11196092848108c94b060e992c0a35f46bca52551f8e1a4bdaa8ec37125a119de38392f7108e212444788770cee546e36c85feaa330b7410353fb87de4feaa8bc5d701664a62a8ac5790df547ee2c591fb294d498e93182ba89f3115427c844c80b7016c1c0551383b20cc2687c1d90e1e343c19854a78e0e529aa81c5db24fa540c11947a78a020c7c2ed87a70465544698080d6aa1f1754a65407980b201e296bc30d0e0a4efc96b550d8b6e0f52a85c4f30d9554262cc859b0d2152a638394a8a6b704cc6a39093211a4d6aa83c64b0d9554161749098a4eb1c2c0ee8207090649d2a81c8130f490dae1b58dbca7a31c349e8440b834a102a7b3c0e901ce3d9aa80c1b5037a0252a7fc303140153f65648a0506022b5a5eaca4d17aa0c246134a8b94062b9c1848ac694a70c0c5454a419482294aa7dc70d0e0630faa57cb25097a283aa41cc6918120c3c53050fd8a9a43f284dc54b213543be01990eea8cb1c24a32545383a6520aa1fc291287d50263839452a22b0a3c88a53b98cc650229d4c2cd277110ae330842a9ad300c46b452258d364892270c69509c14e76334939ca11b15f4846445d8a02117294fc6ff27511d8e23c8762a50b4a1c9424327864e4a7a395c1230e5550f6a5793aea77b4ef4a1e54f998ca317c25b8a62990f321c64654c9a9920b7c16c8c1aa9ef3ed4a7ace9907de3e6aa79c7090a2553c684e834e900f201c1a94c87890e321aa77c019003e01eaa76c49d02e553ae10f94e98f161f6aa73d4e7140d2fbe60c8bef060229c2a73cacb06022b62a06d40d21255396a728ff307223ffaa72c38b072e404aa71cb2309022c42a70ceb120360f8c7fd54df86e2351aa6ec481192915de02b8576a9b706d425554b9898e20ee41d87e8894b024c2528172a96f52dca5c54d986022fb2a16c6eb0dc650b2a6bc23d0bdd535623d8c2aa9a711ec60954d185922eeaa51d4a3187146ae38691ab0bf9533e0bd8d18a9872b5c16e8af4a7b3121c9ec54a1a94252928e7c25922953ca638691cf0a2937bea618ae29bbb37bc10a8ddc9c0b3ca473882151c093ca610c82131e5153362aa9416a99752848ec50f983aa43e2a50d1bd2941532658182dd15b1531e43787988aef15dc10742378aee08dc1074e1b8c1a183c70d54c58c1a18f2a61cad106022842a56c301295953065708a0f06022b3a9e7c70d279d50f657a8af108f22bb29ded3bd28793c6ea60821904263c6aa60cfb3042e3bf2a5fc2d9180952f67d98efd042e389aa5dceff1f76085c71454b995ea121c57854b7890a122459154b58b22163c64653fda7fa3832a59c5450a9a401aa58c03721d94a2e2d8808725160292a15c1d5285552be38693c4a95b05649be4bdf82b605645ef54ab83aa0b74a52542b83ae50aaa54d3af0b16)))) (q (q (q (ReplayFast.packedGroup 6 0x375417d8924928f0c3c0e7870b0962121c16e8959271e138c26787df0fb2251c4ab876f0faa22140ad818921960fa495d4921890e256a48ed3170549246e9a095129233027c683490da25e0eaa484c347069611bc1a4940f036a1ba425789610ca2047445b82a50f82212c0d686e111de17244b248ef83ae13cc97d896a91930edc86548b7868e0d2c23781ad281e1b84974891f090e246c29091d722f2138c272891d116e232448c8921246e169c012890891870af44774635868e0d2c23781bd0692503c3788417036a1ba425792e9090e235c48d895f12a6072c0ad831d09fa4d7405a80bd118608f4486453d839e056c0c342118d0e1c1435c4021a59e367a003c63506922ff47e9834917fa001c7259029084e3ea41a590231d6200d401085370a7a006c0fa910104da0a4476e8f6f01d205ec08587530f52551414e829f04223c4a725c3491d6200d42a78e4b27d6429a725c54f17fa0d2c1a490231d6214dc3f787eb0eb621bc80b8edd21ee3ea413e94c50d5e409a3d5c0ed011f0bb412b87ab011d2ff65fe854d206d2ff6758800700422ff41c4881a97fb0f8c044803506a61fbc3a280a5019e44ba4a0c16505ed23be86e9462917f0ba47d748b1a4ba049a444c301125518d61a28ffa800f0d141a3944f000d0cee12c82b505661ba4acb40079caa2ff445f9287006223bc458833b068a0d1c1a59369111225047258fb91f4a3a6ca088fbd1e6a158c04380070fca18d44b44e4b8a6e43dc14b9140928314dc1a2834b1f7643dc14b845091130d141a4821904263d3c812904b1e4652cc94891570fca08a444448bf97fa0d1472588ef0a6e0d1429e8069117e250c2d190070b1a09244a053698a6e14f49b48069117d4a1e29b801b03e9242e2eb85d512164a1c4a248918a9a171c84e8890a91f075416c94a48ad715aca4753e98dd21b12964c4b1080148b627783f8a34702cc62ac1db01ad258e0ed892da5921452495c34506920fec49588db868a0d2475748d591aa24b446d4025847a009249cc707127124ee83588490a2924e605a85d50b1a468a499c1db235524c62438954925f06ac86e48b98a8214dc1a2834b089a22e4225476385ae1d8a19cc1e10671009611d8024925b259c25b896292531c1c2c693e891d3257c49183092459235646a84bd0986257a46ac8d7096a2352406d203101a21e2465c09f2501009611f80249173045c32743ad890652a2012c8e9250e24b449985d5117202d41a28347225e009449d8701125e315449889391196036494c874f125221ec1d685fe919707348ff88ca927324cc49d8701068a0d2449585c11c9a394c2fe83e310f61d3c06a492fa25e24e445c44d386124c3a012d12f126622e4012892f09a624e60368bfd1251009645c95b912664a1c49685d5016a24e44988715004a480c40a875101b207348bc88ca804b1c540138021004a006c1db91df2b0924e60ed870d01b21d3c43d85ff0b1a24e2269c3490696138434a88cb094e12c426e84d3125624c4addc09f148d55de1a283472aee0ea2943c5ed2b75315605a81db01b241ac42490c518aa4af4258892f250e232aaddc3470692033420b55b9917201a447452e18bc6103a943c167250d1b3606686cc9a2305640e8870908f234444238843108a223c3e290e12182061c138827925c14bce2e091aa9387075c4e192f327512e2e244848717151ff60ac87fcab6f096417455b582da0252ad9c1d1096e4532ad8c4c303a24662ad7c09307b9114e2518452a50b135c9425423890e048c16692e4a81b0b5c5554c018622508a5ecc3770cd25032529cae515a60c0c5954a4397b2294c521830f1801294e1808a52ab5b55fc3379580a9ab535461b55ab89ba01fa1e8c0c707a142ce59382d715651186092847b02a242cc23054e3941e121c50953d9a7b2538aad4caff090e2c0a9c8c717272155feabf8eb4a367227c01a91b2ab4f05ec00155a589ee126422855a3806e0d4aad0c03b00ed567e06180bf07b1567601a85490aca41fa9f5d3eb20354ffe114908ca7d70f8c758537b85da4dec11343d187a21e1a85dc15b217546fe05a8477237e4acca8f539783a212dc28a47fd8d1e42ea1cfd3af108e1ff41cf4f7383b64ffa100c60f04e608027b6c66927d51e6e3cd933090b70dc4aab47f78d3e0bea31ac04d06861c8c390841f26590dbe2aa90f6808b0fbc7b68f648023127ca86400d88b2158c19f866f0c1a4e5c008800d06de1fdc39187f310de216c29780450c693db61f88f6d1eee11147644f6d82ee3dcc7b683a31eea050470c4f7387be567421b959f0e4a56847b9838901d23dd49cbc60d0ac6152c22c866f084a206440b872710fe4e5aad0c3df1eea05047bc8d371c31567eace84431ef956761f88f76ab3705047ba417787be1c92069c0b50a021f6c3ef87610e9e06a40a4817701a547568ea80d4a6bb048c9ae93a8a4d7073404f926aa9230c048ee528182b20c240c44649897a192291dd491213142ee0e884b7220642ec24a41fd8f5207ac30780e710a21c840fe861ca2631f7c40985d5016a48ec1fe446b8a0e4a02135c62304d510c63809130834311546b1845082d705ac21884a881b711ac1c340d581aa068406d551b8e0e1f6c3ee888f10ee546c33f5599863a048c3ba46318c6216fc35a5597836a0beaacac70502b6) (ReplayFast.packedGroup 6 0x54628a8c0cb005145360d38150a28312d4577513788524b1426c941ea25f056c8ce925b271d432e0ad81d12b1942ae0ed9194850b12e42ea8284a0d3133c28f81ad2589419e25f92f28aeb15d4a8a469985a64bfc98d4007800e1a6282ec0072abd1986003866082df001c0b7504b800e55ba814c0072549409e00391a4a04b001c9155023800e54220a9c00702a5404600394149a1b001c6864d23800e348a803c00726053fce00392f08bd7001c2f54bad800e2eb22efc0070bbd1a4600386909fa7001c8334fb9800e41a2014c0070051150e0038542973f13c48914625973e13aa24dc625093610d27d4c52d11553e9621e846c9e130fa41f78f089f13130c9e34f7186b213da2e6c1f90b993dbe27891c29e9f00d41a8494583b20cca108c30f0421243616d890c919312e446447718bae251237bc6f90ded1b0e34a86c283c707740f144778e161dc2094c47702513c4e388947881b715e406d4edd8d2a501a74bc12b2ae5398e38894fa87a317941e840c5800e0312725c31d25613886a3784549c3707448a64dd583ae4f52688c1d7253d1cae0f7872a8ee30b743b8418b83aa062a5fec2dd269d2e660e5937292d70b5c982496781861e1a369c1d90e8e41ac0e187dd0ad21b4c1994965848e0b9a4b0c7dd0665257e25e92be84470bcc11182f492bb045c174495b87c600d499a42a183c24a82111c223054125662c685fe92af13bca8343ff86b20ffa4aac159232d254e05a930092a30764a52494f85b61634460494d83b2543a4a5c2d92a4120361db880c929313c408b941c928f1c4c34a86c8842312f410849438982490a498c0691c4524be15a82b312571b84492c1ad21b9248e0e9806902912486123859e923f072c8da802483cb07948f845e78bce08e248bc70b260124362c6890c922b0b8463c485d8396367c26187cb24ae212c0a1885c92271ba4370892f05f503c630780f10c7524360ee890b8baa2302411d52710461192484cc6914c212f462e48d78e0a4efc19648d5a89e235c46a838b1c9d23be1868a7491d313bc36548db9c36388430b8e6291b3395c1c9901091af392446ac39307323fca469c6af0b6200c483e48d19d423f640be8ed4918707440e781cd13a9230638791c4917307548d78d12916f153c1aa48898632056c9bf485d8e06144a3e0c697227d1eee383858b21011ed60ea94a488eb1bc423a45418b0e42aa20ec367083a45ea257c1d72469102e18284b71a210d2e2a3936110b90b5616a82df09d50d260eb9434868f076c8c94345898644e2152c5d707590a1640987d5076e102c8f9402785ba4e3a012c30922a1006e8c78844800f001c013834500360d2c257844b089a040c468834b095e0d142268117117222dc1a3834b25d212bc2a08027068a099c22592cd0c5a009415e833916d900964608347069622dc23781ad095e503c370851f0de20d240de841711121ba4253811d0ca24ba4461891f12c213ac49281d702be093c15287c10f7639143da8913050a0bfc01248c3890e23061a3834b116e11bc0d684af281e1b8428f86e911821b244b348c1895e0d2c1a288b7068e11bc0d6940f0dc2147c4b2844b25d2113482e81030c5a0d2437484a7036a1a9437f88b911aa235c0e582fb11d122de25788b71186256446084af004e0d1400d834b08961134468c2990235230e4a4848108fe250c4869576918313b445c48b788f62482444c93112a51eae18795948a6f185c3d544af8a6e121c257853708f6256a31ac30f248512be29b84b10a82009c1a3834906964ba4a07846f116e194437086e90de204740da81ad037a12bc4618417090e24c44b0863504ce13ac17d8925049e242415288d90f8223043ea8dd48c6b503c374834906960d1c23781b5095e14dc24389610de206f420b893125d21b840d688c30a160d148b788d911820f7c1db84f70c96114414a828f21ba3e2417d91368a6f234429b894912b114de4688345068e0d241a5940f08de22dc37086e90de206d40d681bd12ca0b34257841712be254c469894b0a6e0edc4b384f311ae18d412692870c9642f42288923052a3e2486e888891a70f7c460890a8a6f1a944688347281e1bc41a4834b08de06f420b89530dd206d4257895f12ca4ba42a080270a6e252c27b83b702ea2554477891504ce193c3198f7091a313942738541004e006c468811b22124502468c4e509c6236c1a5834511a6114414a8781122e24ac27383470692234248bc345068e0d241a5891691a7236c27184e5068a0d1c1a4834b052e1e04469891792ba25ac4a892e9122e3a5a469c7811256236c27184e7068a0d1c1a4834b11a3234c97494631d2e230446848d391a6251c4ad4949890225924a2c70f0bfd236e24088da921b0d141a3890c91b7138c46d490d9732243246dc8db129d242e24384f111ad23061a3940f06920d2c23781b50dd212bc0ba8957118213dc1a2834907f5230645b84e303960d1ca0786f106920d2c23781bd082e06d437484af063a06b4370894f129225144a884fd02b61bfc343852123ae2534460890b016a4ac24abc4e509de252c243894e91df0d1c1a5846f036a503c37488b7049a23bc24388d712aa245412782fb124525560d681b522dd23be1a3940f0de20d241a5846f037a105c0da86e9095e12c44b288d912c2255447788431062)) (q (ReplayFast.packedGroup 6 0x1bcc137829706d632d417281f7003232ec15d426f83664d840dd8191124218545fb852b1b721bb437285030a0e141436284f707be09bc710853b04e109be6de85030a0e038c00f826f199a4f6464e83af06c6143c10b8cc9196e332a137cdbd0a0e14241c4826f07023942138c6ed037624849b0852b1b7214140d981910a061b94362845127b613dc1ef93690c2a2fdc6de82bd0a0e14241388e210c1209fc65e838904de0dfc7284cbd997a039c0048d411a9219bca58427187be140c283850901c6007c1c383b304e23274666cd79196e362a490d3610dda1b9422086c5036614ac6dc85030a0e06ec282819124d213da30ac615052e24849b0852b1b721bb437285030a0e06cc0dd85050d8a064427b8359086e32746e98d7919da374468290ef1b8d248630a8289052e15549b0852b1b721bb437285030a0e06cc0dd85050322334436284f7199a388429d8920999b14ac6dc85050a0618540d993610376064437286ed052e1b1427b83df199a4da414482bd0012038c13f8cbd19f233d4684924f19e532f697f8cb71a82339c6c794cf1a5932de004931702f632dc0a08cec84ff35f465e827e99a3070428386f30a120b9c15d915907561782666c389269e09c230ac55526c21bb40dd910d03ea005400c82fd0c2932f66a78dd919de533c69d46158c2a3146907895b847e452230ac1c10a0e1bcc282861505ca0aec44ed3b308a118560e086f3017634d2138ccd11b360e241378dbd269e33341cc8d7e84df0e241cb8c5084a314ac30a4009801214ac6dc825104de10e49ed8d4e84df0944137800904e2353c69f8427197a09bc9b0800919ea00bc136910d1a8233840bd8d2727f63532138c25104de4d8413686ed037614142848cdf05fa09c48db8555221a07d49b48015002e006496482690176368429f8d0b1b9a33bc69d8cdd1b220cfc02683dd01d205ecab58dab0e7a256a138c6ed03760bf466f825104da33948868bf7006605ec67d8dbd04e2373469d8cdd1b220d0c07481ed010e4a7c8dd889c99f709bc1368427221a34ec6c893fb1bb1339637681bb05fa0944677827184da15641384cdf84a235f42ac826d0dda06ec17e827084a309bc9b085070a0a33ec9d98cdf17ee0a0467285050a0e09bc9b08cfb2766337c5fb82811aee18341a18dbd0a8e09441368d2b03da33f442887e5221a35b444f8d7a99fb16c46bd4cfb801234fc1408cf499bf09b42aa826f03ea005496491b726c244349b48cdf050235dc6648d6d19ca35bc9a0834301d2153c02683550fca55ac6954cdf84da155413781f5002a4b248db9361221a4da467c8cb919f6337c67e854f071e0d543f488651a12153c35783ef04aa33ca137c26f1ab909c699480ba801309bc138827704ea002413fcd0b04fe33fa004c52b001236e2138c26f04e209e46a98d7d084e4bfa69ec393260934d615d82e4857f0054925427f86de35aa138c26f1aa633e41b78bf684df09fc88082bf04e209bc67c42bf84da0afc2aa81f5003209fc37681bb05fa02ec8808d3f04f633d213fc26d057e34d413f827d230e33e269ac2bf04da461c685827b1af90afe5fb827f04f60afc1b58d7c857f0af437981c103ee0ae437281b321ba0afa295c52b19fe340c69a81431b6934d668184b10a0e14149b9845509f2038c69a852b250e0f7c6de93731aaa4b3c3f7875b006e354c0bf810b04ea4bcc69e5373a50e0d6469a81c50382140c28381b3037632746af526986b249a29b4d369006e00c465c536999f600bc665429f853e5512078c54f053e03c2964c5070a124d32295d287259214aa9a6c571070d4c1622c9305269a4caa295cd350a5635723cec5a5049201f2295cd350de607043ce82b90dca06cc29552cd838a07040d981bb2599046e01c811a8f3b4da425885e126de154c3ce536983ee0dac2a885e0a6c30dbc67f534f8a0e1424ab0534199920e3c6b74cd19b0e0e3c6685269993a36d2628cc510a0e14246c58d7f073a49a4665531b896a283298bc03702161e5c1a8530588b242da964c35925914c0e31e852d215d4bfe66481411af14bce25886ed0dca1b24a1f52f18b16163c5094925924a299a967c549006e429a69ad2cf06de34d41b785550962141c282910d03ea006427c52cf99fe4b3c69ac26d052e0a2494384b10a06141ca0e8c9d1ba635e46a48dd1249e34d2967ccff0962141c282910d08aa13e42ac9328a59b357c66a813f1a0933060a0814319811dee0ea877aa50f4a1c6da85030a0e4b7295dcb05096a2bf2958c125095d4a960eb82d70f994a866428a75096a29b2642c4b7098632123cec79d08a94a7e025804d0a1d4a46592863316454a1e6e083f119d5327e25f88a888a7127c229467d85ae19f2492cc9f1491244e170891328760adc36f8924a20b005c8825257a11a351a648cc9108f64fc2648d4dd1921493e307854b0d5e16c431e887f0f261ea49bd472d8a9e0fac356872d06ad33c62a88cf0a46b1c14a56522b8bae419a8f8c4bf2485471638085c1263946d639e93348ef704943bd495f82b6257a8d7c4e3283945562409154a34b1c342ff519d816642aa897c4bd225d46560d785c89197073426288ca9233130448c4d1d80be347286cc09f21b1464e380863305a61adc92793c2a31f05c43509418a2df12fc88146c78e2e1b1a8abc84f0fc2) (ReplayFast.packedGroup 6 0x48642ef4453875e18842298d8e9df7495c7b64c638dbe1bac3034a5f9df6085c71249099212297c53384b718c5415e57b8af10986281280dc197033200e48144ff1836a02547e940a3806a028c7a74fe3896613045064fcd88ca2b72728c4bf1ca12efe1928fd30052071c07d82ba8f4f02f43d34b4595ce0b245df4129981e309c5df8c2f02522d12162cae1058a2afa7d5c47915c13e4e58b847b164933be2848cee9ee32b845918acf141e3b3638594ac9cef2c6425d8a0e9ca3131450746f38de654f42a14d6d807a5532096c12d1ad937f657382dd1655376e370939e9bb30ae415d828905d1374e0148dd181de03e42284dcd851e11426e3c2b92b6e0aea6e2d17702e537067e982e69b7b351c6d74db986b253226dac3dd094210026d7c35925b936ae16f82d914ad368681186249b370de40144d97890e4fb26c8c2df05b230326c7c5b70d45362e64e8d270b45361e19285431a121854a124b9589d6121c5ca4d7f95ae54bc5784c458cd204cc15c82891ed92f06aba8c9c86ab1fbc1aa4b4795fe2c0c3958ad88b9b2f045748c45189217345a3449b893611426bec56f0cd5328e6518c9517f6375c5b24d7ba93630e2489c91326a125e60e989789a37342415b4d159a3634526bccd09057535de08484ea9adf16e42a14d6d885a11ba6b5c42f09ed357e1ac84509abb18ec86d4d57a8d62d926aac5e125f9354e5678689164919fe383867e995b1c2437f8cac9a9f1544372864e9a9b1b9431084509a4f15c4a9e450386460ebc2818d26837f1bd40df84729a9316e43304d459c4e0e647cd4d418dd235026a1c4c328f535062dc8d089a7f05a40e380f705f5340e00e8d02914704244514d3b878a1e1a69cc6e5221134d60ef81929a5b34241d74d2b858a2b1268fc1d1039a264261dcd1f1875349e34d854288d711ac3328542858319641608a789a3f11ec617426384c60bec34f85429a3b4114338904099eb33d46fe81431cd1346e73b8ddb028637aa68ace771bc1244e48982cd1771342e7138fb3072a3e8a684c6670cc6150a682c5b7075d340e0118134838307046044cfd99fa340c7f886731fc5340e33886751fcd33fe9e9810a8c570a3c3154cfd9f2e3e4c3378f8e840319c42a3820099f70cfc1a08fcc99f31c4c81186c499ef09f42754cf5828e04fc7764cf39c463b347c7447995ca11e456e4cef826a071a676c54920fd33ae00c826699cf44749ab4b8b971613aa672c093038d338601987590e86466a66fc6b30d62411266eced108923eda66acfb908dd33469ab956b0e79333612485a48e8303a40bd80330e82000a133c61504cd332e0f581ed1de933261d385a504920e9c03e4537a05a3dd47a28fd70a6e406a161cfb11f161acc7da421f858607e410f4cc182de0f2404a4cbd86421c6c31d4a5f898612d452f416d82da32ee0b4802898b7146c28c81ad2615244e16282dd178d21e67cd81431db50e36a72838c904304ac08047b1890a54ba395d15725450e7e0eb806f073d087e10f94e9040d12563308680820f0964489404f8d1e074424394f3108620c443c834102b6125442290e10f8a211c3de831b0e1229ec62d82f505e64e8495f8089020e0414395932b211e208402787b12236551265cc429286d32de21484d7260d301e0628238853f09cc14f45e5836e439c7d585e508292fde2a39070975b4bf409584349757153c8b64ba784f245fa45bc8410f2e22da212c03908492a0e7dc81151a3d24862438709274e422ca114855816a175494c479f83c2459239dc0b503b641ac43b926f234900060008d1c8df700045d34575800215d2135c00104d51bce00095368ddb000468a462180021882372c0012a6518ee0008d388c4b000442a46238002419230ac0010c4503e600080f88a5700045d6450f80022eaa193c001064d1426000917c8a0f00043cf45058002449a281c001217d1096000908881df000407743af80021bea0e3c001038d0dae0e7830123d2454a0ddca83254106ce33990ec80130b74a9740019b6a00041b584591b5e00041b581bb071600242958db9087210ec9ed8dc51a8a340c30784812961000667583af1b7a143c0dd8549072e06cc01a800106aa1fac3f3886f0e4e415c21293e70a6235748e88427051237149a28d44884b36f428781bb072e152401a83550fce1c9c82b8d570fd621bc00081b30012109c6d0866f268a13ac1448d42875f06cc284873b1b2d0dae0dd8363069a140c2838c9d075206cc1b58555226609248a4436b83760e2c68d90b71b8233ac39187e521f9094602b920e8377361c1288dc51b8236d42a5836b037636ba1b5c2511b0e3714306852b1b7233ac0d993e51b2e11642228d0301d200cc1b58424870308549ec425184a2361a1b5c60d001214ac6dc85030a0a208440b875b10fe425431d94c502ea4eec3528f7084ff056cad9426f875615c42cf41c58a6a167a0e0c47b180d06ee29584371b7106ce1378d5d1b6a06cc0dd86731b8906ce13781c5001213ac0d98147259906ce0e086e503661bcc14793f4838b09bc0e086e503661bcc66a93f5001206ec66e867309d60a3c0a18cb8837714ac6dc844704de07140e081b3037609fc6af8cc119ed09fe137852b1b72111c96680090a06141c31281b303821b94379829127e909c6306896884df070430a86ed0376))) (q (q (ReplayFast.packedGroup 6 0x528c61987fd17b52fee19983010fbe2fec42591029d9b50ac0318fbf25ca4ac47668eeb14dd3fae1c3853925fa3fc47e8c3d51ddb114424c8454878b0684174829505ce0a240f9842706b20f125dfd4a50666502465543c58076037c039823d1df603741d483fb211a199c6ec8bbf02560f141c3853b1c4137162138eed221a0a248588dc49ddb36d4299853f21ee1272731d42b148629047318eed27f622a461d90a89e7b3f741f88ea09d4b3fb47b0860f1d493b6627b8a41037649ba752cfd11fd63c1c79e8fed1ec23b647528fe9067e158c028854b03d616c4073803322f544be7e18f3b1fba32e47505127a7e22f6c1848c40a173517465d82f68e83092406787409ddb018c5208e63247d312e8978c0f062229220d0c427007644cc03b805500a60b9c17491272b1e3114144829503e61bc46a09263049606846648dda834344b488281a0988732cc7bf904d116e3bb253fc32505cd068671081a0884b197c2124a3f989631246028c432172312c602830f14b5208e9f88823147e29fc1818a4ea28b30342c68c0a97e72fcc60e830114e944be186830b14cd437e5308c5d225e31a25ddc30f23d12d065dd8b4103f22b82793ca8b1486163452242bfa28a507415f4f21a83e40da761c60721be5102742cf271e423c9476190ef1d09054e0a98606a83f3ac476f903921de40b2a0ec039031e063437d54199ba23882a0ac16f21d9375e6128b431866375c5ed540f9826120460d4c3b8b8230ea638c11720952fd663b848118e11d06958902f1d6a1d047714a7797aa29145fa848114ed2fd61878bf4a81b3b1c76d8cb91cf123be4778b7b144a0c3c5cd54078d0e432a829c1d720a6440a477c8ef183a0c4452548ef861623ba9fdc8a929a54fd62718400a7e3291452b52e58a26211c3b092e4a49706d4925449d88aa1274228426382d2098a95bc32501ee4ada9edc6f11a8145ae05e920281f700dc8b540f781ee03ea69ac1671a694d469a893da9a6b136c69a53eb85ae2ab29f3c5b507a94f7e555952f156106862288455034212649ef535da6ba52d4580858b1605127624e843498fb31f42408c8ca1131c3c4a94d058e2e42222dac5b51a09339e2d88ce6a7cb077c8b2534785aa4d1c9eec2dd28514d1ea068ae4924703cc9a346f38ec2248a300c6010de54d462c8935118794f6e9a88ae2a4ab1b5c92a53d5837e11aa696c3251a593ba67ec8eb302f63b8275dcebb02f63ba2695cd2b16894d6e9ea935b15c54f5616f957ca7a72ba42448b02a78714e429985a0a77f52fc57446678cce19a468483c3070d4eee16c8c40a7430754485539f9dbe3ac40bd8fd699c305ec670538faaf209446848dd8a6ff55e41ee50b98dfe42e20e2c53b03894dce1818acea6d30c3c5e84bb5976a0c045194b3b96ce0c2459d446194fa118454252f1a5e22a242c88a10a6c74cf414d53619a1a10529aecae918921634623535b85ba2c9a6c8cd9129854d462c7858b15c94d3e538858d14e54d0638590b8a6572c0c2408afaa62f3424812530b991e306c1878a7293cf27b424089e6a25b006489652b197e22fbc2c694e69b7b35b4a2483a31b79493e24384ea83ff039c0ff524b835a06428aac47b2561432e25b90caa1730b748aa4cf184ee493a444c1cf111122461f78890801b0e44006439f890a0e7a45bc037116d32162608c84997300d49fd47ff807e1ffa34dc69b249532b63838cac8d3b074485c428d8d3a32e206dc28d19e1017e02f80da836307dc0d840d383a6034a48dc1cd123507fe0f581fe9a6700c469940a78596029a444c4fd111122462d88890a5ff0c749ae400d8a8e0032046c1ed01194bae38392ea88c3075c23050b385aa42ca5eccbd91a8d18c638386308013120400452f38cd24d6a5aacb5514320c2459b512785ce441401d91331b823762805d127098212fc16c8a149f8b0b7c4ec4fbfa1d240da7b4cf2f1f2a16c46594f599f7a3efc7c78f59249e3cd27a0cfc51e82402c804924f1ed14b3e964853f1c414b36228845509b610d26dacdb507f54b261fd83dd2543135c20048a38396228a5dfd2a9177d4a7e0ac92bea4df40f47a38f77249e40fa934d26f24d142a61f990a90a294a6639093629aab35542d1528787aa0f5c29c801d041d49be16c82df187149a657082dd16453b3660b8a6f17da3b3464452519f6a3e6c1f58fb08c43188423840fb81f6071a3f1c7e31481492e130917699d733ac0fa5219940a2bdc1878ad6a2b338941f78e2e8fc71f8c8ac4a8b9516486255ccac715720b1c5694a8b95160c3c1808ad4a4332854a7f8a0285072afc5928ab116460a0c567425f84be0bda8f4c1cf234b1c1492848978e0a4f7444b519b95622c941888a0ea2ff11fc614517da8c213aa8b6c30117cd35be2ef8d6e9ca71b0c0b94de79ca6379c1f08df09ca70fbc1f18e52a2b32f4c52583091839455e505830f162d126e24d8454971f288c5bc830f171d454ea979127897e130452c401b8e06006c28a511d9cae04fc770404f896e013a235c46b075d43f638986c8a1db024c1eb50e78b36150a85fc6af1cb9423e0e78332a1170b3c16d84eaa1131a541d7507f8dd61b22070c1df01c141c67ee90659d420fbc7e14d498dd235227b6c4cf07a9363e71b8fd707263f3a659c54d29e2171a282ccb31b1d06c60d885049b1f) (ReplayFast.packedGroup 6 0x17e1ae83a10b36180c02f4379800e111469542fd9a9211b20cdc359000d017e6a484732a021a02003c5990b36180c3028247047e0eac84682fd000e2264a6493472aea361c29f83250756180c30281f11d5e16d42db866b269a017c00e82b307ae0a441478eec800f001c92882fd075616642cd83890c0618142f88a4519e64b741b8819b109a189423383790895066e003925105fa17c41c4824719e64b7452285990b36180c3028a5f1a92189481185f116820de422a819b022e4c2c2438a4086f317c437283c30a85001e17e859b0712180c30285f129ee291467992dd000e408c89f83c308d5001e11f83ab05fa53dc96e85f107122914302859b0c0616640038371109a11ac1bc9575078629dc01f90f50222045c01483d309ed0f0e2d491010c11001e2f8838907560bf452294f70b36180c7d792dd000e35246d040078c0a180c2cd859914be53dc11f92dd2aea0de46a48625000e13dc1e1879119d641545ca4791822e4d8c22843c39a72440421c81f108e206b482542fd880208fc1d5908d0b32166c3018605048e0bf444c9347064a55d46c38e9707f616d41e183cb00be0acc12c82910ffe4b3a17ec4ef0f2208fc1d5908d0712180c30282470be2291417e4cf39f3a38a47de8e9b11223cd217ec3fb07be16642cd83890be23dbc9508b411516140c374917705fa4454a1f81b508a229dc23393b30565297e19185030dd235bc30a91768f2313bc11f83ab211a16642cd86030c0a0fec3c883252aea361c29f85b507860f1c333805f002a007c1598435287e37348c247918be218143018389075612c41238791148a0fec1ef85990b360e242f88f6f14ee445401f90f504da04447ac8a5f0a861a6c5a08cbf9482121c4494b419ed23e1252fc53f0796366c52f4a779a9a114452f8a770a851e461fd83890c0618142f89101287e29146a790b10f2129166c18ce31a52359c4488cbe8f23091ca15862d0b32166c3018605047e160437285430b6a4214328879119e6224e52291268c13182465992ee8f23519433c8893112a212c3c887e1043a0ccc28a8b409afb0fa47d34d2b9c4e2d160a08ed0929b2d1416c8d2a86ff262456b8aeb129a2bca030c06106fd297e2a18d7d0b6917662ec869c8fc7516c3f18a5f22b20fbc10b8f009b8315c446a4d7b882a032c9074d218c76150a2bccd0905710dfe9ce837f1a4215e415c4d6ba97635ec6b58e029b7b38ec1098f04819b17b40664d7b842a084c7334d6b8432084c7914bc585920b7c5e24d419c523eec7ce839b282238a477f8fbb1d363e7410b959c819b033411c4ca1932a0b744c34c7f957a0b3457a466b937215dc1e8866b1d2e00a23f1c7e318f7377410c82131d0d2fee1648bc694ff01a44f44a7788ce16d24b0ca5f1f3d24ae236892b08dd19ae1d785750cd5000600e801f29da000249ccd090569208ea128734903715242a68fc08ffb3cdc70482171de51f8e74e8de1042e39f23a0c1b7047118fe84683aa8c7301a40e989388a4f18fc29386388c1343ec71245779372178c1b88415025a0eac063835d005114262758487156110ce8359062841b0b54219420ba1261bbc236846f0af64d9a098d5750416423410681312a79118603489de88b7175c9204433a7d62bd2207c01908690f1638d8c78855b4eb46bd421b9a1a103a0d0ca7f084e00ec0d0824901ba08f417382e9052a07cc10d8cc90b4a55e40e283a5271e4d847f88fd105ce068411e82e903e6092410d938f052a0a2409581c519923bec2138e2084370b9c0d0823d05d20a2477d81f3052a037c06e84270076086c97394ef103631fc6e080590a124aa4ac786e90de234246a09361055a1c9424e42ad878e371210dc2e7034208f417482891df60a5414e80df0492109c01d82bd00e642e482583c50436475c8ae86fd0dc610ccaab83631ada0ab40318a8b085e55fc11090351046503c3c681cf12c110ce0d0821b23ae1bf48ae803b01be0ba414a807320960b9c14490b9047a3bec14e8249084e0af4156806314862a2c21782210f1621d481a91ad14ed10be5458a431e4e1634893421b878a00ec0d080df05d20a54039904b05ce0a2485c823d1df60a7406e8249084e0af4217834d043605bc0e3811d1fe20ed415684330d962904731845b1b7a121c23d8ca088b729048a987e2886712c426c8e6284370f1415e803b084e068417382e905120a542178d6d01be01cc82590b9047a3bec0f9826d01ba086caab93610aee50b421984f701023b64752845b1e7a31ec7eb421b878a00ec21381a105ce0ba4144829501be01cc82590b904da0a741568ed904361b2a156cfd71fb63b547ef8c931eb9086e0d082e9078a00ec06f829500e6412c27b942d057a109c1738289085e10dc258942b217208f477d81f304da03741248063043604741568ff127ce1bf47908dbd27b2326c23094a325b2375a230c33311521f746ab8ca310ee16343b8421ba856037c06e82490076018c0e394151a8237640fb846127b2326c10d878f0f1a212c3ee9103294a528a230d57b0e8110be01d80df00e6412c85c8389047a3bec0f9826d01ba09241d48363211a3fac1b98dd108a2115424d8029083212c41e88d090a8637643048d6b085e047436286fd08c23f5c96e95ad2b023f0ca588ed488c350ac0318ecd25ba56b464d846117f6)) (q (ReplayFast.packedGroup 6 0x130c5094e2d93f6027c54c4e2b9c560a0413c8f5e9c573b2c13b8ed69c53136c1504e258e1219ea70ac3211a0a13648a14bad9426027c4ca4b718a764ecc5d64a2396e22de41808a229c130bfc5004e0780d22a82701c4f3033137de0db81af03210aee49182ba9b071fb49c383da92f7284c4bd8a89151a287c0e987012a2d25764ae819897cf4c445f3946914cd2f9e188830517cd24964928d8326d20bac18489249beb302c636830f14c537761b18cd69baf31bc1888a649b9b175c42c4c4b98960aea656ccad0e061c3465845ef8bde0eba063c0c722a137165bd8a4b060a2f4a51dc2ff14752f3e8219003073639725dbcd2d05cd2a6e7f18e76831f175c2ea8a9a831b063c0c681c68bdf06c42f74a3994722f3c1848bb69b8302547dc4dbd810e34ca6dcc33d06863fe2313c62725a536aea8d87b49b43301c1254d9ba86211926c5d2ed165126fe03489be9b0745b46074d4f9a9e52926b7cb2526e62b826b5c58d0bf51d062c690d0894b1a6c17b85eb0e8103f607e84a49acf027c06a4d4fa37a17ea6a4d0830ad51bd68d381a088d71ba437886f508d5351696886ef0199350617081a09a4f033437786cc950b27d404f8a849a2b305ca6c8a6e99eb0b6416f8c24947f28fc2e34cf3955227f41808aaa99d7280c04f898699bb0bdc5454cdb8b6216bc79c4cd9a6da00dc0188df4998b1a443624ca184ba24e2304c60919412ece570830d16490d2e306834a85930b641648bb298f739cc10a8e06989706f40f88ff09783331466d86af19b12e564c3923313212e3ea3a949312e52d066258b8e94ef261c4b6830f132d297e25f801a948b16c49b64a3fa13a0d4a0a9c71302a527be0de8ff093d31ba42bf4961a81a3b924a2caab158e0c1c57345038a061ba4969493180d238aa335c4b11b2d1886261931a83830704242917e85fb306c2438c16800f0bf4003866b047e42341238621109b0e346c842fd8cd608fc84680070be2501467980070cd608fc84694050262091c3108c9d0e3245e490382492a4a53dc17e47e3847e42323c8c6410c8e150a335c66b000e0ecc1238d91289a091c33588990492001c3f183b30e3245e490387911b224d1c19d8fc915161ff627295068f2331eca648609013e36aa335c7e3240e1c648bc80070766091c11f85f10f223504124866b27a62bd456b8989152e281404f870b128a1f7c3a78dc88f2335ac33587908fc7001c11f82470fc618843fe8d91296e51323fecd6b178222623f1c0070be218846a0866b296e1e464b087fd0fc6206c1a787e910ca42947178f01042e3f02335c66b1f3e0e74712466b872e0e647164621800e0eca2e4c691227d10ae57a848115d90d7e69385430cc21882003c35f221a0d7c123934729ee001c38c851909c6091c1af93470b9254948bc842a8b9335147d7442b848e23bc2f88b4086bf001c38c8519099e138ca9285c9035e45e43018247047e09241af8131211a1054943842b088a0eac46a8eaf05f910ae00387190a32133c2e4823f06be138c30181af211a1054943824708565324abd814319ea34540a383e91bed0d7e00387190b9206b41af82b3051e0d7c00387190b9206b415982472a4a45e4215946704b219ac5458143028e37d2335c14305be051c4498df48c130b647e245cd85be224a215cd2b1f5d0d7e13680070e32146427195250b9206ac8bc8247049217c444c835f088a111ca7b828f1eb20bdc6a28b41151610ac0348e2f1c6238546788e08885725c44f7435f848e22647d78247113234aa17ed535147d001e11f8247000e0bf4392835e86f34d841ec435f86be3ebc7df94c886bf160464e957511321554a7b85a31b82173217ec2fd000e091c1af8553089210fcab885a30bc215bc2368c9d221a0a3c13682b511323d621afc2fd000e091c2f885550b4615bc2b888d51b22235467984012506327217ec3790aa6001c2d1856f0bc254ec3018605048e0d7c17e8899268e34b415c82b5204a06f409782591982255c39c42fd86f244341bc82fd07ee001c1af95710aa6091c0cc89571f5e168c2b78d8b055a32740da928508da3ed420c842b1b1e236435991708857437c48488a885fb001cab886030aa60ff421b82fd070b32747d74379800e091c11f936f06f222646c8957511aa15c41c285a3003e1544710437988024abc2788555000e168c2b888d5080212c41ef82470be233cc5a082ad1152520a02fcb2315c20b4c5584007848e08fc003805f113255d41bc93d9085615de1ac85c5299110ae222944b1ca90de611f824700be2264aba800706f215dc21585c5a06e3ac41f890328aef001c02f823f048e2264aba83790c0a180c2cc859b1b0e0c949a385770b6a1114221843705360ac46de8e85042639522bbc00700be08fc12388992aea0de4abd800700be10ae1238db886f336bc1bc824724d24d1ca45950720160f0e0a38e5686f311140cdc147028637e202fcfaf00be001c1d085990b360e2411f85f127b2115c098842b0a8616a47138fa31f6a3bf485b87f510ca05047688cdd088a152c7d886ad0b89017e7d7859b0b32066c02f8379000e0e841e186091b5d0f0e1ae8247049215dc82e884d07ae4434a83912b29160f0c304cfb51f62119e1f88e9887870f0c0dd8fb08787290449889e880bf0de4003805f1b5e3e9c7da83e51f61) (q (ReplayFast.packedGroup 6 0x28e05182490ade04d62aa859e8147332475782492af200e41ea88a708763efc2c0846d27b213641228fbf1d5e0ed445382d91e7230ec21d9031202a17ec22c887b183e379c59f403999920fec37c84250646028c03981b90072332406f80dd04920714abc95af07ba071c011813523da38842a8916922923504a1f89388647092429540a39a8e1be42128323037200e41ef8cc901be037412485a52af256bc1ee81c70102198421c8469235e323c12282490b4a0e24abc8cc9019e068438f889901460d3c17584530ada535a1a7c34f1d9e3e1474a8f3100663bfa051ced31f2a3a7c0bd80a2869f15341a787e50fde1e4c3a282271e5e3a2c3be8ec4844f16c41134661849255e401c8cc908da19842a88450884b135c191ccc9080106e601c80df064206e437381a123ae10940c88322884b0c840d0832516d900e6212803906421b9c0d091d721620c8e6d88323064a0c844ab8899197e354201cc245007114ae97393c307b900e606f823d04a2068406e80ef084a00e437c8cc90aaa0a3c20083fb1ba624e4295809319de19849414005806a001482c40a39f42028c74f452b9b6a14aa6e9c24927860f2c0398028884b332406f80dd084a0c84192932516db2db46ac46f981ba092420a8d4b199a1bdc06e841500ea037c03986f91992374a621c245034100860108d988ee3525c3b846c38c961b0a1f5c3eb200929f6371907e87d70fac7549008901f203c5078b25162210a4621480f901e130c25b8b1708522c7a407ca0b142a10a431040d5a0da03521f5c3ed07d63af228fc4cf085241a428f86e9101d09e613c918c88ff11fc53e4c35986a39f275dc1cd013e0612751cae300262c8261dcc3b1e7132e69d28a6496e30f8c786400188a213645b88000996305ec65c41978b1e32c2089c5d723f504360ef8197021a044c51d4e7b9d4639ec75d4ea39dae3a8c0be8fe0998b1c546624f698db21d5a7b0c55306c13d660ef8f5888e310dc2384f5993e606427a0cc0b14c6317c3d58c6c9e7b29942408a5c9e730924a6a4ea5a0ee4b0a6f3c81322d50aeea3882ba9477401c0c64a23968242f45118ea5061628ea24dcde709353bae7758a129e0f4bc45028a650b1a298a100cf911ec23c1c7f682011fd13cde72d82192081394e9c88e529d4b517c524469ba10a1a6a2e5c54b0b96427484b4d4395e2350c6334c5d981231345a48a6118ba3a946344f35a0863d248208f7919e23f6a793c4a121d93c8e9008239019a511a6dec54d1b793bfe0bd911e9d4b02f44444e478b16546a34dc69b0a8535369a891449a8716442c68c64899b05f42664cd98be64e8a659c1d503a62752625cb2115fe17045924c43897a130c58c463f84a218fa071c0e312c127a68118c6292cb136c0cc400180020e1a4b0c24705d11d5630285b48ccf1c0c28b44559a86510a225c1cb03ae29ba15dc6c513d23312131c7f30ea9038e0f989650b32172414a845108aa0a2413685f1057a0e246258eed048e08fc30286031d4a0b9c1d583251df61f8c6a684350576150c071801f04c616a43338c4323de32cc4b0932b281e279c66c930b16aa3c842254961ab0243344b08e511c8e4192728ceb71dca05ec7ee4cb39e823efc6598e691fca391e7908a8a988756940ba8c4325ba56044b0d0f11c8e03ec4b04c439e823efc6214c4b848e312c75287e3075525961d98d4112c9312e123828903e6312c1734cd999b23cec2d88fdc9c8f44bc7b28e472001312e9ed8c4a9c8f33c479f4cd99f8633647ee4de59fb240fc81e8f7719e23d1a24dce4d1c8e0fa46f242bb864a0ebc24d812b057534ee2a4834e84cf34ec1334c8f89de11521bac015003e0dd2546d2b9151a323a35ac6ff0d6908261048ff297671bfc77f4a8197662ac2332ce511e4628520ddc665037629bc54384b9150132ee17b938719752cee59d8a1c951b4ae454684c1195d3c8e2608b249e4301a43e14c8589b6522a5fbc2d929a10dce1b99360812302449b04a2d9a1211ba4e4c9c928f925c610a8bf68ccb32144b840cb819628b21bbc66506ed32b62858cac9a0b0c84682441d8686107239dc5d50e75088e36a822291631c3445841fd84f207f2780c1cd243518ae224862a9dff12047cc4ef3861a464a6d7cdaf19393bbe2e885d310a13bae58e84b716453ba61ba89169db327bc2bc437586ea3a12766c6e3261137060eb85169a1306d40de8dc096df34247664225810e4cd45b782249907005c641410f822a043c01448d191a23ba2313c0f320be189c1324ecd93de0ada5fbc67117ed198e29d8663284911ae370846a9d9751fc4e4948099172a9416e8a948a134d1c28493de99031304add49c98ce619d4821426f84de0eca4bed1c108d925c66408c8a86ef0ddc23647c38f8625c44e4830112f939f6a178a4a986b30d473e8a588de71c3c199894b0fb6069c3794ea59a820b9a0b1c163012930d625d84c51869316e74e843718b53a76236846f0dc240aa73ec4b914a1234673e88d0994b32944924e9b80324e3429d93929d0f13ac2408b929d0b031c20a4d3b8646099248bc029018e34ea225c0b3122d03d622580f508693296244889296730c0459c4c8b991612ec6524d579aae51aca364e7d82fe060473c40f581ea115273bd0271bed398e36b91aa9c6338ac7f38eef04ea3e02717cb2b1646) (ReplayFast.packedGroup 6 0x4c64438889b0bf219c435b4001a68e226415e80010a7e14d46504001a68e0af4a16824901ba01d444c8e9700e600a49ad80df002207cc6a880010c9606e2000c3b5268e07cc15e8cd304721a9444c939d04da0e2415a8291051e1b2c2588001198a1a44362854324d250ac37e85a907a20f2c1e9838729924ecc8818ccb108a2124404887702fe0d341f989c9167e17fc6c0825d20720e0478f425d8a4e21fc440872712e23bd41388f1682ff55fcac090f11b723604338852710fe220442887270c1a25c478b4001857a22649a38c99273a4d7c1b9857f1ada00020a7c25d0cc5004e37082ab04cd00261c182e729ce0bfc5f8843313d200243fe8d14801328941808b3707060af417f85db17e6121c00989c7049250b45f7890d00122fa442d8bea802701a40a7817f002527a6512843306020e0c15e8bdd1ba21ec468a47fd8bb61ff45f9443387060684a738433256227a460285a500de39624f4c5db17e60bfc67c942d070610cc9588bef17e2539c15e8a250396359468a82fd015627a46094d658bb645745f94cf988662fbc5f894e7139a24a431c8c13182219a409990d529ce0e0c5f88433139a01a495881a1180a16945f6c4891ccd0e0e17f85db17e6192c1c14b378e0e1c2c2198bee87072fc451281cb0bb62fcc0dc8cf904922fbc38394e729924ac41c18b3717da4e7415c8c13115e018ca4a4bed99f2092495894c917de539c1c18b3717e21c1c5f68d6517a60c6c6d5823d167a04c42eb8c130cae4fe4a934b3797e228941808b3716e643e40fb939d17d50e0e5f88707144a072c9ba8d97060214ac59b87db111e0e0a6d5cbd30bb62fcc365868f1b5533e65f88a2529ce532467c83010e162cdc1c4848900de01f40a7817b1bc133e6a6494e70bb62fcc36584b117e20bfc21989cd17de01a44948d9718264e740fb95830f1e212c86287fd182d2fb62ed8bf303720bfc00881f32292525415c4b3797e22f746e98bed138e176c5f98cf9166d2fb62ed8bf319f22fbc36584b117a60b744a894e70fbe212c5f64dd38bb62fcc36584b117e2374c4e394e717a60b743858a2503960bfc2ed8bf306661f7c4258bed02a62fba5f6c9290c7243145f58be9064e2fb26e9c249166f08f495894e717de2fc45e982dd0e1628940e58b3706661f6c3eb87bd111e070c6fd952726ea55d45f54dc58e1e0c64163865926262542512ca4b144a37445374b7380de0754387858f29d614aa512c72b17e10bfe6e28b73147a0bfc5124b7386020c2c5b949e990b60d3c6084433849227342ed8bf31496072c5f88bd3060a2dec32595070ffa44fc2588d1505fa27a4a79823f180a2124a738b3d00de10ca6cbca4b17a60c145bd85db17e61ff49ba8bf10be219644898a4b17a60c145bd85db17e63454a8384b12562365a6e8c5db2a4a2fca6d8c0b3080b1c24241806d080936ae26c8c148bb7176ca2b8a4a8bb70c3c2ed4d5193de4f6c15c4d3f800e16922d0c5710742168203cc011074a01e2038c3530e7e1fa2005c071001634ca431c79f03411cfe04390730e7e219499880a9061209522cac5450b2a218c8524d219a420c441878aaa9a4327f41868a028fa31a2418495b0862b1e643e883149a1347544a84d03aa1613cc880819899ff4e74846923a8673334c19c934699df472c8834cd389e6541a666ce030892542a002c54d000931f69518487228d30ee36086bf0dca348233cc70b0cf1307e701950b0532461a5dac24916db01f40034b5980d6262a5aac58b08a50f762ea83dc967f17542eb8b588aaf14d4298855688d300441a1c03b00f109c61a18270864f0c9c23440e38492038a3c4c4851e251be61db91c88dcf0ed490946619092069c8e3456d8c1e039c67f452b85b20cca291c1d50902195c16e937888e71c042e085fc88d30dc4a9191950829114e16e8daa884b074c03584890e160b74a96930087bb02d40e982dd295652843ef874f102649fc06b434f8e1a46c4975432786e2028e37186f1272900e601c870d27c100e659087071645004600883a5199900460088cc90072310ca7b4039802209140d08faf0492071406e855526c2505c05182450b4a01d4abc8039064e1c7c96e93d5092a4174351950d2b690c9e12485550b3e15bc0e280dd26c2028c06f823d04a209140d085a500e601d4abc80110072160403191d723de146c36f86e71eda0c9c21c846d18fa4caca0783dd005234fc1a743dd848a503c1248c7d2b6a0d3a193c0dd01be00e412485a5038a55e403a8073048a068405185550b3e47bc8eb86e726c2146c7b6823d04a20044664858100c6374401495b5064e31f4995940f069f08847c58ed90f124c2c5da8b5503861ee486143279a1244f2191c78b0441028e12281a10492169403a8011007203742aa80a283731b849f440a3a2ba0924abc81c50b3e4d842b78faf25ba44dc23983d51a11004601c8011048a5322008c0391992037c06e88a71d5e028c0dc82510aa20af412485a5038a55e49af859f282e4d8466983d9087215bc1bb8011038e340c1d789390d8250fa0dcc5511d5e229c15e824904824b4479395791132505c8a483271271028e11e8cc91d5e0af406f80dd049209440e280a30372091444c41b9aaea4adc77685228147094415e80a321e6475c44c93470dc20a3c15a40a38492037405194cd0829)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42a24ec54f01ce183c9c141bf988606840f9803b052e0a541908247066a0cdc03e85ef00ee44b437d83a900aa0714abc81bf093917be01d80592aaa176e000807681f7039c07d456b951601b43e14531aa7225d226ac4d5052a3b92295c54b0c7a457c44f44d58a560a5c14a8ee709aa33c4763452b852a0a2476445278d5e152c2d8825510c213de3c987a90c1e4dea26ac2951da9124e071859e88d3000403d443384de15541d9441f89de562220ec2df22310f969518847111e121c3848ff50cb2562c96f40bd991a2d4c63b8bc7220602f48e58da687ab175c11943d38e0e2562143c287020606421d1c3a3203a0f941f48ebe874740741f483e107463aaa047c28101ce183c04743d1851242821d1d01d088a3b8c81a83a3028239621d1c3df088a3b8c21b902f01d240d439283890886410c1d1901308b24fdc43f909b1fb50f3e0ea852a8673000492640138de2004a12fc2bd067105a60b4825e8797075c65940e1800203821c3c3a508d10da61b4841c8707076c4584207840e2efa1c0c54d147d06fe0df860086cf42146c142ff9a924fca161c1af1b9e031a15dc4df05410abe1e0896685570ed48fa4293834a465a133c66125b102461ed809107a9097655a8aee846f34845738ab706162852030c0611a8d002e1cd8549001506763aa957880b74804066805b1e4505fe32b9182825f04bc159416f8d6641120b6c6e90de216e42354163a29255e449c414f9f1e3d547118ef91f1a34f47c340f786420c9444c8d5881bf00d424940dd806e042c3cb90a6814f029c59284b915fd029e25992ba814b059431382f68103153c31e4073a872323a000cc43000101465388a0714e64d3c50c8a330e0e029a006c44306b6417415d84f6800300047da80731ada014400080111eae3a6400680cf221a09b47c58f3305da16c46738033266e3b4430791011f6d00361f88fb31f5e3e8c7d884431f6e003421b8fac80e700040398e9880eb16c485690a480e70004008838929ee033c03980a51f3501ce0438f3280a3000406f80dd00e601d400880cf071201446b6814f010200a407b8ce3010e34a20a7d4f71f363a64052c81b23710146000805129ee32a4886828f1f6a53dc74c816d07e210dc7d8405180020e240678011029e3ed477e8fa31d323ecc799854503d6159419f8051010e16c40b180a519ce4a2c668873d0e8a0bac39188510fde1ffc85b841f1da2568c7d682c3086e3e6a0b1c03500663e6c768828f2219053e11e954100ea01cc06e80df264208f498f816f029e058c908857b1fe651748468d4704da1574122800100223ed474c8fb31e663e2c7d78f570a8a16c40bf82ed052636bc7d683f1086e10f46f2417f849247bc8ae842e82df037c11e931f00ea48442bd80731fe65174990908d1a8e008c29d85390a6200044f78b6f114a10d43ff829102db3ed474c8f8b1f6e3b448778fac82c708f484680110751053e07b82af19ca00a207ccfb51afa3a62000c245000103be258929b1519000606f80dd00e601d444c9347000207dc07780f902c60b7c0a78cf5047a2d0c8468d610f4a351c616812502da31c452b416d8396509a0b1c2d901f1053e06e8073000208dcaa8841481f301d403980dd01be0004077831b03ee4d1c124935b11324d7c15e80f915ca1c1c11e814f1916484484685310a7215ec1b98adb017a35843d088251a8e2b742408657024a4bd43d384190d061a2434785ef15ce2b7c669871502de01fc5019269096248ba07cc07500e6037406f80ef04924d6c44c82bd05ba07540b1815502de40a458e8a130d1e0c04a4887d70f8a0bcc1269099162a049407c416383aa0b7406e80df26be071c08e80f984924d6c387807500e6037406f800101de07dc9a38899057a08f40a78c8b242214c41b98b0b1ac21e940e18e450fae05641988a130606340c59540ef81de03e456982dd158d03e69a3889926be05b40e3945d1fa503be9a3889926be058c12c817f005203bc07c8169104105fe9a3945d113100069a38899057a01cc03a8e97005251740bf800102c70b6416f8bda800305fc16f817f00024eec11e8899268e01d415e8e9700e600a4a2e800101be058c638889282c709249ad82671686175c15e88990d121c040bf934700ea3a5c039802928ba037c06e819d02c621c412e94c905560ad432886f1122e33d43d382150bfd0aae12682ab14ae1ffc82542ab90ba3674934425da90e12c4262901b14ad058e124935b0bae0af444c939d185a13fc38093471d2e00a43e2880b2632194415a824d1b3e430452b8c3302c60f3c1da927d19e9067615e8899273a30b427f868904924d6c38080df1142226c42587c52632194415a824d1b3e43041798a571866067412e426785b205fe44c934700ea0af474b807300525174000817f16562b4c11e8ae504924d6c38081d506060cc43eb87c50fbe212c15e8899273a2c5427f80df1916175c98c8651056a093401090c114262c7412ed01b09aa12c428a926882ff01d415e8899268e3a5c039802900024e74124935b01be037438382dd15ba2b9c27f8657047a51746458ac7063e175c344931910b221c444d882925ea119412e817f0bf22a2c338901b09621ad212ec36311ce239444c829d0b7e16ec2e094c91a962b6c3d383670ad61dfc660852f08362b7a0bfc6890e0e) (ReplayFast.packedGroup 6 0x4e9c05b855f0be616ac11685dc804301441ac802081f716bc04490af10d61df2010c021001a0ecc028c3df001a0a5c0fd805101f637cc14b800d1cea390c26a82891efa00cc68c8e1281f71354144829700a23df40fd83df005e3f7c8228eb91a323d32028c1fb09aa0a2413680fb0a8e07f4028802f02de1abc2b6959a82df0a5c00684d5051206f403b405180a2003472481fd001a05bc10e86ad0d5e38f210ec0fb0a8e07ec00684d5051209b410e8e170ada00cc6f1421d83fa00341448e19001a33c4706416f852e23a40fe80fb0a8e07ec00684d5051209b421b84f109c6236c10e863d14ce221c0b78fd70eb237ac80b8e5e843b1abc71b41fd81f6003426a8289052e07f410e83171c3e39043588e6f086e37c42088e61268a456c80b431781f60c5c1ce9036862f0a549c584d5005e03ec0fd828904da0c5c7b180e702161d6444393451fc90c5e0fe86a501f607ec26a8289005e09b47bd80e702161d4c3d4827905d624941238f06843b01440fd800d09aa0a241368fcb1c9a3dac01780e702161d4c3d4827905da3d0a0fec0fb0a8e07ec00684d5051209b40fe802f0ada3dea0fece1f1c823844307856d0c7a421c83d40fb83f6008400684d5051209b407d8f831fde39c4073802f02161d4c3d4827905da3d4a07dc021001a0a2407d8e1d1c7e33c470740fb89aa00bc2a581fb00420a241368fdb1ef21abc2b640518512135407d81fb07be425c3f7875b108200340288e1f02823dfa028c1fd09aa03ec1ef90970fd221943f5886f04da01420fec4d501f607ec1ef90970fde1d6c420800d0512385c0a08f5e81f7008414b904f09aa0d340fd800d051209b47be8bcf01f507ee00684d5052a4e7c0de817b038305046f441bd828238da094c55f263101d66c58af6804300842aa85710b460a5c03a80210ae204d203bd0391e8a3dd481b8cf11fad01d61ac80e2804301dc1ac8021051206f403b82f7064a08fc12386050c0617c409480430aaa135414b829504da0af447490b1240e24947ef81c11fb2135c1fb843725c233ec516807503f622a4524892717a2499c60741fb98d230245f08c5d189a315c5a4870521be1a2422f87a68383481c2588909089e0ff425183c7176d01d68588925240e17c41ef82bd1fb2135c1fb84371fae33ec51681c103f601d43538fdc80eb01d4530847b14b901d65ef807483f722a4634407597761c142a58cdb26fa171c019809710c207f47ae4021851206f417b8325047e091c12485f1025216041ef8297057a0c5c4e288bb1312272c45e899d11d242c490389e5124a25d44ef87050d12008419688c30986235c8d2860f0fb61f5c2a5878b0f8a087492c81fb00e9104671d8e6b0d5e39a20dec1bd064b169418bc35900ed06f603b8359048e06d42aa8289037904a62aa8289071204a40da85a5048e06f66aa82e682530e24094812ba40e1692094c00d1b1e04a4858829711d2003414a812b11b2234466f816f890a2a1a095c12b0be204a4858829711d20f7c26a828904da0af40b78eb9037a3ada0b7c17b19c21f4c18b832502de40fa192c1bd0d6240f218bca872a5e0c5a0dec6af0a961494434886719c221bc31e860f1d2504ae1c485a4825301dc1c490b1052e23a426b84e307ee10dc2d292e1052e15541448d23048e09240068d8f07120af42d1856f08da04a436f918b0ad6290444984831ca904a62aa83890b4654ec1238249047e0bdc39c856b1482224c696863b178249d40944077852a0a5c14484d5001a155403b812b0492160415e83ab2a764dbc2d1856f037a32f4170832111aa21cc1928a3114ca29842988920864b09242258325193a4b6c47484110d450c9673d8325096226fc89d865927da1182225d4b7157a2bd45788e7b0cb219aa192ce3b02f637aa0dec3ab26de0b9c1928d471aaa06b40de9418882307c49c38680847308e4125432183c20642095c5a507f610040958321082215542cf83370c76127c8f6873886e7566444a93a6825716942aa9149299a167c0e29579001a0a241738d79037a04aca4a83732592005c6d04411851201dc17b41bf8a96153c7e540938756169203bc07701260fea03bc1b70aaa003403b853f1b6a10541d5955c80ef15540db93611b6a14e42d19579052e038a006c03b03e600340d08321048e091419a85ef00ee441437d8053037e33240e2957926c236d20dfc00d0342091403e835901fb0684122807d019717bc1d440bd9d4e05ec7e1408f90d2221c028c6af0a964c0a006c1a1052a00346fb81bf007655340288411249607cc0cc843708de12c426d836123de218c0008cc900c60a2414b826d0476091c79a85371b5e326c6ab89f127b202cc2c690ab1945014600681bf0076553414a85e503220cd40d0400d83e600ec0df836100020a2414b8295001a0d9c0d08321066a441489686fb02e603f4250844e801b06fc0f9803b06c20004aa68cc91a82018c26a8289052e0a540d083210476091c19a833721e601dc882912d22661bec0658e531e6a0034225808f00a2321c2c695a880a34e7c028408f96062a3405e8c88801b3cd4abd85cb0cde023c5468de5001a27c46ab8c9b016617048558cae811f407c7ee8f7b011e3d2a2e5d021208a0fa475c452b8a5614b42e5460182f600cc073860f05da43fc08545f981ce00cc0bd9333243e)) (q (ReplayFast.packedGroup 6 0xfde35683f109f6133441e8867107e221c7d488ac872f370c6df8db30a9613fc27d83f71b0a00d41f790a7072e1fac6dd882f0842122c6ba867304f2356c1b78d0088430e641c58ccf070e36521fbc3bd086e36b21dec4ff09f6188c6c283bd1b46131c6db83f71b66108440c882d0e4a0e2424586730116356a263c3f1098d0ef628083bd2a9e200a311c03507de467a1cbc4ff09f619bc1cb848b279a34ea1f6c4fd09f655641f694b88c2b10fc680460d99d236dc1f68d848c0300d42a693888a07175c05985bb0b7e13ec68390ab218a00b442181c30f8a441c1ea879b266a012c98c873d011a088a1e2d5a100aa01f42aa82bd078a181430185990a062264ac782bd11324e7489695a1025e32a43ff92cc8bcb0b7c5fd45e3993a40d22eec2d9181d172e1d190408b8f0764a88415180d6074c42388490ec241ac0a881a7089516d636c867e8b431c0490e4593860a4a7a2bdc4891e7915d60ac82f28adb318c125456b95ca54bc59141299d060fbc78e40e981d204a22b3c0e918750436074810c8abf03a451d42bf81d20afa0c6c0e9031915760748d5c86bf03a41af455781d216d22a3c0e91a7114e607486fa8a6f03a42ba426b81d209aa295c0e90dd9143e07486e48a0f03a431d44d581d21892251c0e90c291286074850e893f03a428343af81d20eba0e3c0e9038d046e08d9175000253ba24ec39d2019124e962842929b511b6886800688c3350c57b8af308c211b44c481db093a127c56484a10926440a24fc49d1a8611b44c481db08c22bdc656849f296e199a24fcaf51a86211444288430386212c344898903b62bcc27d849f0942444c00d83070be62ab498c86570cb22bb455e958703ee08ec2b48a96894312c425a82a115dd127e3448af30cda06f411d8a96893b11b44c4846115ea2bcc57b8d43195a13ec7839057257a210c422888509262b2418d868906124c3c35c866d19b1124e47688eb04760e0c54b446f849a18b4081827088db0914230cad715ea1cac6a1445f8cda006a22cc4c303a24af487192808897074c92443e78b4e48dc54a43ad8336519a104c57b04110e3e98b889886e735349a88ad6868301a456c433d839649ca196c3ad0b163da2192c24d0c5a09c218bc2dd17ad0bd63c886ca85e3139c0cc42afa98e4c9a14bc1250e2211eca094295816a02cc50d8b3917a90a265bd8b97172242244d7427985020fbc357852a84e700342ab81f484e3003414d422d801a474210ec5e325a235ea0feca7f15fd07ee2a985a083df0abc1e0881e83d70b5c99d41bf897620320dec31f1b9906763388ee683132e7468940fb997212149c240f7868202249f740e9a69203da06ec6591c49036e2b9882281771c3c84740b984e64c9a045c00d221900860068cb5003202ea009c013001a44348004013802600348db8e5a802700341b79325230a0064886801312c2533409490db22d24a342b882e91a0a13e46a382e48027004c05c818906de00840a08f7f1c62022c8264013837a0034992801301b64112009c00d230a006400981890a9e02e40de800d264a0cf407d91850056005c88681411e4a3d447f281eb0096021c14080df23420f7c1f594e101d206746b19046817302e40c440db801a461400c80130aaa037405d80db276229f4ac491250c4606dc11c41bd801a461400a855518a106261b78ee482531554006812882df01bca9a4129a2d21bdcabc8c3a81f70dbc72840dd8026187c06d86c10d7e0ebc2ef8d5c8173050475e40b7863a196490540518b6213dc028408f867a01341c7929881030fa407d405190c2550a006c26d09aa014404080b70a9600340b786af0282023c6788e8e816f02040b784d5001a014413681411d7a022e3008f508103020426a816f00a20a5c1368eb90bf23d32040c2972089011e09e8137229d00860a08fe4801b003401080470e4a0204719808b052e390c26a803704da0144307872d067a06fc6618cc701ce07bc15e8e0b0b6202dc84b80dd0fca1fac3f481cb0f261ea4428886f10ca2e9c13c863d264e048c17882ef0d5604a40c4956b214a35c405c8eef1c9504a632e876b0ece1ef44298567054d02de0458081001a008402387251c660fbc6f140818102022e0068e5a808f003472d8051001a135414b829504da0204721854b008e38f43568de31bda00cc2b64047810200340238e3b086e38e402882971c86183c26a826d1c16022c71f8c93267e0a7443f881704e2164c2b28e350dde37fa045c081001a011c71d84371c72156c14b8e430712014413683a11c6a4c1422c8dff0f5e0a744ad8734808f0a5c00680811c86152c028860f198e0e240f784d504da0af4719833d17561f943f787eb0fce1d6c43780470aaa382c2d888510aba124a040c05109aa09b4040808b0a96023c0288cf1001a377a047c03302f615b2045c297001a1354028826d1be617e470940818d5e003414b8e5c80a313540288289052e09b47ae8f7d1d220114670808e80a30a247bd40478c1e020435393270dfe1ea45d38659024622dc0e5827902b2127419e80471c7e4d14028815105ea1d740948968808f22dc0e587a904f205645d3860f01ce07bc01b833d0282014417a85b110a2011c1b9855f1c95011e023808b0e41014632c831d0246039c0f78037067a1f243e587c70f7a223c0d4886d07ce) (ReplayFast.packedGroup 6 0x1aae35586f10d0a092401e85e48d57180c5818ecb065a4432353c4451da234dc0a08e268d4711145984685aae2092412387e32a9653247d78e27297a2c0c76584491689179688285db0d02015402b92dd057217947d74667807a176a2d0c5c10b4114ee09390c488eb073c0ec896e85930b2455c437d8b32439a115c709035e06dc85a828104ea0a1a063cfb90052031c1be8475082d083e29d8535041e35e2100c22b035103be034806b15e2450457b40598116016203dc27105d1016602c835b06b200041c48685088a11243658cc919fa00f40fa85db022e0a3c02b805304022a340778b310ccd016601e807b0d0a10fc01e801d00b2335439283df088a01f48fb8daf1fad1a468fc807c8d1f091c6648ddb0a4211a40d68dd911323e2a342ced51fae050c7c5466b835e06dc29c442daab640442168e848ccf146437182388cc7375c275446788ce3ed2330c5552aa5176e2ed807a88d300ec899805708d10eb6a3383ad1a5517ee2fd91171acd19761c1951e80e31534038464d8ca61a1431786ff077a459a313c5552291188e1738fae86a3133c1a8416faa6a05bc5ac447d8e22442a1cac1d708fa1c2428b8847104a11943b08657241a0e543ab457b93562e1459693c51705141e39c850688ff15ec23f8f3c8b3701bca9f40a7814e2bf43118b1e8a5f32b428b451f8086113a27fcfdd08e31ab47ec44578aa61782227c00d23090f4e73c8edb07de3b921e7c3fb1d5e028a002d4f71d323ccc7da8f9b010e00121e2d56d21490efe316844e854f07e42b486d9054d0cb6322864d0bbd0a6e81e86af207d066e0cd8249053633241e2429b857a181463c8899033608fc8bc9269273a0924304829b0a02355c9ec87110166252a14dc2bd065a045ca33419b8c0a0af463c8573047e1f8c128819b1b22168c2a988d483371814196823f0ae60944301859b022e0af411f8c791132361c1df829b0562155c0cd89492991066e0cd957a877f1f8c1d5844303310cb61239346858b2fdc16242438d7e1b041d74241899e2cc2051ca73014629ac1208a07048609244bb848100d2074c90687610fb64ddc3314243814629ac539848114e6281c53880a314d6090c4948976848729c41208a73014629ac32b8a07269e19fc44a87e10cd61ed4120c65d14e5028e53982431496028c52d8241049210944bb424194e6028c52d8a710b16090c52582dd048228cc3348133140e16940378b7303ee4e746e381a1144a38fa121c66114e619740518a5b14e643cc53781db065a090c5384241814629cc32c8a5b09120b341df8a710b161eec33f8977112a1f843da8a4b0482296c53982cd077e29c424486590b1619fc44587b9038637ec50343bf94e60efc3858662877f29cc12489772102164450340a394e6028c53783bf0e56292a1dfc24714e2028c53783cf12ee29cc503934f0345028e8798a731496075438582dd06661f6c3ef87bd0faa0efc38c8521166206ac0d684b107a6351c0518e9d146610649d4824d0a3e316c53683a90da2166c1af87f714790f4e2f78a4b14e60b7438583d303aa0ccc3ed878b140e115c2c0822088af0efc29081ad16620ecc6ed847087a70f3c4bb8069140d0efe52583cf03aa29cc38582dd06661f7443b87df102625dc1938a69016a115c46688cf14e2199c2ea85fd24064f2466b85c70b5e160c2c38363265a02246a387f50fe628cc400852f077e13fa1e7ca73049229c4383868f0c4e29bc9518847109e223c3f08a07079e0f4a313c24914e2475c8ae871d14ea189c525468f849229c4539887b10fa212c3f092a314de475c38e94ab149519ae1228a4a8483090450c466792ee29c4387895314d1198e1238a4a8c4f075453982dd294a189c52d84891c8d189e50381d514e60b74a5287db111e1f5c18c87010be24d3ca938a6b064e29a42ea863912ee00048fb84cf14da1a1c1de86591466424c21b8432879f1b642f8934f14e60b7c1e7867f1496121c3134661848a25da32ec2df140d090e0ed8243140e36c450c463b8b020ec2313d0f314dd18960ec938081ab03547b94623897e2c62130c26104e1186e38585c68c330b8497944d58c36186426a41a383b61c24034848705be50f496c91610db6069c0d192c68a1327f45478ab30a1624644c082450a111856679861514060c145634615861638220d8c1b1041d0f6e1ef83db29c11836836951e8a03528c0dec47b090e30b20bec17d037902de0be80b6808f05f402344ff82fa371227ec17d19b113ee0be92fe899b05f4acc44cb82fa1b72264c17d1c95131e0be9318891705f442b446b82fa1dca211c17d0eed06a60be81a8884305f439943f782fa1dd21f6c17d10d90ef60be8852872f377439d428d851a11aa1a8c51f0dc20fda0bec39702fa34042238dbf07da0d346db860d19d2227c3f5883d077a35d20bec397084636b421c848b1b7633a41f68035069a13f427d860d1b6e05f4264883d0fd60d442108db28917108c6d683ed069a33a427e84fb0a92122c3068db702fa20ec787448b88720e5a211cce907da108c40e87eb113e36fa1f6cd8519d20e5c2218397089234046db8dbf02fa0fc427e84fb09920e5c1f6883887ef1b7c24943ed902e108c21e8dac877b13f427d81810d66132a1cbcce91b8636fc1de8dad072e36dc35683ed1b0a18541fb82811ae9))) (q (q (ReplayFast.packedGroup 6 0x44943f094c1062d0806583824916422b84387817129820cbc3ed87df104a204c3479399076a49f411e8aa0818749a40938ae10492030c2f482010fb620943479399079a0bd2347c41908524bd45884685824e09245908ae115e252dc5aa46358c46549450746238962142c2608fe30d2a538c0eb90fd14224ebc42787e1024e52ac3a68a028beb282c1a88a0c8bcb2c7c1a88b1688572bc4215835115dd17366cc925b23e916e626b92ac8b3710549bf83a88ad715a4869823085271c0c14992608acf049c24385048a4f07cc8a4448b911e122a0cfc8290e9e118c0d3819f01ad065e0cb8c6e8a0b226431144fd913a09c226ad17309aa45a223ececb024d106e0ee81db13b10ebe13b8526840f0b64103436b8d3e16e21adc31112bd068e2c681a286731c1c3a0431783aa0c5a039c4ef00e50c065da85a4852f17d427e428d8de225f2103c1d50de50806194820683df15442b3410d821a46420e8c5cd1515049e0e881ef154a049c14641ef84760742093c201142607bc5958127164607440f3871d23be148458185a7164d08be92a94ca83a307440938b230402549423e4201824e47bc59141d183a2284c0938ba3164507460f78b2b03a22c0c1248175175a2b940938b230f56090458e41ef824e549459141d18d46049e1ad850b024e38bc5958a1303a22b4c0f78201164e08bc146c245132908be344815906121c0c3b490c509d6386c421841b1089080612381ef95ca0d6c28581271c5e2cac31a8a1283a30d6c28581271c5e2cac50981d10c6a2b920e8c1d1154a0d6c28581271c5e240c4808245132a14ec1238b2683a3049c1ad823b047e11f2093c35b1426142c0f7812715ca1fb477588a924860c2c14b84ea824f07444ca81ef0d2e0a345938903120208ec5528127218a12c43a641d183de0c041228ae5051a0d6c50981d10a16081c3ef884b0f122bd410084eb0c8647b45814201848a2b941468b2706b6284c0e8850b03de0c0410387df10961e2457a87d703861f6c412823d154a175c100822f239e0b9a100c23d154a1f6c3de87df060209145728319224a452c8e78155049a2b0c1518123040108bea16822f24f607dc5858c992aae216c5618363162a4f649144301848a4d1c14bd1cf113107be569835b1426142c146803903de2b9414b8b0312ae1cdc3418695163a432c1da910d24590a5e1468b2703de2b94122899506b6284c48c85e483df0d6c509830103de250c58141ef86b6284c0ac8301075e2654194850b051a00e459381d112ae13bc27593470b360a5c1b58b151dd610a40f78b0b0baa0ce21d7c3290a160a3401c835b142636a48cb91d309623bac58180cf164e44c412591e716150a361ad8a130a1609243898995048e2b94388856b15a60c040ac9197160613bc28291d30d0a1f7c775884b0d2a372c1d7828d25ee470c9de456b848e2b943888249132a0d6c50987c10d2e192c87e84eb09b213bc1858b1d1606056c8cb45038d2a1364363435b82ea240c4808d0316561c0c35b8b2706b6091411d8995154a076c18f80b30bae419c58182bb163a12d497d8d0721564f3c4998843024e00b42a28503038620c4569910707aa057c36880870e7e012c21080eb0e510d6e35b8b271a062cac2858ae50ad62654125868f09d60c348e9924329321f7c3ee84b510262c74a5b93d92a3a0d6c585468f95ca340c59590b11606327c34791f08ad72b940ee86b7164e340c595850b047a2a942eb906716060ce4858934686732b942b588c1296e160419c46b79a062cac35b8b03048e2b9464f91f114a60c3427585df11311ade1238ae51a062cac28584f1291613ac18694991ede52da353c4f112b91a8e9038b228d0b2c8c34288a904be284c185895709d51a169218b2288fb2cac5728a13164e1a9c3518af50d6e11f418781cf0ee21a1235bcb2715ca0c3c4ca8d991a1e48dc3ef8b0b16061f5455a8b1d23ea4aac12546a38d4e2cac50986b70d4e2c9c5958ae514260c3c0e791f90d462c0a35bcb2715ca26546cc92370fbe2c0c3ea86b70d562c7235bc4d1156a44c458546ab8dce47d2353ca1315ca2cac5918e2f0c6911f65958ae514260c3c23e8b231c5e490a23ecae516562c9c18781d508fa4d74351c4c50b82495491c447d95ca11f45954685847a2a9223ec47d23f2265223ecb2715ea0c3c035847d1b32343c91b87df16164d743a787d5156a20dc58e8aa5255647d223ec58b0d0a11f4a5b80390b162c8c97b884f0fc2074c9a887b123b24f7412f868f9132177c529447da96e00e42c58b2325ee213c3f0884920d6211c3b081d300d63c1c347935123b211f4225817b034e527a347c58b0d0b00e459194b725ee2124835844b0166179611d8aa48b3735dc509457d932601ac57943978b3615f4556435d82ce12c4ab4435b99ae0d8c1cb835d06b6417220dc7c5110a040c6cf832522250da620d83688bbf059412c82f68a4b045c9f24393a3de028a054c393199202a438c86070ab6443434791ef21e6177c351832d04c200221c9c6850d6e02a48798b3129921a9c7d740a98bca34dc123823f0d0a17c4a648faf1f6a389c7d192dd26a60bf41c981311dfa42dc74c8f8b1e661fec3fa8865005a021c3a28525061e02a22f2c6ab0c0e1c6c5a38ddb0d0a092439280430bca0ec2355c6850c061aac35bc3b10e49) (ReplayFast.packedGroup 6 0x3564e08b33146a2f242d38bca80f30714abc837880e300ecabc80710022441403c92dd0aaa1252038c01100fa0e2469b80708183068c27540719ff63f5c7588f45206e00d403840bf81822c84093848701822c8406a8b29021e1a74423888f0ec203840938703017e264c47f88fd18022acc2ec8ad1020e2b0432c89c3059a067c237867a81c3043c06a8b2901c22b8a08ec3590b71043e508810f01822c84099811d0acd04ce0938ae305ba03045908487117d0476093810f15c60b740608b21090e0354594811d15a2463c58d84b51d450476181840c821f049c0608b2101aa2ca438180bf132607840878ab3022e4e2c5808349108e1ef4447811d15a20c6c0998ac1122a0b84370823b154602cc92581910572055484691291a8e2c4a099c4870cb24ea416683251c4904760878ab3022e1e7a087c0c11642049c24381e101aa2ca405f899303b623fc47e863305ae043c5688165173e2c0402f8349280634441608c7d254a211c36a86550ca62b0458987b7003604cc2de85c3038e21441159342821f049c16b80d5165218cc0608b21090e02fc4c981db0d120c1c9539403096a2c0415d8b1a81c3030490b8b2081ab049c0608b21017e264c24380e11602017c7b988470ec20354859810f15e601f42be948d1cae13cc3d9410f818202fc070812716420354559896b1582264c2438f731086202c580810f162647ac6a394df16360d8c16d8b08821f035485980bf1326030459081270072076c8aa87cd0f6618b4a8540d5801a03045908127090e3ebc05f899301822c84093848701c23dcc42290e11602017c0ed825f26b62844281809f163603540ad813f0309038627780e12a0e42ca070c0c11642049c2438faf12ae2acc6818a1101822c84093848700720ba439b841f0d2a2b4458d84b7065d030606084b1170e030402f8b011652047458980e116122ad458d84bd021d047659480c109620d4458d91fd097a2842070c0c109624a6c02f8b0126b6049c5718b29017e264c9db84810cae2bcca4291ff06b22acc50885051f5e0c3c6a08bfd0b020eca060c0c123de2842060c0e12a4a0302070c0e1021f47fc50840e189c602fc87980e1021e38f42be83590865043e27181a126b63e42070d0f315c605d46f7830f09d22ca2060cb2921e603840608b1a81c302fc4c98b01013e2b8c3d58b28818302fc58090f315c6264c06087ed15a1030604f9234817f102406091f7017e2844590820101c22ca4187834481c32c8410080bf0652038489c935b04020ca445f805f12ae2c02070ca1106520c2c559895726b62c0402f8ea2818302fc50881d5065212c40608b2104024d6c75140c189c613942678b0116522c6c18785cd0f560fa496a40bf817e2c0402f83291a0603049b280e109ce2c841008ea281c302fc580805f0652340c06093651582077c0708ad129164a4c55982e304ca093c7ad40e183be448a05fcd031652077c27880bf01c2043c181912315a1043e0938af3091247e425c40c196521c140ea847715a20c0c28983310fae1f143ed87610d12077ca458ab305a208f405f80c1020634d458d93ab25ae4f0402f8b2123f22c02060cab305a22b4419480c1038e0554179824d021e1deca828b12821f3bec9aa40c1823a04cc9aa8d12817f077c0db80bf0182043c0c9451396520c0c25884e71642080489c447788ee049a25cd499164111de23b8d03165111de29282dd156618cc18684771602500c8f78b2088ef077c5cf4409848a2b8a1f8c1d51b364dda1e6c3cd13ca09141f88c68879b31a41e683f18e56303a1e6cc69048e31b40d18af6877f175438692b4843b423410e43b7842a049a1aeccfd024d0d2e3398cf6867b003413980151d350cbe0eb851321c6164a18bc4c521b10bd649d8d6685b70edc204419f859a0cf2053c1cd013e168203fc2db0b1a253c19986d92ac5017e03f8d030962017c94d807f00be0f7c25882a1014d065616b812680bf12c403f948b00fe06540cf84bf05ea0f7c0538ae113220764558805f0daa1a0c697812727b21a6202fc19f05ea12c403f8195097e0f7c053831715022ac4570870513220764948805f112e0fc4837823f15410c5e570899103b20f7c6258b21062e2ac454094cb0dae3bcc093431796420f7c6258991022e049c57081d924d21ed4a5087db0dae209434793071ade0efc44b42f5a3de01fa0cfc07f23de01fc1ef80a7096206541508997164a2b9c6fe819f164a0806243812683cb0b74093419f83b61c44a4e419587be0794053835d00fd060e081819480ff12c403f866523ee01fc0cf8a150972060c506419f80fe131425d8b1f030701fc3328183142a12342fa81270902067c1208a10833f170481b418380fe199425884c503062adc94d8ae7091a179423b8126830701fc332948900fe13144cb809f0cca2b9c4cb81cd091a17940c1819f0402056456a918f05e9067e573826d132e049c05880b505ba0c5c32b848126821f6c3ef8625269601ac412819f0696119217ac94d024e0b9c2408fae8403049418c81cd03521f7c18b812683071fb4545407f8962188c31a95251536080403f87ed298101fe570807f1322027c68f894716424c548ee81a50fbe1dbc0c181092a0e2ac2100d52509622a6c061c6950e9901fe1228ae10396049c93486850186080403f868f1056)) (q (ReplayFast.packedGroup 6 0x7e8e492b321890076664855b045a015c00e846902023eba00ec1390ab608b4021910d1ada176c00e801f00024ce434890b1193a512407d8cd511320d2421f8ed0803f010c2ed805500a6007c00e846900b235b488680a90272156c116824b00fa368411492d10bce0d6437886eb288217ac2bc862b113203e406a40a98272332402c805718c644fc8868ddb0492156c116804308d201f42ed910506b226e481280a9113203e476183d70e3232143f681d08273091c8798cc90ab608b402b8063008617bc8d3800102724b442168d5713e2326c765910d0bb6049c02c805300aa0dd49b086f10dc61baca3891810c56098463c90dd1472072491841399992156c116805721e617bc8d38139193600044f88daf06b23b2c234806304764434882847d1aae4a2459f816d07ae51046428e15151a46745428caf1d320514218416d8b9603e410a8e831e3a0fa4788413986b200042ad804320ba441434083d702d904067659035076e3c6206acfb51d323ccc76880330b6205ec1124057a646040421e84430892156c11682910c9635b4a458057048a08ec49588d10ab608b4123806308d201f44978359014604e42e28c9b13e2355c0cf9231146e11ec06a40579ada1914148855b1992010c0dd86e90dd6086c84285430afe015c65d421b80b2192c080855b045a07460e88cbf1f5d06ee02c864b052204042ad822d037606d423482b322ee32fc28241bb887a110cab384ab0c96016466484490886040413682910376086c521842f1482075c4499465151618b481d807f08a9086e1968606837729040eb8893151635b42ad822d00861b8c38f8249047e19ac3e18415052a10144928359015206ec0708ee11d663d1c2fc903c820310f42218449008643cc59885190a3654948fb84690dc606ac0d6943f020236820f7ce2708ce3ec42228b4483d3146428d86e12865071e1f791b282e701bc05f414f838e38da069c0691561024e03480be80130024074814f0125002606980090aa2332403894172af207bc20041638b8212fc8d440d38012034c03880e90aa216940a7826e82734f642e240d381a600242a881390b4a505c2cf8245242615c41ac92a10b3609bc02995a0827350fc09c800901d215440b18898827304e40748faf03d2197c0b941e9827200242a8801123f2525438f826f00121544a9d859d06be327209cc359027105ce0048551080212c40b984d50c4e1294125417381d23ebc0b984e31f2232940d7c35927e905ce0748faf00121c7c65f8f9109ae141c86d40d381a6036c09c83ab01d2053e22483ac827300242d2409381a6002404940db803a005c2ed40d3801215c486d40098c0a0924301850f056a0df406d80e9000e00248ef83fb078e44b48828247195242147b781e902e600ec29c4009856a03a406d8007074a092403186050c06143c1be85510b02053c10d8eaf047e091c1b5863f29923ebc10e8ba3166206bca2983cf0012279c5fa940f0656111c18c80d302723b4210ecfaf04924414031862d25ba0f2c10e865100761a020d7cb3108723a720a7c249056a03a406d8007047e091c31f814f113232a409795a0829f036c15a80e9047e18fc12386050492180c287837d0aae194400383a5220a018c31685811f5e53dc0a79453043a14840d7841504820f5a10ed2dd05fa56a49ce831519122f1c10f8b52829f036c07494f71f5e092430286030a1e0ad41be85b7000e44142a88ba3183e4b7432781171a5e0c0c1eb40db8c0a180c28782b506fa03a41d083a7048e0b5c06d84430a32087421e8359089202a4842819905e63ebc65f814e85e749a480581d11fb108763028443056a180c28782f306f9036e22182b501d208fc09882470c0a146406d85770a020b649ec40db84920ad40748247079608fc16b80db0ca204c410e81f7074e18b42c08faf1c4e14044f88d57192236bc18a80b30da6540c89a8c5507d23ed216bc443056a0d14a1f42b58c0a03a42a885a30bc20c042b785710886091c28c8385273a0ad414882d6870b22647d2838486f3180ca0b40059da200141a4ce9902f63e2a1a2d02321f90c5633c8bf926ed09d613a85f881d30c542a884412202003465a832505ca005400c8337048e31442ae94172af203a48b48bd90dd2341427c432f83a6476a192c00d05d10c5600689610b490c0e1d28df722210b8e2ea82e285e74a3424f42e38e0e17fa16dc5550ae644342e4852685af4d1c1c242c185820e2416b82db07120c041c4872485b7180ca9d81ef0802192c88642d791d20e2416082490e4a2db2160c38905821c94124838900fa0e2433088d485834abc22088e884cb13044b1424f8cb20b34712422b8e0612fc496422783ae1214a1e42218d9e1b5c2ff41df8b9a489c2479252838f37a40c08e56838b25b44c884c3132d067e0e581d712f1064e2e08315044d04ce18a9330821f22a450740bb9c6e3f6c1ce8fd680f306dc93b40718022441401d844f00221e7403890f3074a092c96883891a6e018c2c0810f1d5e01e409982210f1e1e343a787dd017630444e680050396432205dc0bb13d6064c63a40bb81760e4a0c9d52903b24ddc6464133817e2be44c5952915b1043e3ce83a500e243cc008824b25a255e41ec4079a1e65322038c387002234dc03885551d5e4414ad0805300f1038674880451ef5) (q (ReplayFast.packedGroup 6 0x4334945400fa20237e46f48e371c1a32c472d400180020914a4a89f3001e006402a910d021a03ec8808077051e337409940fb801e006400080fa81e70d24768403780be0eb4224828f088a3792007c001048a52544f98389069a00dc00783df114e3abc83890cd07a6094c01891012b02020c17b80e104ee183c17680a101e60034a7b81b3059207a415b81b9151503ce0009188814300fc0c6810d2b3e14cc0fa4083807e4454079855e801f00041128389019e086c880800f03f63a8475b8de911a63ae2007c001044a0e240678f3b1e963a347068f4d0c0200d469986af0fca1fbc3f587e9001e020c042907d0f521d1443788650a5a16ac2d68003214605d40bc91151e5a09dc30e86370e0e132201bc001044a09144f98389019e040c01b8f590142568c10e87ef0e8a090410f95a30fd221943f78745006e033c0e893570b62095485786a51a423ae4545829105ed02861a6800120e2433412980a102823ac2050c037044a0e24067817b010e02843a2835484a73d2c1f78e8c843b08941c480cf043a568c00687ef0e8a087c0008037044a0e24ad187ef0e8a09043f4886502063d6412280cf03a24d5c2d88255215e1a9475c88ef00124932120c0cf1d6e4d5c7a54225869a43c42a685490012410210ec0550712033cad187ef0e8a087410fcf3b2b4e3a3210ec0550712568c3f488650fde1d1401b8001019e07449ab8eb701f216c475a90af00123ae210dc0010712033c7728e791d8e36f46fc41e985320a3c0f4903720723d141d78f7483f700d440341e980aa0d347df41d1806e568c3f7874526ae3a820e4c087038d006e731801a83770b44321419f8a122ac20cdd4511881064e10b849a82db1234a578621096e28520a7c109014505162c5858f024d04e61d18ec0819307d45458cbb0d3645dc064856c80ef01dc00c413381163e2c09980091fae3f7c33981268267443414c835c8257440403b40bb817600640998449025611c47ef41339fba112409540bb888a0062040c01900aa02ec222808109fe007405d84450102022c358903307863ec2076c28f069502ee2228081089204ac7ef4081888a022c22480410d96020402c8f8b1fae3f7c33980ed017631ba040c449011611f4224808101163edc81c8cc9028e3972040c4490d96022c04081331e323ebc81b827d0a9610fc81694c510fe1ea414f8f75051e2ada099c0410892022c3658133027203b605c80ec82733ecc0a3801d1cb104ce33781268257337c14d40ed964a121457b40b982563d82040c08b0892049c22b8eca80ab0154028801880ef111436540518116014202ec0bd1f150146886828f00a2007405482991d96111421f81171e6a01dc3658de50416017423f8c9d029e47dc1ce913a80bb00741d883590dde07a45464051a21a0a3c1368cc9001204040288e5b1c1a38dc72e8e191caa16c4339808080a30144004910d051e07ec080805d1fba3d747ef8fd71f9e152c339833f009a03b444380b881db3a840168f3b010e44341478f5d21d61cbc076843f1fa901760048051221a09b414781010426189c02e40818a961abc307863710fe220c27b88651d1a22ac2228f4680bb3c7478f8ef51dee3c642d886af0a9613dc307867326e10146886828f04da332400485f100ba02047da8f331f163edc0288f568103020409982131cb6383472e80511c3104ce78e8f1f1dea014477b40819c6e084c781405d9992443414780090202017471b81471fad01760048cc9221a0a3c11f8735241e01742a98d1b020216a42b9869b05b604e409980811cb504e60048cc9221a0a3c2a981010ae61a6c16d80811cb904ce2f8828f04da1abc2a5954310c2219c437813301023862099c4f70c1e3d143398636820333247da8f331f163edc7ab8faf03de0eba07fce5b217e38da07dc08b075903e674c82191bd1035606a8f3280f7150c251807a80ab008402a83ac81ab3d2410c8e0c817b38dc10c8fda81533c6ca5e8e01042a3962040c249048e066c790405581160062010c01d00333a9c8008fc31e7e02a476d80bd01aa3d9400c900321de1abc1408ff91ff604cc17583d110f1006606a8f651e7e4004753800905223ffc9918e4900aa32d419e802100323c2c175905b0aca085c998829d1d49015606a8f6505224c8c72480091ffe187c2ac80a91db602f475380331e7e3f0c80080811f36015410c80bf01f20bac994826881f3021c0c9879a81ab02a476d8ea71e7e3f0c13a90008153400479f85b11f863a9c01f9101200643c435780a9089e46147cd826d051e3d9499982ed0c1e13dc3cc87cf10fe1eb41898637058e094a054d101200600fc8008f3f0b623f0c7538fff01523e6c00690f70a6a33c47b2827320c21ffc785829d05d64cc43ca87930efe21846d290af1c92229c62182be81533ffc8008fc32202400c35790f11e7e16c402a867101523d9430784f726e102a688090031f860a3c1a58ffa810317c411f8ea720023f0c79f85b1010e015c7cd80550152400caa1886110d21e4c27b874326623d9417587ff1db643bc040877d1ff23fdc453933d0c52126407f9575086902a67e180571f36015479f90011d4e091c2f8800922023ffc76d8545017a00cc1e288a7268e0a4421c8f651ece3fe430b8c6080af00344b0405584fa09ec80191011db5014e4c3806b15ad) (ReplayFast.packedGroup 6 0x12603d8c6d13c20f7c2788a6300a2317c0ad800318ca076c49e893f25f6210c424884f106241ac11d9227017e2d2c02a831f01660fdc06b80d9009203ac04b809b23763d3a03dc07b09e6298c2778c470107027c011405780aa02fa001c0c90006302c8f7805100ae317a02ec1cf0f56173418783e924a5015e02e8057189d014604180c901060d4462c84cf00a202a41508c0a815331ac24086ff024a0b740c1818880a302e4623807b14c602a404f8051181502e604180b90193549463640b980f602a4605870501062ad462780b5129602fa054c0030107020c63280c918da02e403d8c47052602a4531408398ca020c60580b9019231b426b80cb0576298a065c4c31fb1032604180c3181502e60418c0b017231b4061c4d9018502e60548a6306121fb45f140a9810638a4605408398ca1cac635407b8002278202eca63039612f40ad8705061e366400087df13c21d3c05a891b219204dc4444057800227840ea87050d4a0ca46fa83310fbe1d3c53187d510964af46328317188e015c06c806500a2026c3b7893d08062ad462f91f503be12f429e810501ed015e05a80b3189e2d2c55a84130556317a028ca6303aa1c1435283291bea0cc43ef800113c20c5c623922300a202d4627405183aa1c1435283291bea0cc43ef876f14c63d0455a8c6509864a0426b91e317c5010e1ac92c8806f0d6400c4033876a1732015cbc518fd004e16f8c668023000403e40078022403a002c5f10046001402b8013000e007400c8035044a0fbc01586010fd22194852801d00320e0429484691e923ccc77a821519d900ae00e8249071200ca003c05708da008c009823f000a015c0158e27005a3ecc2a285f11e66010c846800701523bf41a6803707121c9404083df01e60f1201bc5650be200dc2ca40438056015c0028f331c4e3ecc00985f10046342c7d188910ac6006402a859503de3eba015c057000a00ac7ed805d024e19d47eb402b848e008c0098057000a08fc2f8802b00aa0354054834d006a0fbc2d8908d071a0e02015c00500ae049c4e481f102a607cc6ed824905224404064924b2769004e02b80051bb6318c1248fb5048e3f747a580131e6e11b40f9815303e2049c68e829122023dec8bb80c924960bb415b82c88027001402b8fdd1f6a004c99190451a3a33da009c057000a3ed482080131a3a049c10a84691e39004e002823f00ae318c1248ddb1f6a091c0a9801325a63d2c7ee9041052244047bd924b05da0adc98f8ab9042a3c72009c1f300763f7482084691e3a085409380c919523472002c00500a2004c69f80090aaa010c1b088e9000a004c23685e10b4615bc302802b0676354481283c90a0d00ae021824701720d3402a94b70a09004e00485f10046004c045801907de113c015836f148a3b1c7a682791e7501462aa80090be2008c1c4859900a2004c045836f089e006401583ef070216a43018605048e01ea028c051000a0eb2028c0050b3215540049187051e091c2e48009000e0d340288101017637f2002c23f0aaa08b48db8247003a00241248251000a0a3cad0812f11323ed47ab8f331f6e53d41d78f8a800b155411691b7048e0024128803b003a092403e8389000a22646228d511dda13f2019c3430719008e0118eb101063a6433980328107020c75a85551d620dbc11681c11cf1020e0118eb10cde19d40658eb880473ac40118eb90106032e74c84271bd205049eb8e788107008c019ceb90286440473c402380663a640a38de9028639e42348e831d32008c2f78ead1d420e2c13e80f101da3a42019c023069a00cc0418de900de01a40a08e7906de0ecc050c00113c5020e011834d0dea00348db80ca8067008c1a6800d006637a48db80fc80673adc01181411ad20e6473c87eb0fce0dbc43787271d6a41443578ea08047008c0198ea7003a0eb2019cea71d6200cc74c801d028e37a2019c50d1d4d008e0458ea680430d3402a4017813e476a001d48903ce000c28e8c6c8007317c38e800322f2298a001cc6b15e609144f081cd002e228c5c6956504762f0c5a5831d024607e488d80b30005005e0ad948918bd004624e8e4f07223962007c023002e301a005c11f02421cba001c7bd08d5000612480010b4a003c031800100060d3404580810759000e00780cf00320894008800320e23a840fd8f3a8007033c00780630032004411e824513e60004124800307be55fc4538eaf04a6008400583ef006644541e98e51140a285c5248a631e6e175c09e94a08067038417b8a2305da53f40068be3083a2f92010d49513e602847ac400b801e018c12289f30002002ca7e91252431002e031821701f204a4006833d1445000e0678063003208940089079292a27cc1a987ef0fd21d1443282410042000c74685b104aa42bc3528eb922023d6490c8b41001a03e2001c063019e07ec001800b01aa05d40bd8181001a3b1c7a380831445008675a81fb1e91004600c806307364ff49cd81c92081003e0108de90002003c0408df90066091400880550032033c392910d1c1a38dc7ac89571cb6339c1758a8a8043003c0104011801e00040bb8018801f003c07d834d0002004412286f50bde2134a7b40fb801e000437a824500220d3406785ef044a0e346c88e9903f63cca007c00f1cba153c1a680cf1bd200d407f8e0d1cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x31609180d703a60c7408181490eba070c3dc82a7018a2cf2063d5250439031606b81d3020605243ae8831043a0d4460a8c1d056a014c08b81190222028c61a80c502b6247c91391f508422f4c20c83b5016a56d40638c10856b1d7c870821d06a230541ad8392851f0d8c31d421d81ae305c56c80051832068c60d408d8bae02cc18f81db275e0acc22d93c5056a210c427806500ce070c88385690b62021c005808d02ae46d2005c4cd08423694005878482af02cc0ac81570ad5014e02984b1043a0b5c51082eb080600145c280b505da2dec147809f099e2e0c386896285db014c258821d05ae28840e682eb000a2e1405a84e317061c3428a884920d649b4555405385da0bf4029835906022e2491682fd17060bac2758005170a08741da8487077d0c0617682fd00a60d645c182d714420bac10e8005170a130c00f83b507f1014e002805285fb0bb417e920917110bf617681af05d600145c2821d05ae28840e6870116f2215455542ed85d6100c002828f05da0b5c510821d16f6027c1758005170a02d45c1870d04c90b6e1da83fe85af0bf41758403000a13ac16b82db23fe0a3a16dc2fd05ae0bac0028b85043a45e436f92051a4a0ed416d882723910bf61758403000a13c426d828e85af08740028b8505d62e0c9518847104a121c16b8b79077e0ed420183ff051e059c16d84a885af0bac16b821c829711ec0a593cb08c50bae9a384eb000a2e1410e82eb1706068c55542eb96fa13ac17e8005170a087419382eb16fd0bf62758005170a08745bc82f38b161c1c24482f310fa2254a9894a685e71d443b2844b034e4b0216dc41908524bd45bf42d780d60b5a147cb7b043a2e145c08b7d0df2202c438828f08e62e22147c21d17022e145bd8b7d0df2202c4218c97170620543a884ed002e28820dfc0b5037d014e5bc821d170613ac2418f73109221dc5c2805316fa162c14782db25a10bb6275821d06a22dfc5c282eb92522aaa16dcb83170a0d8c1cf8aaa85af2e0c16b840704390b5e38484ea85a70b4445442cf9c5a07e2165ce070365017625d805c802f073400b42c985ba0fc211ec00504790b1e0748e26858712049ac408f8062023a107c53f041d0afe1a080d6836f06dc16142b58c1a3152102c20504790ace1a3951e85573ff40d2896285434a4455840dda546211c44787bd090e1c2416681232752037423784ae83d71bfc32b8481091607aa14fc4df033108e60028238833b0674768429d863e02cc1fb429b95ee01a40bc40538baa529a000c00100a50a660008396838b00040e242958002106a149c00108e90a3e000857a83fb00040fe42898002514a13ec001051108e6000823884f7000429842798002368213bc001079509d6000897a84e70004675426f80022e52134c00114ed099e0008b8e82df00040b74261800244ea12ac0010c11094e000837e84a30004896424b800251ca124c00128ed091600093e284830004250423d8002092a116c001116908ae00088b2843f00044dd421d800226aa10dc0011359085e00089b0842b00044da41fb800226320fcc00112fd07d6000898a83d300044c041e78002260a0e8c00112d9073e0008986839700044c241c98002266a0e0c001133106e6000899e836700044d2418d800226820c4c001139d060e00089f4830300044e54179800227920bbc001131105b600089dc82a700044ce41438002277a09ec00113ad04ce00089ec825f00044db412980022642086c0011345040600089a881ff00044b740fd8002265a07dc00113f103e600089bc81ef00044b940f3800227da078c001134d03b600089d081d700044ea40e18002276206bc0011399035600089da819f00044d940cb8002263a064c00113a502e604583b2815305b458f86211631024e00285a480fb20cc1f6407b80d2015a02cc2cf05a6049a02bc2672545014605681a726d5013e1e68c6e8093448492f400380f6298c0018be3009231b418480588093013c5c680492a0d000e0278b8d001a015c12289e1009e2e340838bc300920144001807b29f202fc63582cb00fa24c2027c057009e01ec53180492b1231b4188805980a2000c03d94f900ae012402c824513c1013e028800300f6298c6328c5f17c60c14635840b009d01ee02b804900f649e45f1407b809206640498117171a01ec6238049060e31b466688a68127014462f800318ca01ec62384b300924cbc7f0407b80ae0784024800318ca014462f938b2246091408b8be313c22e3427a8c6d096a0c1c02cd1a7012638f202bc0a91816000c632805118be31b425a805714c6017403d8c4680af31b405c800318ca015c60591f100b2197c62340b998160124186948b1719015e6058049000631940288c5f00ae311c25988a9248602a46368df5061a2e3408b911c8153302c001800100ae31940288c5f188e12cc45489e10092097c531809f1d65015e0018c6500a2317c02b8c6d096a302c03d9243061a42c45c6407b80a2317c6368c0b0092298c2e683b507f9015e0018c65181601446818a6329f2255c5c6830b24850126000805118be01ec63686870006319438184b113c2076c0248c4701525644ac68c4f076a104c5a580b304560f8c02b40a980a2317c0018c6503b64bec424906b034a024c06c40498006319403d84b109e201246058df52485) (ReplayFast.packedGroup 6 0x43144228885108e223c3de876110861c3424382cd2752508c1b2824f274e183c07380670b0e217c3c287830eb221bc3d6810b0c7a095c14b84d2843b160c2e993d083ff034c27581ff025d085604f8264840f1a54946849283ff02fc0ed838b00f5037e358867681a7034c16a8ab081a70d2410a8ab101a601540ff822500a6037c10a8ab101a601a472d40df8e1e01a4103894b1a1238dc057817b07de037a0ffc349042a08ec0ff40d38692085455880d303ff2cbc059926d0e9e21ec19c84ea81a708ec0d081ff1c4e034c10a41ff803a2e2c7d741bda2364ea4229856503fd06de00e8e268337012c7134171a3de0a4a0b5c0931a2d055e14c831104f5012e00e8010806b164401a40319f0a3e54797803105e900b60b88c4101c20d2c14d8c3902d6295c95e884910ee210c3e281c309861c3414a8937126a066c5a185d70166169c8ce8d0724ba0f54118931d018a00b404b804b0b6216fc26b8157036e2f6c4498223098d066e0b88c4106960a6c61c816b14ae4af4422888510861f14261870d0452066c26b81b717b6224c3b48c030fa21a2422c85751ae216fc15786b8836f05c4620829b187205ac52b84c301c20d2c8f191e1184a0ed400f419b81c20a6c0b58a57010608720b5c17118820a6c61c834b02d608740cd84bf09b640f20b5c4df037a30941e08d8d02d61bac0db8786837b137c0b3829b187203841a581bd095210a461691bf07fe30320dec34b09be059c070829b18720ed41e483bf0a022a0c9384171853630e4070834b073205c452b8d89248e138461283b5077e10a428041718732255c0de805306960a6c61c870d021205c4616934722a905c60b88bdb063605541cc84dd0d2a0a6c61c829501c20d2c21484a7076a0f0461280b50baa11740919093177906f61cc834b053630e40708edd2b562ddc1da8c25077e10a40de4399853630e410e83991a06295c1ce817122490e761a5870d01c22f6c8be895487331364a83429ba3de295c3f68bdb0696038414d8c1b014e54946204385a3de295a14dc7ed17b60a6c0ac8d9314ad0a6e07081d30fda2f6c1a58ab5184a175405a831b070a1174092829a870b0e1426883b5095a06ac6ce43858dbe477a14dc351185909462eb8f88808743cc11e403b8ae60e6200ec01d0bde036c12883a9007601c41c283871dd2010a0cbc71700321b1203ac17900ea16440cb417982f20e7c1ce417982f2000c1cf8c0f12a21f7c3a787db0f16074c57b829b2192314c637958303ee033411e439f809e43cc634439d8bba2bda027c50b009d0b5e3869397109241ac42181c3109e056c25b81db063e175c05983d5220e468c8ce93c7010e026c005409183aa0ccc3ed8761229a4c02040c2dd0902049429192f5279622e2019d217160e08f48f3841300662c6201ac145017d006627784d90c961a9404085a9088e110c27993230046006401a809101460b5c72840919f7e0f4c0a090cc8103191c35f86c10c821e4429b8090800b00140404173800a05ca102c005040904d6002813480070014001419f800a067a038c00500e102fe00280be832f00140cb439b800a14ba1ccc00521b50e5e002846084fb001413e4075800a01d213cc00504f100e60028038872700147834373800a0dca1c8c00518950a36002828c84eb001413a4253800a094a1c6c00526b50e2e00290b2870f0014abc4385800a5332125c00504950e06002940886ff0014997437d800a45221b7c0050b3d0dae002871e86c30014515435f800a2dd21aec00517fd0d5e0028c22827b001409e412f800a04ba1aac00514a90d4e0028ba08697001461e4349800a2ea21a3c005186d0d160028c30868700145b440f3800a03ca078c00501e10d060028bae867f00145b1433d800a329a198c00519550cb60028bcc865700146154323800a2a2218bc00516a10c560028c8c862700145cb430d800a30fa181c00517490c063578fda85fb146c766851885eb16c416b42ed8d96541c3f842eba88a343216bc54d213e0d5a104c1f103e608242a142c7941e22a4501400180de52dc09380012a5e109409441fd9e122dc478a413383fa121cad480690265090e9ed8242858301b473342bf9d023a241f08e7e854f01bc0e7415182a23dca087c05f054e09cc04f810e854f073c454812884d7130417a424784d60b84295423f843e01a455b41318022389a088c11100220eb2088c13102224e72098c24721e602062d28081069a327481a903721d24d72088c23b0261035e0d1863918e5031e57b8a05246e2b5a062c0d7018a304c56c8005183224a460d40c595b2031460c8c1b2992031a062c0c50022035c6028ad900da087460d94c909120444608954705820b1c2088c1c82231644a64806d016a112c071c3230e950316062821d212610646a38363064e304408880a301ae0d44a928c15183a489c41a881119ae3064598823f087210dc0719574818f087406380d6822347bc10e40c78c720bcc6028327182103165dc821d01ae2b641a88c15057e244c0e98123018e03141538b3d05ae1d1c1788c1d182a044405142d795b2244c06b8bb9024608741a882bf03a630541538b3d01ae35148648c10854f0c7405991ef0146056c211846b0f461ef415342b58e961d1c3de81c3054d04460ad8bb9063a035c418842123ea02d41da8d271821)) (q (ReplayFast.packedGroup 6 0x8c04f8a4f1252295a053c01f027a0d54195838d069601a404f84811f5e06846f5405386aa2964526810b14a100be1a8802e809303540298c26805f47bc1449525003e00b42678049005e007c09e838d061a0cac0348bb2809300b400f8049027a0e341aa830d065601a42628633090206dc73280271a821412024c01f005f00bc00f85c10b1a01240768a4f011f01a42fd40498b8224a424080f7098a4122017c0d5125230ba00fc01f15c247bc00f8ae12a4a2b9c05f81270e0e073c50181cd005e2b6413985c1014e0f9c56387ed15be1a1c32481bf046e2b6c2098d4504b20d9a01bc687037d00be00f8ae109c600bc1a68400805f00dc103401f8a16012400f805f018a00bc57384c3096a280c56f90b103fe2512017c01f00be031406980e4803f085c05f81cf218a211c4128207024e00bc1da801f15b604140f4402f95ce023c56f80bf039e431442488771086202c0178ad90df2471456d8413152900be0178a03037a081a047cae7011e00bc50180490fda045c4a2408f811e00bc50180bf053e2b642e084db1de1023e0178a03022a049c10b8ae70416121c05f81cf218a211c412820715b2023c2e0846515ba0dc480c4217805e03966818a02811f0d8c56c820b024e121c081802f140602fc0e790c5109221dc42288851012210c41888e515ce17048e28a950d9a0ed41fa83f30132259456f868723e618c40d280e5011e0aca105c02f140602fc0e790c51086202c0ed81270e0e2b6c2ea801f076a045456c86f915be1fb42708ac715ce131c34485c108be3ca208ac103271500be0248175005e2a2c30a811502ea09cc011411592ae0312082c36306e23f32017c0bf039e4314424887720d621148708847104a049c38388e511ce14ec3f68a9515be08740ad811515b2005c64082151d762b6c05880af019a00bc86590bb076a1064366820b06c63f32017c02f0d161a3411085870ef204143974115817e073c093821d0fda2b7c862884910ee239447383df022a1b5c343868b0d1a08842a08932822b02fc0e781270fda2b7c47388e50a762a54862884910ee41ac42387bd03b6081c1c48707219642ec1da841908262b6c05a85d51a620b8c97c83bb07720d8c2c3809b06d22b743fc92e922362aea024c0bf039e076c0938707022a2b1c3f68adf04364314421884521c20124501827f02b629ec0258e371ae6085a024c0bf039e086c08a8ac70fda2b7c0ed8127252e4b4c5738683219e012406290b1004d086e08a8ac70fda2b7c25b84b514064a5c5734115817e049c38381cf022a280c0ac9197018a086c26180d315cd086e05f81270e0e073c08a8a0302b20c6c0ed90c51c3647344218217009638da10bc0d1026e108208ac1cf03b602fc08a805f220621144429487042d045608a82179a062b9a08ac0c5024e42c49c58027268e0ba408a86330fe23e5a069c207039e02fc25b8adf06b24b2c9168adb076a0efc0698478840f2b5c093848906e6024c81a41ff95c21a840e780bf09be3634a00930715b60ed41df84291f55042e085847283d34b4411e41c199de547a0dec4f107fd06ae0258e04828305040de419f95d60cbc0bb4195822e009a0b8c02705aa0652097c4e724f1042e142887a819f4af4422888521c2210c3e284c30d120c243b48d9f004a444c23780268183255c013407f89e2059c91e928480c702fc54985a71595014e00b911725d5009e01380cf00a5009e03f80c1004e06bc031402782e21c3c013810b06520304a929513291e08da031c1710216009c275806301460f7409740638fbe1d3c0cf93dd09d61f7443b8813004e05c403f8329246e06ac5c8827d19ae0b8c031828e8357030403f8171004e1f7c3a7819f246e4f7427587db111e1f5c3878319064e2e4c74385230cae549c14b9036833f0304a92810b004e28bc5cd823f1acd04be9ee84eb02e21c3c013810b00fe0e2406080ff025d05c60858027018254941a08361061e067c3ed87df02e220943b78313098a4c34465815502b60d7c18186a1099e0d44255835308324bd4275419f818254941a0810b06c20c3c3829513004d05c603f80c102160d84a9283410fb620940b8830309a213ac8ef8d9d06a21b7c0d58353283612aa0b8c7df0faa1aaa098c66d077904be5148327144d03fe0ec83330fb6223c412876109020494922952705924bd445c804d00ce160c1b68263212901fe2758027084a2ab4845832905d20a640984027804e030407f805302e207a4029908b09d604bc2c680270182549410f807f0d5a353a07fc4b12535009e01380cfa1e6030203fc053025e0304a92821f0e0201fc0f440278216014c060952504ce03fc275824905d2009c10d84891f5d009e0609525043e009c3ef876f036e3ebc0a084810a7a085c1a880ce821747bc06040d389b2081a060c4eb01a6042c11d84eb018207fc06981c12546212443b833903d1042e39580528183042c11e819f046207fc06980c1156d067e12780d303fe1c5c27581a303fe042c06988e311c24a8c2438383011a2aa40cf928f21ae2aba127c10b03fe093c06942318216034c0ff8231049f0304547423181a6076c0ff85d720ce08c447188e1249e0232118c0d303b607fc386925d249e547a112c31f2a3e4f144238843052e223c83a410b8476014c069872b09d5039e7fa8659063a) (ReplayFast.packedGroup 6 0x30c54f9397108a438425b8049004e049c6ea8593059e107c5494049824e01044fd80bf0e1a07e40278aa712ae541c54c82cf0962121c06e804905562a4409f82e11f5d013e1368127008227ec0fc81db017e130c0678a93020e039c548404183c2049c24392a3108e223c020802702e225ac548804f154e13d466684f307d62a62027c027024e07e40ed80bf284229e454e86d925e6419c5cf8a98808307e405f81272546211444281db11ba237c08b8cd3216203745538a991522017c83385c105c21b5c0c785d10ba646a452f81110c624664a6f862d0ce218bc54e819d1d3e21443088753202d003e1d5800980da01042a9838706f20df4004851f01260e846648581009e0154879823d001e0e3a02ac06d00b601b40048093069a0d6422286cb00aa02ec2e28b0480b7154c1b78093069a10fc1bb805527b1013e027835900b5013e1a690f3047a005c968804e80db147c66483ac80b73ebc71381ef0265013e02a80bf017601dc9d08b0c807705e4001803b0b1a0e5a01dd1a9060219da01ac58d04c100a605f88f103ea023454c400d80020e240498029001a05cc0378145024e00d400b806f024e05cc0a281730912114a01ac1730e0e01bca92823b0f023f6cab282bd00d603f40f381f9091219642eb80b70d5217da006c3890022013c0068035024e00a4000814504761e041a180f32aca0af4059832d02460ad4225400d8712004401a8127002e0b64713800d005100d61c48093006a0e24047402987120044049803b005200d45f6402980760e2400880291c4e0ba40009525024e016c03a80fb04762dac05980e324d9016e1c480111c6e0ba40138311060e016c0a28393025e0d7202dc02706220b941c495250022024c73886af0d6639cc73684390886139c0b5909300b609d201dc027000254940b9806f028a049c01d8017091201ac33e80fc807701bc09381730052009c00095250476122403581f901fa18cc089402980020af43c0934680030e2401480350002024c0088bec80030004014817300de08ec122806b02520a940fc4001871200a401a806124d200041c4803a80c31cac00b405984762a9a003c007005200d41c4823b007605cc037806b025207e42eb8226809f024c72c403b8126023a003c029006a0e2404980070022000472c40298052049c1c48093002201bc1bf81451cb100a60938029047a00ec0a28389012600440378e6680770cc41a180f3016601b40ed80d920d621241cd85110e2e12c43648695067a12cc25b831509ea0c8a014c029066208ec00b838d2a5d00a601d80290476049c16c8016807708ec00b829503b2060a014c145024e00a411d801680531c3c199952f12161f6c0c18c950f1601b48f280cc800f013c01d8093057a0e3444c8d9124960514003939d05721b848bc85e2800f00ec04980111b22001c900804f002e016401382bd1132492c669803b0cd2351caba806123de0dec863836b0051013e00b8059032900ee00b8059004e045c15e825f1132492c178836b047a00ec15c86f11cee08e201dc23d022e492c11a820500520ac4138803b0096522c22183b28053080c9dc82b704b607c40149029012a07cc2ab8542806f00dc2428002806f00dc2438485014100de00b92e3006e0af44a887db0ec222a4258871103ba013c98081a70332040c0a4404f802e0af402786a702dd013e454806900bd00de00b80111a0600dc03f807b014e22a464f805f00da013a053c011028e01ee03d8117075901fe008816f1c4e12149df4037802e340c008850b2162009c01b807b01de0b4a03dc027002e0b44713403789e201fc0b381ad24e100b6a05805480470034013401f81660aca00bc01f002e00dc016802300f609dc24381a3069e062203dc0eb0c723082011c02d006e008c00b801f00f603ac9348069125206dc61494df05cd01ee016801704ee00dc011801f0b1a0b7c0d183e5015603e4a6f80ec805b005c13b80370046007c61c80e100d201ec06280a7184a00b411e40a781c202d486490ab0e8e12c440582db239100b600f8017004600dc13b80e100d201ec062802d186630e438691ed08263dbc62083b5280e295a03dc02d186630e438680e1192e12cc640884324ba42ac52b88311686069405a8c2508260ed48f9921518824a5c5ed40538d0e489c88984190c5a357a024c1db04d500de00b834b068e007c09e81db05be01ea011c017055a007c011813d068e000c1a582df02a1008e00b8011055a0dcc049801f004603841608c0c8047005c01180eb24d20bcc6044023802e0e0413b8011055a0dcc0498517287a211c36c888f0cfe364401b8e66802f008c00b801f006e01a40c04037803e01b415340238046005ca928373006e31040708053018a01241c24053806e014c1c2408f80223962029c017006e0a6c619952518820dcc04984bd09c640ea024c5c10bf500de00b8011003e0b7c1928e26805f17544024023827a005c008801f000601b41a5809306e62fb200bc017035e031200bd1ef005e549400f8023002e014c0248c411866038401b8c248093163402485c11ad621ec3ea808f031223240644017827a0d541868357068a232441a906b002d008e0179525064e0f7c61a801f0512029c011825501ee038406a80ed049603242c685c109020b0c34395271d7a05ec44686ba8047))) (q (q (ReplayFast.packedGroup 6 0x120432b8050805f00c400b8033024e00b401b80bf29561f7443b87df10261d3c3ed882503aa1c3c91b830f11e623c401e8af90baa472466b90c9005e17f4ac98039011216bc2b1804d00ce161c57e808106a22bea01ec017024e00cc1938afb047a54ac1644037817e109416e81d50e1e028c50a8a0500be0f742e08a090d7a08bc19380ff22ad00b60938017084a00cc01681af140900b60938017084a00cc018802d035e05e2016c03309c6049c00b80bf084a0b740d7803727922bac55a802d15dd00de05f801703aa00cc093842529561f7c3ea80370b7e16ec47688eb07be204c3a782dd0a161c3c18c85f300722bbc2158ab5012219340cf8aeb01a2025c39840398fb222143eb83190d0e04c41084037802e0c3c12981df04b900ce00b81d5006202fc01c8037009e2c940948a0f1b321f7c3ee874f102621dc093842515e20d640198cd721924a540174037802e00c405f8037009e04a45408d6f007a25443ed87bd12824b4c0b4824d04b21bac0f88279157e07dc151403d82ca2ec491282bd007a0b12027c0170e56049a01ed45d04120cea01bc0bf002e00e4387803d006e09bc048806b1ede35fa01bc0391ede004401b812915e201ac71b403d802e0b4401390b100732d1c00b81d50072079405f805f2206213c3f094a5002d00e601c8027002e075401880bf07222bfc592812900be48dc1178a0f1ade05942ef82f7058a2afc12694a112a2048c36c891c8073005c0ea8031017e09b4168803900be00f41c88b25150208ba01ec2d3002d00e600b80bf03ea2bfc10081e280635494018803d004e00e46818b47002e0b4405f870f00be0b1c0c581bb013e04a201ccd03007a009ca928031048a049c01c94e32b52121c08480c300be04a458c809f02b606143b6823b20d649940044039807a05c40938d03004e549401880bf018600e40a78109141e074450692a31086202c37c8109141e4a8c423882512d627fc02f8103048a3ebc0278a0b072a1f3423282811c560bfc1548f04809f424c81984371f7d00e601c91011dbd00e601e81711f5e1c5c0139471272200e4718910d1246091a01cd5250062030c01e81711f5e0b94365805b09624e4409380391a06009c002811b190604ac029804f01462bfc182814c80b7439476f4053959a1d8c567404f87b653841f58693032d00a60148afe807b334c02781272a4a00e438b8031048a02fc0298487254603744218849109e41ac11d80090bae00a402d81d103ce041c0e586c3007a032c0bf81fa80b7017c05f85d7063e070c0e080b323464f142b481ed010e0854159809d1b4a231c03287850a76002c397815d140100a6479802880a754945079525025200c40418afe809f334c00b9525006202fc0938b4705ba017c027819b00c204a447d8a0f29560194033809f0c363dc43ed87df034a02cc05791cf0f7a1dbc75d8141157d013ea928031168e334c173805f002e049c16e9525047a1cac0878f710d2e096417c403192ae00c201ed2572b0d00c6029812705d2013c0138053002e0b44174819b2a4a000468183df0d4a283c01e830b06b200c2029c4f52a4a014c5078171024e00e40138109048a02fc11d80090bae13bcac486cb0e9a2b3c3168683060a458c2658b11157e186467f4053883e13d4277812702e2121c02982e507be016c02b80698476002202dd52514fa4a3468286cb0c5a02fc3868027048a04248b1823b017e002430c8b0f03f623dc47a82d680af02fc0e888c7118a0232029c127009f121c0b88fae808708ec020c383001100f6008814315e201a416c8e2680130024020402d8b9a0ed417e401b814a1e7a004c009047a006c8798b6480370024285801b16d600b4027800d23da01b2016c23d0012006c5b58717007a0d0c0348c81143e435c12f8b61096642ac0d390530206380a00dc03d00120d0c0e980691222243c11e802d02c6419c8b784bf19021704006805b0b0a162436c85cf0ba22cfc4238843148e42ac50f801b0ec22094418809d013202b40d281a70162052c5ae8371082e0ed48f98e2916c100b601e8009068601a40278053218a42ac42181a5251220c401683b50782010a029c04f001208f426184b5143e0aec5b04043a3e62d8201ec101001308f400480530b1a0b7c01e90f3059500f60eb92a3090e211ca1e888f0b6900260218009001a01b2004c07500ae1c1c021803d00ee06cc16f892916b6537c1b881b701d20e1c11e8b3505ca0c7432c812d00e2002408c8e8480132cd40d981d30012114403c82710852287403d815b16bd01ee1b8824d09f602b420a407986e207844a48079032101c607486f1051a435420c81b5035a01ec92583710de24b6c5af85cf00122874aa4807123da2d9c343807d244d01ee37581170516090471b947105f62cea03bc0570346075c03a80570e0e163416f8921115e0724a6f810c80eb015c021807503ae121c0d1834f031901d60d9863916ad00f602b858d00ea0dc472c83a901b60dc401e86670d021bc41ba407580ae16340218d572069015e02180f1067e076c16f805680db2d340a9800303462d2202dcb4d0b1a000a02acc7b0432084c795405380d203c2027c043169e0c5c0dc804103462d4a024c4bd00a5010611e804121e62a82020c23d008227ec0938049004e013c6008aa6809f01044fd80bf0e1a) (ReplayFast.packedGroup 5 0x2fc07e8905120e121c0468058800f00b4000803102ea001c0088ad506360564017805f004a2c12017c031000e00b407e80bf164a005c0178b0512320162017c02d0062001c59280fd017e4314427801115aa05644828907048a005c1ef8059011a0a7409d919c804b02fc07e8b250e1a0914054811d161a02d48948b17101e424c56284cd024e213c95140118062001c01680fd017e2c944828907002e08ec00489190cba0b5c5828f93196e2c7a003c175005a09140008389002e00c405f8007002204a40e292bd019e21140e590e10476002418f85d7279e46ac0128359005e009c5cc835b257e02140e380cb09ae3f1a017c10703ce03740934025817e16fc2dd92bd108608b4115870106221aa401383bd020e15840f380dd0cb64882008c007017e1c040ba802d048a000400b8031002223ec01980090bae02cc01b8039005e2c643438025159e00ec8cd8107157e1324093403b817e091447d8687004a02cc2eb831f11f21c041c48f01012e026c01d803d0ece21c444d81870bfe4c748899091008e15842dd866d0c16488201ec0b30bae0c7c0e188310842441c24b811f0b6615aa01dc245017e036424887470e92040c41888850091009605985d7063e1c04184802501b21d1c3a481c30f8a131c21088850466048401d402f81660c7c47d8245017e1fb45678d53004a03643a3802f0841009618480b30bae0c7c3808065004a1e943e588a102fa08cc01dd091044500963b781a9026e009201cc02d02b6056401c8b18806f02fc2eb8175048a12c4054811d160e00bc01b815900731fb4567403781660c7c16d845c805f048c092802f157d00ce11d8016805f47ac5884011871202fc0678069257a212443b906b1086070c26187010bae09448ce91a30166441c98e82330a8a159499887950efe1c9c6d28597059a19642438224800f00b41228017017e001c57f81f511e223cc95e80cf047601040314007817e1c042e08017005a091400380bf025208ec9158008800f49ac0344001802e43cc1228007002e00c400080bf15e205dc0bc8a0511d623b495e80cf00862b22003c02d0022001c0bb4011805a00440188093005e38dc7ed806b072d00be0168093006202fc09394b7001a2bc40bc839701be00ea016d0f3002f00b400b800d02ed005e0168031024e00cc8f7801705ba075405f94a50fb2221407e826903a206bc0fa805f00ba521c06587ed039500b6016803309ce00cc8fe802d817e049c00b8425006200b401780c715d100be01880170066049c0168037017e52ac3ef874f0fb6209416e870f005e2c1402f83dd013e43645868dc90b8e0c9c00491570bda)) (q (ReplayFast.packedGroup 4 0x113406186410c32103a010c32500360e7c0018023000200847ed80351c6d0086000800304da2f9c33181570c6616348878e728037012c05c40098272064c00440178ab2151c00c8242802301bc000400b80420002004c1fd057d001e0eb80090bae00042c684872879000605f8001005a09140058011024e121c00380330012175c8338f6f0051001e0088017000e002c0938487017e1c046e0884910ee08ec05f8009238a015a008c017000e00b4507800b0062049c008801b0476354c09480bf0e02002401290b1022e0b8448a839124961b8494e8612804b02fc00485d7159e0c6c01381eb25e62c4200dc1e1017e1c040b28b9f0476041c1c88009004e0a840b8931d10ea1edc143824d128100460168031002e002c0038a0f024e004400d82828023078408b916521622bfc02f8391022e2afc05f8701159e354c00886b50c5a09c412693a90f7e21dc98e80688023196405f87011136131c2eb8068801700c400b802d164a001c50a8011005e03f405f90c51086070c4278905120e09140128ad5063600cc00485d70166341c8ce91070ad24f3c0438067001500be05f80fd120a241c0128ad502be2c7c15d8b0500d20554862884910ee210c0e1870d1a0e441c98e82ef06421ffc02240258a7601a2008c03100be00b45928017024e) (q (ReplayFast.packedGroup 3 0x2404980048013007400481350ae2003a003c229000d0056136820c80170a4401340098096002c1d9400580361bd400680091a060c9411d802304da006c004833705ca45e400287f122024424a1f80152496083a002c26d066a0b940458e29002e43dc29a801909e210ec8498004803349e430c80f4802f09b43cf81610c32516464e8e3080130c9411d802304da008417295250116006c0049115220200fc0398efb00090026192823b0002008c136833700420b94045801b004a00a43f885590d7e006400b801503620024a92800309de0bac62480d702d900a6a92826d2722186464e94551c610096ac486cb05da) (ReplayFast.packedGroup 2 0x1400380090096389c00880030002024c130858d1f65001e004800d002a00240068005000e05e46c8802b01820442003c00d000a002400387811b21001e0068001000a00246c88069012600ac00593ff2892004c0018001000e098400f80a08017012c05e81ab125e1abc0058054800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30178 : (runProg 6 (evenMask 217) (s30178,get4 s30178 0) p30178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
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
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u1 Z3 1)⟩,⟨Z941,(R Z5061 u84 84),Z941,Z941⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5706,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6772 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨Z1307,Z5183,Z1307,Z1307⟩,⟨(R u12 Z2252 12),Z5807,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3097,(R Z6924 u70 70),Z3097,Z3097⟩⟩,⟨⟨Z455,(R (R Z4245 u84 84) u124 124),Z455,Z455⟩,⟨Z1503,(R Z5282 u84 84),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6143 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7341 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,(R Z4770 u84 84),Z691,Z691⟩,⟨Z1813,Z5537,Z1813,Z1813⟩,⟨Z2647,Z6540,Z2647,Z2647⟩,⟨Z3501,(R Z7626 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3706,(R (R Z7802 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z5104,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2104 u42 42),Z5728,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2952 113),Z6817,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3878,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1356,(R Z5218 u84 84),Z1356,Z1356⟩,⟨Z2330,(R Z5862 u124 124),Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R (R (R (R Z6985 u40 40) u70 70) u94 94) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4468,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5307 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6280,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3317,(R Z7383 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),Z4805,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1847,Z5574,Z1847,Z1847⟩,⟨(R Z2696 u84 84),Z6600,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3539,(R Z7650 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u65 Z70 65)⟩,⟨(R u88 Z1216 88),Z5134,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2172 106),(R Z5752 u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2997 106),(R (R Z6837 u94 94) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4016,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1398,(R Z5244 u84 84),Z1398,Z1398⟩,⟨Z2363,Z5984,Z2363,Z2363⟩,⟨Z3215,(R (R Z7034 u70 70) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u12 Z580 12),Z4580,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5460,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z6412,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,(R (R Z7448 u85 85) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z753 79),Z4832,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1899,Z5608,Z1899,Z1899⟩,⟨Z2767,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2767,Z2767⟩,⟨Z3578,(R Z7685 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1268,Z5153,Z1268,Z1268⟩,⟨Z2211,(R Z5781 u124 124),Z2211,Z2211⟩,⟨(R u127 Z3056 127),(R Z6872 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4197 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1421,(R Z5264 u84 84),Z1421,Z1421⟩,⟨Z2384,(R Z6052 u70 70),Z2384,Z2384⟩,⟨(R u127 Z3249 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4704 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1761,(R Z5501 u124 124),Z1761,Z1761⟩,⟨(R u49 Z2596 49),(R Z6476 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3434,(R Z7584 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z787 79),Z4865,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1930,Z5668,Z1930,Z1930⟩,⟨(R u127 Z2837 127),(R Z6719 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3619,(R (R Z7723 u94 94) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R (R Z7761 u108 108) u118 118),(R u1 Z7 1)⟩,⟨Z963,(R Z5065 u84 84),Z963,Z963⟩,⟨(R Z1999 u40 40),Z5713,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2912,(R Z6781 u85 85),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z1316 82),(R Z5190 u124 124),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u12 Z2262 12),(R Z5812 u124 124),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u63 Z3128 63),(R (R Z6930 u70 70) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u12 Z471 12),Z4320,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1510,(R Z5289 u84 84),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6164 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z7354,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,(R Z4774 u84 84),Z695,Z695⟩,⟨Z1818,Z5541,Z1818,Z1818⟩,⟨Z2660,Z6548,Z2660,Z2660⟩,⟨Z3508,(R Z7635 u94 94),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3722,(R Z7811 u108 108),(R (R u65 Z34 65) u81 81)⟩,⟨Z1129,Z5109,Z1129,Z1129⟩,⟨(R u106 Z2110 106),Z5739,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2958 113),(R Z6824 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3882,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1369,(R Z5223 u84 84),Z1369,Z1369⟩,⟨Z2343,(R Z5868 u124 124),Z2343,Z2343⟩,⟨Z3186,(R (R Z6996 u70 70) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z531 15),Z4516,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1606,(R Z5311 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2514 49),(R Z6302 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,(R Z7395 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z741 15),(R Z4811 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5581,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2700,Z6616,Z2700,Z2700⟩,⟨Z3553,(R Z7662 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R (R Z7844 u108 108) u118 118),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5138,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2182 106),(R Z5759 u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3009,(R (R Z6841 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z343 79),Z4140,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1402 12),(R Z5248 u84 84),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2370 u42 42),(R Z5988 u94 94),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7100 u40 40) u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u12 Z586 12),Z4604,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5469,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6432 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3393,(R (R (R Z7471 u40 40) u85 85) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z758,Z4848,Z758,Z758⟩,⟨Z1906,Z5640,Z1906,Z1906⟩,⟨(R Z2777 u22 22),Z6660,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3593,(R Z7694 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3816,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1286 u81 81),Z5157,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2231,Z5785,Z2231,Z2231⟩,⟨(R u127 Z3063 127),(R (R Z6876 u108 108) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4212 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5268 u84 84),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2388,(R (R (R Z6075 u40 40) u70 70) u104 104),Z2388,Z2388⟩,⟨(R u127 Z3253 127),(R Z7163 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4731 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,(R Z5506 u124 124),Z1783,Z1783⟩,⟨(R u49 Z2609 49),(R Z6488 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3452,(R Z7592 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R Z810 u76 76),Z4872,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1934,Z5672,Z1934,Z1934⟩,⟨(R u127 Z2849 127),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3635,(R Z7727 u94 94),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,(R (R Z7778 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5070 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2025 u104 104),Z5717,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2926 49),(R (R Z6791 u85 85) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1323 82),(R Z5209 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2303,Z5824,Z2303,Z2303⟩,⟨(R u127 Z3151 127),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4363 u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1519,(R Z5299 u84 84),Z1519,Z1519⟩,⟨(R Z2476 u40 40),(R Z6252 u94 94),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3274 63),(R (R Z7370 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4780 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1826,Z5551,Z1826,Z1826⟩,⟨Z2667,Z6568,Z2667,Z2667⟩,⟨Z3515,(R Z7639 u94 94),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u1 Z39 1)⟩,⟨(R Z1153 u24 24),Z5117,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2116 106),Z5744,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2976,Z6828,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z305 15),Z3934,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1382,(R Z5231 u84 84),Z1382,Z1382⟩,⟨Z2348,(R Z5872 u124 124),Z2348,Z2348⟩,⟨Z3196,(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),Z4540,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),(R Z5429 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2525 113),(R (R (R Z6324 u40 40) u85 85) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R Z7424 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),Z4820,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5586 u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2707 49),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3561,(R (R Z7669 u40 40) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1238,Z5143,Z1238,Z1238⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5766 u124 124),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3018,(R Z6851 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z354,Z4156,Z354,Z354⟩,⟨(R u12 Z1406 12),(R Z5255 u84 84),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2376,(R (R Z6004 u40 40) u104 104),Z2376,Z2376⟩,⟨(R u63 Z3233 63),(R (R Z7111 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u12 Z590 12),Z4620,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R Z1734 u42 42),Z5478,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2569 113),(R Z6450 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,(R (R (R Z7481 u85 85) u108 108) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z762 15),Z4853,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1913,Z5653,Z1913,Z1913⟩,⟨(R u63 Z2808 63),(R (R Z6684 u108 108) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3602,(R Z7701 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z164,Z3826,Z164,Z164⟩,⟨Z1291,Z5162,Z1291,Z1291⟩,⟨(R Z2238 u108 108),Z5790,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3086,(R Z6881 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),(R Z4217 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1465,(R Z5273 u84 84),Z1465,Z1465⟩,⟨(R u106 Z2392 106),Z6108,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3257 127),(R Z7168 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4756,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1796,Z5522,Z1796,Z1796⟩,⟨(R u113 Z2623 113),(R Z6504 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,Z7611,Z3458,Z3458⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z4890,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z1944,(R Z5678 u124 124),Z1944,Z1944⟩,⟨Z2859,(R (R Z6729 u70 70) u118 118),Z2859,Z2859⟩,⟨Z3642,(R Z7731 u94 94),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R (R Z7789 u108 108) u118 118),(R u65 Z21 65)⟩,⟨Z990,Z5093,Z990,Z990⟩,⟨Z2083,Z5722,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z251,Z3868,Z251,Z251⟩,⟨(R u82 Z1334 82),(R Z5213 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2326,(R Z5855 u124 124),Z2326,Z2326⟩,⟨(R u127 Z3162 127),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4436,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5303 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6266 u40 40) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3298 127),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4799,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1833,(R Z5557 u124 124),Z1833,Z1833⟩,⟨Z2679,Z6580,Z2679,Z2679⟩,⟨Z3522,Z7644,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u65 Z63 65)⟩,⟨(R Z1181 u85 85),(R Z5125 u124 124),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 Z2168 106),(R Z5748 u124 124),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2988 u42 42),(R Z6833 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z317 15),Z4008,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1392,(R Z5235 u84 84),Z1392,Z1392⟩,⟨Z2356,Z5960,Z2356,Z2356⟩,⟨Z3200,(R (R (R Z7021 u40 40) u70 70) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u12 Z569 12),(R Z4548 u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1655 u94 94),Z5446,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2530 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3341,(R (R Z7436 u85 85) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z749 79),(R Z4824 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,Z5599,Z1885,Z1885⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6640 u40 40) u104 104),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3572,(R Z7673 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1262,Z5147,Z1262,Z1262⟩,⟨Z2191,Z5776,Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R (R Z6866 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4184 u124 124),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u12 Z1411 12),(R Z5259 u84 84),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u106 Z2380 106),(R Z6022 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3241 63),(R Z7124 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4680,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1749 106),(R Z5486 u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6466 u40 40) u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3418,(R Z7573 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z766 15),(R Z4857 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1920,Z5660,Z1920,Z1920⟩,⟨(R u63 Z2824 63),(R Z6712 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3615,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3830,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1298,Z5178,Z1298,Z1298⟩,⟨Z2248,Z5802,Z2248,Z2248⟩,⟨Z3093,(R (R (R Z6894 u40 40) u70 70) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),(R Z4237 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5277 u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2401,(R Z6128 u94 94),Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R Z7332 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z685,Z4764,Z685,Z685⟩,⟨Z1800,Z5532,Z1800,Z1800⟩,⟨(R u113 Z2634 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R (R Z7615 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z922,(R Z4903 u124 124),Z922,Z922⟩,⟨(R (R Z1971 u104 104) u118 118),Z5701,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2881 u24 24),(R (R Z6741 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3649,(R (R Z7748 u40 40) u104 104),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R (R Z7753 u40 40) u104 104),(R u1 Z4 1)⟩,⟨Z960,(R Z5062 u84 84),Z960,Z960⟩,⟨Z1977,(R Z5707 u124 124),Z1977,Z1977⟩,⟨(R u88 Z2892 88),(R Z6774 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z195 1),Z3845,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1310 u18 18),Z5186,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2259,(R Z5809 u124 124),Z2259,Z2259⟩,⟨Z3124,(R (R (R Z6925 u40 40) u70 70) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z459,(R (R Z4247 u84 84) u124 124),Z459,Z459⟩,⟨Z1504,(R (R Z5283 u84 84) u124 124),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6144 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z692,(R Z4771 u84 84),Z692,Z692⟩,⟨Z1814,Z5538,Z1814,Z1814⟩,⟨Z2652,(R (R Z6542 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3503,(R Z7630 u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7803 u108 108),(R u65 Z28 65)⟩,⟨Z1038,Z5105,Z1038,Z1038⟩,⟨(R Z2105 u42 42),Z5729,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2953 113),(R Z6818 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z269,Z3879,Z269,Z269⟩,⟨Z1362,(R Z5219 u84 84),Z1362,Z1362⟩,⟨Z2338,(R Z5864 u124 124),Z2338,Z2338⟩,⟨Z3175,(R (R (R Z6987 u70 70) u94 94) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4500,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5308 u84 84) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6288 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z7389 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z4807,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1848,(R Z5575 u124 124),Z1848,Z1848⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z6603 u40 40) u104 104),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3540,(R (R Z7653 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3758,(R (R Z7831 u40 40) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 Z1217 88),Z5135,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2179 106),Z5755,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2998,(R Z6838 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z335 79),Z4036,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1399,(R (R Z5245 u84 84) u124 124),Z1399,Z1399⟩,⟨Z2364,(R Z5985 u94 94),Z2364,Z2364⟩,⟨(R Z3224 u118 118),(R Z7063 u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4584 u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5462 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6416,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3378,(R (R Z7451 u85 85) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),Z4838,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1900,Z5614,Z1900,Z1900⟩,⟨Z2770,(R (R Z6651 u40 40) u104 104),Z2770,Z2770⟩,⟨Z3579,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3811,Z141,Z141⟩,⟨Z1280,Z5154,Z1280,Z1280⟩,⟨Z2212,Z5782,Z2212,Z2212⟩,⟨(R u127 Z3057 127),Z6873,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R Z4199 u84 84),Z406,Z406⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5265 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u106 Z2385 106),(R Z6054 u70 70),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3250 127),(R (R Z7155 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4708,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,Z5503,Z1765,Z1765⟩,⟨(R u49 Z2597 49),Z6480,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3437,(R (R Z7586 u94 94) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z788 79),(R Z4866 u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1931,Z5669,Z1931,Z1931⟩,⟨(R u127 Z2840 127),(R (R Z6720 u70 70) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3620,(R (R Z7724 u94 94) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R Z7762 u108 108),(R u1 Z8 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5067 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2001 u40 40),Z5714,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2914 49),(R (R Z6782 u85 85) u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3858,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1317,Z5191,Z1317,Z1317⟩,⟨(R Z2263 u42 42),Z5813,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3136 63),(R (R Z6934 u70 70) u85 85),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4336,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1512,(R (R Z5290 u84 84) u124 124),Z1512,Z1512⟩,⟨Z2454,Z6168,Z2454,Z2454⟩,⟨(R u63 Z3271 63),(R (R Z7355 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z697,(R Z4775 u84 84),Z697,Z697⟩,⟨Z1820,Z5547,Z1820,Z1820⟩,⟨Z2664,(R Z6552 u108 108),Z2664,Z2664⟩,⟨Z3510,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z35,Z3724,(R Z7815 u118 118),Z35⟩,⟨Z1141,Z5112,Z1141,Z1141⟩,⟨(R u106 Z2112 106),Z5740,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2961,Z6825,Z2961,Z2961⟩⟩,⟨⟨(R Z273 u22 22),Z3883,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1371,(R Z5224 u84 84),Z1371,Z1371⟩,⟨Z2344,(R Z5869 u124 124),Z2344,Z2344⟩,⟨Z3188,(R Z6998 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),Z4520,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),(R (R Z5312 u84 84) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2515 49),(R (R Z6308 u85 85) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,Z7396,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z742 79),Z4815,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5582 u124 124),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2701 49),Z6628,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3557,(R Z7665 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R Z7846 u108 108) u118 118),(R u1 Z91 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5139,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5760,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z3010 106),(R Z6843 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4148,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1403,(R Z5249 u84 84),Z1403,Z1403⟩,⟨Z2372,Z5992,Z2372,Z2372⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7102 u108 108),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u12 Z587 12),Z4608,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5470,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6436,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3394,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4849,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1907,Z5642,Z1907,Z1907⟩,⟨(R Z2778 u22 22),(R Z6668 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3595,(R (R Z7695 u94 94) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3817,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1287 u81 81),Z5159,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2235,(R Z5786 u124 124),Z2235,Z2235⟩,⟨(R Z3068 u124 124),(R Z6877 u108 108),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4213 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1447,(R Z5269 u84 84),Z1447,Z1447⟩,⟨Z2389,(R (R (R Z6076 u40 40) u70 70) u104 104),Z2389,Z2389⟩,⟨(R u127 Z3254 127),(R Z7164 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4732 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1786,(R Z5508 u124 124),Z1786,Z1786⟩,⟨(R u49 Z2610 49),Z6492,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,(R Z7595 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4873,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1941,Z5674,Z1941,Z1941⟩,⟨(R u127 Z2850 127),(R (R Z6726 u70 70) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3637,(R (R Z7728 u94 94) u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R (R Z7779 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z978,(R (R Z5071 u84 84) u124 124),Z978,Z978⟩,⟨(R Z2027 u104 104),Z5719,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6792 u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3863,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1324,(R Z5210 u84 84),Z1324,Z1324⟩,⟨Z2304,(R Z5826 u124 124),Z2304,Z2304⟩,⟨(R u127 Z3152 127),(R (R Z6966 u70 70) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z502,(R Z4364 u124 124),Z502,Z502⟩,⟨(R Z1522 u22 22),(R Z5300 u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2477,Z6256,Z2477,Z2477⟩,⟨(R u127 Z3292 127),(R Z7372 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4781 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1827,Z5553,Z1827,Z1827⟩,⟨Z2668,Z6572,Z2668,Z2668⟩,⟨Z3517,(R Z7640 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u1 Z40 1)⟩,⟨(R Z1154 u24 24),Z5118,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2119 106),(R Z5745 u124 124),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2978,(R Z6829 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),(R Z3981 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,(R Z5232 u84 84),Z1388,Z1388⟩,⟨Z2350,Z5874,Z2350,Z2350⟩,⟨Z3197,(R (R (R Z7018 u40 40) u70 70) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z4544,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),Z5437,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2526 113),(R Z6328 u85 85),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R (R (R Z7427 u40 40) u85 85) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z746 79),Z4821,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5587,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2719 49),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3563,(R (R Z7670 u40 40) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1257,Z5144,Z1257,Z1257⟩,⟨(R u106 Z2187 106),Z5767,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3019 63),(R Z6861 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4168,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1407,(R (R Z5256 u84 84) u124 124),Z1407,Z1407⟩,⟨Z2377,Z6008,Z2377,Z2377⟩,⟨(R u63 Z3234 63),(R Z7116 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u12 Z591 12),Z4636,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1735,(R Z5479 u124 124),Z1735,Z1735⟩,⟨(R u113 Z2570 113),(R Z6452 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3412,(R (R Z7486 u85 85) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4854,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1917,Z5654,Z1917,Z1917⟩,⟨(R u63 Z2811 63),(R Z6688 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3603,(R (R Z7707 u94 94) u108 108),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z174,Z3827,Z174,Z174⟩,⟨Z1292,(R Z5163 u124 124),Z1292,Z1292⟩,⟨(R Z2240 u108 108),Z5792,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3087,Z6882,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),(R Z4219 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,(R Z5274 u84 84),Z1470,Z1470⟩,⟨(R u106 Z2393 106),(R Z6112 u85 85),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3258 127),(R Z7295 u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,Z4757,Z669,Z669⟩,⟨Z1797,Z5523,Z1797,Z1797⟩,⟨(R u113 Z2624 113),(R (R (R Z6505 u40 40) u94 94) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,(R (R Z7612 u40 40) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z4892 u124 124),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R Z1945 u40 40),Z5679,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2860,(R Z6730 u70 70),Z2860,Z2860⟩,⟨Z3644,(R (R Z7734 u40 40) u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u65 Z23 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z5094,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2095,(R Z5723 u124 124),Z2095,Z2095⟩,⟨(R u113 Z2943 113),Z6812,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z258,Z3873,Z258,Z258⟩,⟨(R Z1337 u94 94),(R Z5214 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2327,Z5857,Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R (R Z6977 u70 70) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4456,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5304 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6268 u40 40) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3299 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4800,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1834,Z5558,Z1834,Z1834⟩,⟨Z2685,(R Z6584 u108 108),Z2685,Z2685⟩,⟨Z3524,(R (R Z7645 u40 40) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3745,(R (R Z7827 u40 40) u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5128,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2169 106),Z5749,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z2989 u42 42),(R (R Z6834 u94 94) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z318 15),Z4009,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1393,(R Z5236 u84 84),Z1393,Z1393⟩,⟨Z2357,Z5968,Z2357,Z2357⟩,⟨Z3201,(R (R Z7027 u70 70) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u12 Z574 12),Z4552,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1659,Z5450,Z1659,Z1659⟩,⟨(R u113 Z2531 113),(R Z6348 u85 85),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R (R (R (R Z7437 u40 40) u85 85) u94 94) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),Z4825,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,Z5604,Z1886,Z1886⟩,⟨Z2755,(R (R Z6643 u40 40) u104 104),Z2755,Z2755⟩,⟨Z3574,(R Z7679 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1264,Z5148,Z1264,Z1264⟩,⟨Z2197,(R Z5777 u124 124),Z2197,Z2197⟩,⟨(R u63 Z3031 63),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4188,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1412,(R Z5260 u84 84),Z1412,Z1412⟩,⟨(R u106 Z2381 106),Z6026,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3245 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4688 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1752 106),Z5495,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6467 u40 40) u104 104),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3420,Z7574,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z767 15),Z4858,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1922,(R Z5661 u124 124),Z1922,Z1922⟩,⟨(R u63 Z2826 63),(R Z6713 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3616,(R (R (R Z7715 u40 40) u94 94) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3831,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1300,Z5179,Z1300,Z1300⟩,⟨(R u12 Z2249 12),Z5803,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3094,(R (R Z6896 u70 70) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z449 65),(R Z4239 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1496 u94 94),(R Z5279 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6132,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),Z7333,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z688,(R Z4766 u124 124),Z688,Z688⟩,⟨Z1808,Z5533,Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R (R Z6528 u94 94) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z924,(R Z5058 u84 84),Z924,Z924⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5703 u124 124),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6744,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3651,(R (R (R Z7749 u40 40) u104 104) u108 108),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R Z7759 u108 108),(R u1 Z5 1)⟩,⟨Z961,(R Z5063 u84 84),Z961,Z961⟩,⟨Z1989,Z5708,Z1989,Z1989⟩,⟨(R u88 Z2903 88),(R Z6777 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z199 1),Z3847,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1311,(R Z5188 u124 124),Z1311,Z1311⟩,⟨(R u12 Z2260 12),Z5810,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u63 Z3125 63),(R (R Z6927 u70 70) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4249 u84 84),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1506,(R Z5284 u84 84),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6152 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7348 u94 94) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z693,(R Z4772 u84 84),Z693,Z693⟩,⟨Z1815,Z5539,Z1815,Z1815⟩,⟨Z2654,(R (R Z6543 u40 40) u104 104),Z2654,Z2654⟩,⟨Z3505,(R Z7633 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R Z7809 u108 108),(R u65 Z30 65)⟩,⟨(R Z1046 u22 22),Z5106,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2107 u42 42),(R Z5730 u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2955 113),Z6819,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3880,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1364,(R (R Z5220 u84 84) u124 124),Z1364,Z1364⟩,⟨Z2339,Z5865,Z2339,Z2339⟩,⟨Z3177,(R (R Z6988 u70 70) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4508 u124 124),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5309 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),Z6292,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3319,(R (R Z7390 u108 108) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),Z4809,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1854,Z5578,Z1854,Z1854⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6604 u40 40) u104 104),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3542,(R Z7655 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R (R (R Z7832 u40 40) u104 104) u118 118),Z88⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5136 u124 124),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2180 106),Z5757,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3001 106),Z6839,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4121 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u12 Z1400 12),(R Z5246 u84 84),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2368,(R Z5986 u94 94),Z2368,Z2368⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7070 u85 85),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u12 Z584 12),Z4592,(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5463,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2542 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z755 79),Z4839,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1901,(R Z5615 u124 124),Z1901,Z1901⟩,⟨(R Z2775 u22 22),(R (R Z6652 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3589,(R (R Z7692 u94 94) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3813,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1282 u81 81),(R Z5155 u124 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2214,Z5783,Z2214,Z2214⟩,⟨(R u127 Z3061 127),(R Z6874 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4209 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5266 u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2386 106),(R (R Z6060 u70 70) u94 94),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3251 127),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4716 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R Z5504 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2598 49),Z6483,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3439,(R (R Z7590 u40 40) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z793 79),Z4867,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1932,(R Z5670 u124 124),Z1932,Z1932⟩,⟨(R u127 Z2846 127),(R Z6721 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3632,(R (R (R Z7725 u94 94) u108 108) u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R Z7766 u118 118),(R u1 Z9 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5068 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2002 u40 40),(R Z5715 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3859,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1318,(R Z5192 u124 124),Z1318,Z1318⟩,⟨Z2295,(R Z5814 u124 124),Z2295,Z2295⟩,⟨(R u63 Z3138 63),(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z491,Z4356,Z491,Z491⟩,⟨Z1513,(R Z5291 u84 84),Z1513,Z1513⟩,⟨Z2466,Z6244,Z2466,Z2466⟩,⟨(R u63 Z3272 63),(R Z7360 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z704,(R Z4778 u84 84),Z704,Z704⟩,⟨Z1821,Z5548,Z1821,Z1821⟩,⟨Z2665,Z6556,Z2665,Z2665⟩,⟨Z3512,(R Z7637 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u1 Z36 1)⟩,⟨Z1148,(R Z5113 u124 124),Z1148,Z1148⟩,⟨(R u106 Z2113 106),(R Z5741 u124 124),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2965,Z6826,Z2965,Z2965⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1377,(R Z5225 u84 84),Z1377,Z1377⟩,⟨Z2345,Z5870,Z2345,Z2345⟩,⟨Z3194,(R (R (R Z7002 u40 40) u70 70) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),Z4524,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),Z5420,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2518 49),(R Z6312 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R (R (R Z7416 u40 40) u85 85) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),Z4816,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1867 u104 104),(R Z5584 u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2705 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3559,(R (R Z7667 u40 40) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7848 u108 108) u118 118),(R u1 Z92 1)⟩,⟨Z1235,Z5140,Z1235,Z1235⟩,⟨(R (R u106 Z2184 106) u108 108),Z5764,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u106 Z3011 106),(R Z6846 u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4153,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u12 Z1404 12),(R Z5252 u84 84),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2374 u42 42),Z5996,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7107 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u12 Z588 12),Z4612,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1712,(R Z5471 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2547 49),(R Z6444 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R (R (R Z7473 u40 40) u85 85) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z760 15),Z4850,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R Z5650 u124 124),Z1911,Z1911⟩,⟨(R Z2779 u22 22),Z6672,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3596,(R Z7697 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z160,Z3820,Z160,Z160⟩,⟨Z1288,Z5160,Z1288,Z1288⟩,⟨(R Z2236 u108 108),Z5787,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3073,Z6878,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z426 1),(R Z4215 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,(R Z5271 u84 84),Z1452,Z1452⟩,⟨Z2390,(R (R Z6084 u70 70) u108 108),Z2390,Z2390⟩,⟨(R u127 Z3255 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4751 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1788,Z5510,Z1788,Z1788⟩,⟨(R u113 Z2621 113),(R Z6496 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,(R (R Z7598 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4874 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1942,Z5676,Z1942,Z1942⟩,⟨(R u127 Z2852 127),(R Z6727 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3639,(R Z7729 u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u65 Z19 65)⟩,⟨Z979,(R Z5072 u84 84),Z979,Z979⟩,⟨(R Z2028 u104 104),Z5720,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2929 49),Z6806,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3864,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u82 Z1328 82),(R Z5211 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2318,(R Z5833 u124 124),Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R Z6972 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4408,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1525 u22 22),(R (R Z5301 u84 84) u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2478 u40 40),Z6260,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3293 127),(R Z7375 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4782 u84 84) u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1828,Z5555,Z1828,Z1828⟩,⟨Z2670,(R (R Z6575 u40 40) u104 104),Z2670,Z2670⟩,⟨Z3519,(R (R Z7641 u94 94) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u1 Z42 1)⟩,⟨(R u88 Z1161 88),Z5121,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,Z5746,Z2135,Z2135⟩,⟨(R Z2986 u42 42),(R Z6830 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3983 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1389,(R (R Z5233 u84 84) u124 124),Z1389,Z1389⟩,⟨Z2351,Z5914,Z2351,Z2351⟩,⟨Z3198,(R (R (R Z7019 u40 40) u70 70) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z562 u76 76),(R Z4545 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u88 Z1649 88),Z5439,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2527 113),(R (R Z6332 u85 85) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R (R Z7429 u85 85) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z747 79),Z4822,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,Z5589,Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3564,(R (R (R Z7671 u40 40) u104 104) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1259,Z5145,Z1259,Z1259⟩,⟨(R (R u106 Z2188 106) u108 108),Z5774,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3023 63),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4172,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u12 Z1408 12),(R Z5257 u84 84),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2378,(R Z6012 u108 108),Z2378,Z2378⟩,⟨(R u63 Z3237 63),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R Z4644 u124 124),Z618,Z618⟩,⟨(R Z1736 u42 42),Z5480,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6456,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3413,(R Z7567 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4855,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1918,Z5655,Z1918,Z1918⟩,⟨(R u63 Z2814 63),(R Z6696 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,(R (R (R Z7712 u40 40) u94 94) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z180,Z3828,Z180,Z180⟩,⟨Z1294,Z5164,Z1294,Z1294⟩,⟨Z2241,Z5793,Z2241,Z2241⟩,⟨Z3091,(R Z6883 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),(R Z4229 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1471,(R (R Z5275 u84 84) u124 124),Z1471,Z1471⟩,⟨Z2394,Z6120,Z2394,Z2394⟩,⟨(R u127 Z3259 127),(R (R (R Z7300 u40 40) u85 85) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,Z4758,Z671,Z671⟩,⟨Z1798,Z5529,Z1798,Z1798⟩,⟨(R u113 Z2632 113),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,(R (R (R Z7613 u40 40) u104 104) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4899 u124 124),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R Z1948 u40 40),Z5686,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2870,(R Z6737 u94 94),Z2870,Z2870⟩,⟨Z3645,(R Z7736 u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R (R Z7800 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z5098,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2096,Z5724,Z2096,Z2096⟩,⟨(R u113 Z2946 113),Z6815,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z260,Z3874,Z260,Z260⟩,⟨Z1341,(R Z5216 u84 84),Z1341,Z1341⟩,⟨Z2328,(R Z5858 u124 124),Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R Z6979 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4460,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5305 u84 84) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2503 u108 108),Z6272,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3300 127),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4803,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1838,(R Z5564 u124 124),Z1838,Z1838⟩,⟨(R Z2694 u124 124),Z6588,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3525,(R Z7647 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5129,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2170 106),(R Z5750 u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2990 u42 42),(R Z6835 u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z4011,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R Z5237 u84 84),Z1394,Z1394⟩,⟨Z2358,Z5980,Z2358,Z2358⟩,⟨Z3203,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u12 Z576 12),Z4577,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5455,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z6404,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,(R (R Z7440 u85 85) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),Z4827,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1894,(R Z5606 u124 124),Z1894,Z1894⟩,⟨Z2761,(R (R Z6644 u40 40) u104 104),Z2761,Z2761⟩,⟨Z3575,(R (R Z7680 u108 108) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1265,Z5151,Z1265,Z1265⟩,⟨Z2198,Z5779,Z2198,Z2198⟩,⟨(R u63 Z3036 63),(R (R Z6868 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4193 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u12 Z1413 12),(R Z5262 u84 84),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2382,Z6028,Z2382,Z2382⟩,⟨(R u63 Z3247 63),(R Z7147 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4692,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u106 Z1753 106),(R Z5497 u124 124),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2594,(R (R Z6468 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3432,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z768 15),Z4859,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,Z5663,Z1923,Z1923⟩,⟨Z2829,(R Z6715 u70 70),Z2829,Z2829⟩,⟨Z3617,(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3832,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1301,(R Z5181 u124 124),Z1301,Z1301⟩,⟨Z2250,Z5804,Z2250,Z2250⟩,⟨Z3095,(R Z6920 u70 70),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z450 65),(R Z4241 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5280 u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6136,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R (R Z7336 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z689,Z4767,Z689,Z689⟩,⟨Z1809,Z5534,Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R Z6532 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R (R Z7617 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z937,(R Z5059 u84 84),Z937,Z937⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5704,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6746 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3654,(R (R Z7750 u40 40) u104 104),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R Z7760 u108 108),(R u1 Z6 1)⟩,⟨Z962,(R Z5064 u84 84),Z962,Z962⟩,⟨Z1990,Z5711,Z1990,Z1990⟩,⟨(R (R Z2906 u104 104) u118 118),Z6778,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3848,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1312 u18 18),Z5189,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u12 Z2261 12),Z5811,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u63 Z3127 63),(R Z6929 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4251 u84 84),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1507,(R Z5288 u84 84),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6156,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7349 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,(R Z4773 u84 84),Z694,Z694⟩,⟨Z1817,(R Z5540 u124 124),Z1817,Z1817⟩,⟨Z2658,(R (R Z6544 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3506,(R Z7634 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R (R Z7810 u108 108) u118 118),(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),Z5107,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2108 u42 42),Z5731,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2956 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3881,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1366,(R Z5221 u84 84),Z1366,Z1366⟩,⟨Z2342,(R Z5866 u124 124),Z2342,Z2342⟩,⟨Z3182,(R (R (R Z6994 u40 40) u70 70) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z524 15),Z4513,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5310 u84 84) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6300 u85 85),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z7391 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),Z4810,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1860,(R Z5579 u124 124),Z1860,Z1860⟩,⟨(R (R Z2699 u84 84) u124 124),Z6608,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3543,(R (R Z7660 u40 40) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R (R Z7835 u108 108) u118 118),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5137,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2181 106),Z5758,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z3008 106),Z6840,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4123 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1401,(R Z5247 u84 84),Z1401,Z1401⟩,⟨(R Z2369 u42 42),(R Z5987 u94 94),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R Z3226 u94 94),(R (R (R Z7075 u40 40) u85 85) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u12 Z585 12),Z4600,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5464,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),Z6428,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,(R (R (R Z7470 u40 40) u85 85) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),Z4840,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1905,(R Z5623 u124 124),Z1905,Z1905⟩,⟨(R Z2776 u22 22),(R Z6656 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3591,(R Z7693 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3814,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1285 u81 81),Z5156,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2229,(R Z5784 u124 124),Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6875 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4211 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5267 u84 84),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u106 Z2387 106),(R Z6064 u70 70),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3252 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4720,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1782,Z5505,Z1782,Z1782⟩,⟨(R u49 Z2607 49),(R Z6486 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3451,Z7591,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z794 79),Z4870,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1933,Z5671,Z1933,Z1933⟩,⟨(R u127 Z2847 127),(R Z6723 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3633,(R (R Z7726 u94 94) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u1 Z12 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5069 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2024 u104 104),Z5716,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6790 u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z1322 82),(R Z5208 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2300,(R Z5816 u124 124),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R (R (R Z6941 u70 70) u85 85) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4361 u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1516,(R Z5298 u84 84),Z1516,Z1516⟩,⟨Z2467,Z6248,Z2467,Z2467⟩,⟨(R u63 Z3273 63),(R (R Z7363 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z710,(R Z4779 u84 84),Z710,Z710⟩,⟨Z1822,Z5550,Z1822,Z1822⟩,⟨Z2666,(R Z6564 u118 118),Z2666,Z2666⟩,⟨Z3514,(R (R Z7638 u94 94) u108 108),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R (R Z7820 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R Z1151 u24 24),Z5114,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2115 106),Z5742,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2966,(R Z6827 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z302 15),Z3886,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1381,(R Z5230 u84 84),Z1381,Z1381⟩,⟨Z2347,(R Z5871 u124 124),Z2347,Z2347⟩,⟨Z3195,(R (R (R Z7009 u40 40) u70 70) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),Z4536,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,Z5427,Z1629,Z1629⟩,⟨(R u49 Z2524 49),(R Z6320 u85 85),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R (R Z7423 u85 85) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),Z4817,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1868 u108 108),Z5585,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2706 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,(R (R (R Z7668 u40 40) u104 104) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R Z7852 u118 118),(R u1 Z100 1)⟩,⟨Z1236,Z5142,Z1236,Z1236⟩,⟨(R (R u106 Z2185 106) u108 108),Z5765,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z3013 u124 124),(R (R Z6849 u40 40) u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z353,Z4155,Z353,Z353⟩,⟨Z1405,(R Z5254 u84 84),Z1405,Z1405⟩,⟨(R u106 Z2375 106),(R (R Z6003 u40 40) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3232 63),Z7108,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4616 u124 124),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R Z1733 u42 42),Z5477,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2549 49),Z6448,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R (R Z7480 u85 85) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z761 15),Z4851,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1912,(R Z5652 u124 124),Z1912,Z1912⟩,⟨Z2806,(R Z6676 u108 108),Z2806,Z2806⟩,⟨Z3598,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3823,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1289,Z5161,Z1289,Z1289⟩,⟨(R Z2237 u108 108),(R Z5788 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3085,(R Z6879 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z434 65),(R Z4216 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1464,(R Z5272 u84 84),Z1464,Z1464⟩,⟨(R u106 Z2391 106),(R Z6100 u70 70),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3256 127),(R Z7166 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4754,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1789,(R Z5519 u124 124),Z1789,Z1789⟩,⟨(R u113 Z2622 113),(R Z6500 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,(R Z7607 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4875,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1943,Z5677,Z1943,Z1943⟩,⟨Z2855,(R Z6728 u70 70),Z2855,Z2855⟩,⟨Z3641,(R (R Z7730 u94 94) u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R Z7788 u108 108),(R u65 Z20 65)⟩,⟨Z980,Z5092,Z980,Z980⟩,⟨Z2029,Z5721,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6807 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,Z3866,Z249,Z249⟩,⟨(R u82 Z1329 82),(R Z5212 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2319,Z5853,Z2319,Z2319⟩,⟨(R u127 Z3154 127),(R Z6974 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4428,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1526 u22 22),(R Z5302 u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2479 u40 40),Z6264,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3294 127),(R (R Z7377 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4783 u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1832,Z5556,Z1832,Z1832⟩,⟨Z2671,(R (R Z6576 u40 40) u104 104),Z2671,Z2671⟩,⟨Z3521,(R Z7642 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R u1 Z44 1)⟩,⟨(R u88 Z1162 88),Z5123,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2167 106),Z5747,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2987,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z315 15),Z4000,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1390,(R Z5234 u84 84),Z1390,Z1390⟩,⟨Z2352,(R Z5956 u70 70),Z2352,Z2352⟩,⟨Z3199,(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u12 Z567 12),(R Z4547 u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u88 Z1650 88),Z5445,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2528 113),(R Z6336 u85 85),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3335,(R Z7431 u85 85),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z748 79),Z4823,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1873,(R Z5596 u124 124),Z1873,Z1873⟩,⟨(R u113 Z2743 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3566,(R (R Z7672 u40 40) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1260,(R Z5146 u124 124),Z1260,Z1260⟩,⟨Z2189,Z5775,Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R (R Z6865 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4176,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u12 Z1410 12),(R Z5258 u84 84),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u106 Z2379 106),Z6016,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3238 63),(R (R Z7123 u94 94) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4676,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1737 u42 42),Z5484,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2575 113),Z6460,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R (R Z7571 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4856,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1919,Z5659,Z1919,Z1919⟩,⟨(R u63 Z2815 63),Z6700,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3829,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1295,Z5166,Z1295,Z1295⟩,⟨Z2247,(R Z5794 u124 124),Z2247,Z2247⟩,⟨Z3092,(R Z6889 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),(R Z4231 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5276 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2398,Z6124,Z2398,Z2398⟩,⟨(R u127 Z3260 127),(R (R Z7325 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z676,Z4759,Z676,Z676⟩,⟨Z1799,(R Z5530 u124 124),Z1799,Z1799⟩,⟨(R u113 Z2633 113),(R Z6512 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,(R (R Z7614 u40 40) u104 104),Z3464,Z3464⟩⟩,⟨⟨Z917,(R Z4901 u124 124),Z917,Z917⟩,⟨Z1955,(R Z5700 u124 124),Z1955,Z1955⟩,⟨(R Z2880 u40 40),Z6740,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3647,(R (R Z7741 u40 40) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u65 Z25 65)⟩,⟨(R Z995 u24 24),(R Z5100 u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2099,Z5726,Z2099,Z2099⟩,⟨(R u113 Z2947 113),(R Z6816 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,⟨Z1343,(R Z5217 u84 84),Z1343,Z1343⟩,⟨Z2329,(R Z5860 u124 124),Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4464 u124 124),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5306 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2504 u104 104),(R Z6276 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R Z3316 u124 124),(R (R Z7382 u40 40) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z727 15),Z4804,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1843 u40 40),Z5573,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6596 u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3536,Z7649,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3747,(R (R Z7829 u40 40) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5132,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2171 106),Z5751,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2991 u42 42),(R Z6836 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),Z4012,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u12 Z1397 12),(R Z5243 u84 84),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2362,Z5982,Z2362,Z2362⟩,⟨Z3209,(R Z7031 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z579 12),Z4579,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5458,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6408 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R (R (R Z7446 u40 40) u85 85) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z752 79),Z4828,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1896,Z5607,Z1896,Z1896⟩,⟨Z2764,(R (R (R Z6647 u40 40) u104 104) u118 118),Z2764,Z2764⟩,⟨Z3577,(R Z7681 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1267,Z5152,Z1267,Z1267⟩,⟨Z2205,Z5780,Z2205,Z2205⟩,⟨(R u63 Z3037 63),(R Z6869 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4195 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u12 Z1414 12),(R Z5263 u84 84),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2383,(R Z6032 u70 70),Z2383,Z2383⟩,⟨(R u127 Z3248 127),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4696,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1756 106),Z5499,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2595 49),(R Z6474 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3433,(R (R Z7583 u94 94) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z786 79),Z4864,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨(R u127 Z2834 127),(R (R Z6716 u70 70) u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3618,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3842,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1304,Z5182,Z1304,Z1304⟩,⟨(R u12 Z2251 12),(R Z5805 u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3096,(R Z6922 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z452 65),(R Z4243 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1501,(R Z5281 u84 84),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6140,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7338 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,(R Z4769 u84 84),Z690,Z690⟩,⟨Z1812,Z5536,Z1812,Z1812⟩,⟨Z2645,Z6536,Z2645,Z2645⟩,⟨Z3500,(R (R Z7625 u108 108) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z940,(R Z5060 u84 84),Z940,Z940⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5705 u124 124),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6768 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3661,(R (R Z7751 u40 40) u104 104),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30178 ok30178)
