import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s27177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 111063023042616) (lf 57349)) (node (lf 127554691580068) (lf 131948911951888) (lf 127554691580068) (lf 127554691580068)) (node (lf 100949364644900102929465358) (lf 7896071250339426730030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302051044) (lf 846777889042399240) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 81000834017453136196747268) (lf 107213658423336) (lf 14093582418) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 783712100156801052) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 8265105217603160948794) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641238713) (lf 7748479264659274694668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12349341846) (lf 981891933365026870) (lf 12349341846) (lf 12349341846)) (node (lf 12953526441) (lf 1134999473395957800) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605853) (lf 1008919572671742028) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277077) (lf 6567788577942053109796) (lf 3277077) (lf 3277077))) (node (node (lf 6509830173) (lf 1080983770423492698) (lf 6509830173) (lf 6509830173)) (node (lf 47834058006599) (lf 1008906378532012076) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 778248) (lf 7315693605) (lf 7315693605)) (node (lf 3539279) (lf 9003001990056021557284) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 1062950674377670712) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 927851479636181008) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412361) (lf 954863182198259764) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177961) (lf 720904) (lf 16175177961) (lf 16175177961))) (node (node (lf 927837190347636870) (lf 105564055535660) (lf 7748569368537659473990) (lf 927837190347636870)) (node (lf 33538661834789) (lf 783712102170083356) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426915254343) (lf 8043708263219759530048) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549853) (lf 7748524300655548481548) (lf 16980549853) (lf 16980549853))) (node (node (lf 1286173) (lf 963877535526600768) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 7379562412976084877352) (lf 102816283967642) (lf 102816283967642)) (node (lf 139103053766869) (lf 1080983764853276748) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326245) (lf 6789203550022498926628) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 963856087935844368) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 1116998268757737516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 13556768842) (lf 15503777959) (lf 15503777959)) (node (lf 3178841) (lf 6789203553321033809962) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79187223900077411688054791) (lf 113262784528400) (lf 7748524327043827548220) (lf 79187223900077411688054791)) (node (lf 33538124849165) (lf 963883575726948368) (lf 33538124849165) (lf 33538124849165)) (node (lf 101553901350691461298487368) (lf 123151745384500) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 66528305913909) (lf 6789140486433576091660) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161240211) (lf 136352529055788) (lf 9003074085033454960744) (lf 14161240211)) (node (lf 93089501971846011145191444) (lf 927827290380402716) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287332425) (lf 927851479636213832) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093861976347205419070) (lf 738671708655091732) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 103914654638229) (lf 1117002671837872200) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311917) (lf 9298113868637915480104) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 8855419053356566134862) (lf 1843297) (lf 1843297)) (node (lf 3506487) (lf 9002839860469435924516) (lf 3506487) (lf 3506487))) (node (node (lf 96218610196615) (lf 1116985074618007568) (lf 96218610196615) (lf 96218610196615)) (node (lf 127557309112518) (lf 136347495530540) (lf 127557309112518) (lf 127557309112518)) (node (lf 132506789159081) (lf 828739301008310280) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375457) (lf 101167015591986) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9597722763) (lf 864780749122306076) (lf 114362497499206) (lf 9597722763)) (node (lf 3154452497) (lf 1135024762163740688) (lf 3154452497) (lf 3154452497)) (node (lf 102157552558725185994768402) (lf 7822320307239519846454) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 8707628891700623392780) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691175955) (lf 1135002774548742190) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 8855446047466539712540) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 8043744296414825070664) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457287) (lf 103364025614356) (lf 3457287) (lf 3457287))) (node (node (lf 270359) (lf 1117005970372755534) (lf 270359) (lf 270359)) (node (lf 516155) (lf 100059182432300) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 9298239993616737894484) (lf 1876131) (lf 1876131)) (node (lf 3227975) (lf 134151425392676) (lf 3227975) (lf 3227975))) (node (node (lf 2751782921) (lf 138546786959376) (lf 2751782921) (lf 2751782921)) (node (lf 8634058124478159274122) (lf 1080987063388209196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129758144315562) (lf 90165859352584) (lf 129758144315562) (lf 129758144315562)) (node (lf 3195245) (lf 9002947954557074407474) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 120958627840056) (lf 1106053)) (node (lf 1400875) (lf 1080963973643681808) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 9298023799943902789678) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 1044936275599491080) (lf 7584211023) (lf 7584211023))) (node (node (lf 10470137994) (lf 954870334661230632) (lf 134154512400466) (lf 10470137994)) (node (lf 92487031301390908245950482) (lf 864776894657429532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206611) (lf 8043681241621995257920) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615675) (lf 8707709956493916209164) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 864793393975787578) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120780456) (lf 819747494782468136) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057741) (lf 963886874261880908) (lf 68725987057741) (lf 68725987057741)) (node (lf 3440925) (lf 747687704002871332) (lf 3440925) (lf 3440925))) (node (node (lf 1319069) (lf 1117015865977405536) (lf 1319069) (lf 1319069)) (node (lf 98531217821732469624815622) (lf 102259682132012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 9932890132) (lf 15638241445) (lf 15638241445)) (node (lf 3260753) (lf 6936741474914936373286) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483101701) (lf 107213658325008) (lf 9003074058645175894072) (lf 2483101701)) (node (lf 33538124898341) (lf 1008916274136809488) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412305) (lf 900825483422728244) (lf 53331750412305) (lf 53331750412305)) (node (lf 132506990739664) (lf 16375513096) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5435957257) (lf 13086851116) (lf 8707854105766852788298) (lf 5435957257)) (node (lf 64324987412517) (lf 1134992876326256668) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 8265096213702441074752) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980353213) (lf 936825694213242892) (lf 16980353213) (lf 16980353213))) (node (node (lf 85837127537679366701088780) (lf 1080969471201927232) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026781) (lf 8855301938875533361192) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928797) (lf 1117015860944044108) (lf 123709890928797) (lf 123709890928797)) (node (lf 3195179) (lf 7748434241857140441124) (lf 3195179) (lf 3195179))) (node (node (lf 88255274378863047984037892) (lf 1134992876326060048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745223) (lf 954873077803057196) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500509225) (lf 720959) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293529) (lf 8707709972986590625834) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13355901063) (lf 123158389325840) (lf 8560226102284798001212) (lf 13355901063)) (node (lf 1433647) (lf 1117005965339246608) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 963886874261880884) (lf 123709085573321) (lf 123709085573321)) (node (lf 112434676543674628493180980) (lf 738667310608580620) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801187861) (lf 107214061076526) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 1008892084881031196) (lf 31339772796967) (lf 31339772796967)) (node (lf 103972048137830297584173128) (lf 1008916274136842312) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2072769) (lf 6789203541226405904404) (lf 2072769) (lf 2072769))) (node (node (lf 121508719763613) (lf 117658683621452) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810909) (lf 9150593959243499175976) (lf 68723570810909) (lf 68723570810909)) (node (lf 12986944728738332016672) (lf 9298167932724164952142) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440955) (lf 846766895805202468) (lf 3440955) (lf 3440955))) (node (node (lf 127005875364007) (lf 100059182366736) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918146) (lf 1080977167783411756) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8855486620552901755048) (lf 76971719622664) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490145) (lf 8707691962986127622194) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11476787339) (lf 927848736091652124) (lf 127556637229126) (lf 11476787339)) (node (lf 7583686673) (lf 1080987063388209168) (lf 7583686673) (lf 7583686673)) (node (lf 118211795902611) (lf 9150539923744552026166) (lf 118211795902611) (lf 118211795902611)) (node (lf 2039929) (lf 97865930522636) (lf 2039929) (lf 2039929))) (node (node (lf 1499287) (lf 13086851124) (lf 1499287) (lf 1499287)) (node (lf 35737953558569) (lf 819747494782402600) (lf 35737953558569) (lf 35737953558569)) (node (lf 120960977551514) (lf 9298122893429356281928) (lf 120960977551514) (lf 120960977551514)) (node (lf 3260681) (lf 108861583835156) (lf 3260681) (lf 3260681))) (node (node (lf 778267) (lf 1080980471888609364) (lf 778267) (lf 778267)) (node (lf 4362575929) (lf 5100699692) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 9298140915524447191126) (lf 1892515) (lf 1892515)) (node (lf 3457353) (lf 936838888352776228) (lf 3457353) (lf 3457353))) (node (node (lf 2751766537) (lf 900815587817930768) (lf 2751766537) (lf 2751766537)) (node (lf 59929625469003) (lf 1135039055815114796) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 1098968476816801800) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375473) (lf 9003001997752602951730) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 7674737348549831868472) (lf 1597573)) (node (lf 102816082649227) (lf 105558217064464) (lf 102816082649227) (lf 102816082649227)) (node (lf 114363102478478) (lf 8855392014166615818286) (lf 114363102478478) (lf 114363102478478)) (node (lf 1974385) (lf 936852081955274760) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 1116999921246863400) (lf 16375513176) (lf 3154255887)) (node (lf 837769598262853778) (lf 954848888547016732) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134155184283858) (lf 9298059838636526469184) (lf 134155184283858) (lf 134155184283858)) (node (lf 68727732084797) (lf 114358605185036) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537361555) (lf 954870335869190202) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 1080956277062271016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51132995575837) (lf 1117009263874179148) (lf 51132995575837) (lf 51132995575837)) (node (lf 3408159) (lf 6936741473815424745508) (lf 3408159) (lf 3408159))) (node (node (lf 1843361) (lf 1135043458626453624) (lf 1843361) (lf 1843361)) (node (lf 113812943986823) (lf 900825483422728236) (lf 113812943986823) (lf 113812943986823)) (node (lf 1099008067021611172) (lf 11946156082) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3195219) (lf 9002857875967457067046) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10000375941) (lf 107214061027344) (lf 115461338054716) (lf 10000375941)) (node (lf 59927477723179) (lf 113254932774928) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535388905489) (lf 1116998268757737524) (lf 44535388905489) (lf 44535388905489)) (node (lf 111830139851395719213236274) (lf 990907372917112840) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5570453523) (lf 119859854393388) (lf 9003056057440805912656) (lf 5570453523)) (node (lf 64325524332597) (lf 8265006121918684200988) (lf 64325524332597) (lf 64325524332597)) (node (lf 14430027926) (lf 8265105220901695832128) (lf 14430027926) (lf 14430027926)) (node (lf 139104127525053) (lf 1062926485121859596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736230924) (lf 1135014321366990912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860085) (lf 7896107275837910876200) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008927827197329564) (lf 8043735292514105196622) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162419) (lf 8707664933691781955620) (lf 3162419) (lf 3162419))) (node (node (lf 125355601207458) (lf 819747494782369808) (lf 125355601207458) (lf 125355601207458)) (node (lf 48933703852041) (lf 1080973869248479276) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789404873) (lf 15838576735) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490139) (lf 11409227818) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605864921497911300) (lf 138551552344080) (lf 1062952873400926268) (lf 79791760605864921497911300)) (node (lf 11745444006) (lf 1008922871206674448) (lf 11745444006) (lf 11745444006)) (node (lf 123159329751240) (lf 1008926169741606964) (lf 123159329751240) (lf 123159329751240)) (node (lf 139104933028053) (lf 6936723446222775697420) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537312403) (lf 878307492130979886) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 8265069172313467502620) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 8265069196502723313736) (lf 1794139) (lf 1794139)) (node (lf 1974497) (lf 7748434233061047418900) (lf 1974497) (lf 1974497))) (node (node (lf 121508719730829) (lf 131954482479180) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 9298275998224501112872) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 8265105231896812109908) (lf 876645) (lf 876645)) (node (lf 3375425) (lf 108862657576996) (lf 3375425) (lf 3375425))) (node (node (lf 8486322021408760414342) (lf 5100634128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 1117009263874179116) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 9932275720) (lf 1925227) (lf 1925227)) (node (lf 3195235) (lf 846774592386596914) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13624500363) (lf 1008913529384468508) (lf 115462277578826) (lf 13624500363)) (node (lf 4362444817) (lf 1135039055815114768) (lf 4362444817) (lf 4362444817)) (node (lf 8929206032956583854226) (lf 7822284280641524072506) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66527500640313) (lf 828739303156154380) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642887) (lf 119859854393396) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023605) (lf 92364077367336) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555817037) (lf 8855446071655795523656) (lf 53332555817037) (lf 53332555817037)) (node (lf 3195149) (lf 129752305074196) (lf 3195149) (lf 3195149))) (node (node (lf 1319063) (lf 1008923975214694486) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 119852807651372) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 9150666042126304673878) (lf 1990851) (lf 1990851)) (node (lf 3260747) (lf 8117513238520078680100) (lf 3260747) (lf 3260747))) (node (node (lf 3825541129) (lf 1008901980485435408) (lf 3825541129) (lf 3825541129)) (node (lf 51132727140365) (lf 1080959575597154350) (lf 51132727140365) (lf 51132727140365)) (node (lf 110016382146554406048989228) (lf 936839987327189000) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424627) (lf 7453331383668640809016) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 936849883469054008) (lf 1204363)) (node (lf 837765199679471754) (lf 1080969471201902608) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523156041) (lf 9298167915131978907694) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194665) (lf 1098981670956531720) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892706443) (lf 13086654508) (lf 134155988795496) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 1080949679992438812) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 1008911876090331200) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675216444) (lf 127552744914956) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12550627475) (lf 1116999922454822970) (lf 12550627475) (lf 12550627475)) (node (lf 846779546229620890) (lf 8264961092519480180776) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 105181121531399715726983196) (lf 1080981565829988428) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3195173) (lf 765702102512386084) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 864776894657298448) (lf 417827) (lf 417827)) (node (lf 8486466157489772093634) (lf 963875879145439276) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 1044936275599810616) (lf 7047274535) (lf 7047274535)) (node (lf 3359063) (lf 936839987864404006) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 105564055535632) (lf 129754989428796) (lf 1105927)) (node (lf 7315234853) (lf 123151745384464) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192777) (lf 1135017065582231604) (lf 62128917192777) (lf 62128917192777)) (node (lf 134156727763122) (lf 1062977062656868360) (lf 134156727763122) (lf 134156727763122))) (node (node (lf 14161191059) (lf 131948911886371) (lf 1098999263142838360) (lf 14161191059)) (node (lf 33538661720085) (lf 900805692481929244) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882133) (lf 8855446067257749012544) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007711) (lf 6567779561946705330196) (lf 1007711) (lf 1007711))) (node (node (lf 103914386186381) (lf 963880284506996808) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977645) (lf 7896161319033439420456) (lf 35738221977645) (lf 35738221977645)) (node (lf 794719) (lf 8043744299713359953998) (lf 794719) (lf 794719)) (node (lf 3359031) (lf 7674674287159932289060) (lf 3359031) (lf 3359031))) (node (node (lf 30239724216359) (lf 92364077334544) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 116553870311468) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388457) (lf 1062970465587028060) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277149) (lf 8707800044979138199594) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1138699) (lf 878297595318222876) (lf 8707908141265799938108) (lf 1138699)) (node (lf 4362461229) (lf 981902372551442448) (lf 4362461229) (lf 4362461229)) (node (lf 131956429430984) (lf 7379562420672666271798) (lf 131956429430984) (lf 131956429430984)) (node (lf 1135043461982863572) (lf 93467883945996) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14295408773) (lf 1008913530592428078) (lf 14295408773) (lf 14295408773)) (node (lf 828762948696850582) (lf 8043744272225569259548) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357961242) (lf 8265096218100487585864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 9002812830075578630164) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939724) (lf 963883583041880142) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1135012671898730652) (lf 95662612267052) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892581) (lf 8855446078252865290324) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 11006574628) (lf 3522881) (lf 3522881))) (node (node (lf 31338833174565) (lf 119852807585808) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398212802) (lf 1117010363385823276) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 801730896981164040) (lf 7181262891) (lf 7181262891)) (node (lf 3260777) (lf 115460666966066) (lf 3260777) (lf 3260777)))) (node (node (node (lf 42333143965709) (lf 92369915838504) (lf 13959364688) (lf 42333143965709)) (node (lf 7583834153) (lf 756690504405811228) (lf 7583834153) (lf 7583834153)) (node (lf 64327403610195) (lf 963872580610654266) (lf 64327403610195) (lf 64327403610195)) (node (lf 13872496543862660726840) (lf 103363488743436) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 101165808402580) (lf 900827140072210486) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953526455) (lf 981877083783659560) (lf 12953526455) (lf 12953526455)) (node (lf 68725718605909) (lf 9298276015816687157320) (lf 68725718605909) (lf 68725718605909)) (node (lf 3457297) (lf 1062930883168370708) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 1117010368419266646) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 138546787024940) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 9298167939321234718810) (lf 7315726437) (lf 7315726437)) (node (lf 3359055) (lf 1062939679261392932) (lf 3359055) (lf 3359055))) (node (node (lf 128104447402149) (lf 105557411659792) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 8264979110216524578862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 846770192460890120) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277173) (lf 8560136028093227171896) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 114361557975096) (lf 90119)) (node (lf 1044936279962468516) (lf 136347495333904) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929432590) (lf 8265006131814288850990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554573168874) (lf 12348489736) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 85771370446980) (lf 878301994170105896) (lf 120960372670546) (lf 85771370446980)) (node (lf 32439284441139) (lf 85765396987932) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 900825483691229248) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712016057) (lf 846753701665669132) (lf 16712016057) (lf 16712016057))) (node (node (lf 12349341844) (lf 1008913531129298998) (lf 12349341844) (lf 12349341844)) (node (lf 136902151184553) (lf 7084333443002902364200) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555767885) (lf 1080977167783411788) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293461) (lf 6789149506826970382372) (lf 3293461) (lf 3293461))) (node (node (lf 4362346513) (lf 1117012567442522202) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768226848834) (lf 1080963973643681836) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564517) (lf 127550328922120) (lf 7852564517) (lf 7852564517)) (node (lf 3178833) (lf 8707908128071660404772) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1098979471933505592) (lf 1089541)) (node (lf 4094009387) (lf 954873077803057168) (lf 4094009387) (lf 4094009387)) (node (lf 62127843434569) (lf 864793387331960884) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856721) (lf 14764703752) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1140957193) (lf 107215269134380) (lf 8117504250012521594950) (lf 1140957193)) (node (lf 33538661834773) (lf 837755296490618908) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106488855) (lf 8265069192104676802624) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549821) (lf 7748542315054057996300) (lf 16980549821) (lf 16980549821))) (node (node (lf 33537051025421) (lf 981891934036115520) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 7822284270745919422504) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 1117012562409111628) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162407) (lf 6936777502612443775012) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 1008892084880637968) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1135012667535654956) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 13959422032) (lf 1908841) (lf 1908841)) (node (lf 3211609) (lf 6936777505910978658346) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208351879) (lf 116561319460880) (lf 891816086218522684) (lf 11208351879)) (node (lf 59927477723173) (lf 981897974504865808) (lf 59927477723173) (lf 59927477723173)) (node (lf 101553310987325458780586000) (lf 138546787221556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 68727329169461) (lf 6936714439023520940044) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161436819) (lf 138549404860460) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337380) (lf 954848888547278876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769429) (lf 954873077803089992) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072825) (lf 8560027921910960783380) (lf 2072825) (lf 2072825))) (node (node (lf 121506840682645) (lf 1135017070347386952) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311901) (lf 8265105207707556298792) (lf 68723839311901) (lf 68723839311901)) (node (lf 12986944728738600517712) (lf 9298140911126400680014) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522871) (lf 103365099356196) (lf 3522871) (lf 3522871))) (node (node (lf 127005338443943) (lf 1134999473395925008) (lf 127005338443943) (lf 127005338443943)) (node (lf 15570903238) (lf 138546787221548) (lf 15570903238) (lf 15570903238)) (node (lf 136904835670185) (lf 846753699786227720) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408225) (lf 7305739413381651562546) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10403029131) (lf 878307490923020316) (lf 115462009143366) (lf 10403029131)) (node (lf 7583686697) (lf 1008926169741606928) (lf 7583686697) (lf 7583686697)) (node (lf 102158438020456222074355730) (lf 9150485880549023481910) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 9002776796880513089548) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 107214597963828) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 9298167905236374257692) (lf 35737953558581) (lf 35737953558581)) (node (lf 120960977617098) (lf 8265105225299742343240) (lf 120960977617098) (lf 120960977617098)) (node (lf 3178761) (lf 7674692292762348781588) (lf 3178761) (lf 3178761))) (node (node (lf 778273) (lf 963886881576763476) (lf 778273) (lf 778273)) (node (lf 516151) (lf 102258474123308) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 8265123247394833252438) (lf 1925351) (lf 1925351)) (node (lf 3260743) (lf 7453376408669798318116) (lf 3260743) (lf 3260743))) (node (node (lf 7046766631) (lf 95661001654288) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140427) (lf 1117015860944044076) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941613) (lf 990882084149297160) (lf 1941613) (lf 1941613)) (node (lf 3244397) (lf 9002956961756329164850) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 127555697705016) (lf 1138821)) (node (lf 32438747504683) (lf 1116992771199516688) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 7896107279136445759534) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 1098979471933243400) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771370446980) (lf 963877533915988008) (lf 14764703832) (lf 85771370446980)) (node (lf 92487031319405306755432466) (lf 900805692213264412) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330785941) (lf 8265042170506912530496) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255135803) (lf 9002857861673805905932) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644179) (lf 878307492936286266) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 864783491727261736) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 981901273039798348) (lf 53332555702301) (lf 53332555702301)) (node (lf 3490077) (lf 8117315080136474017828) (lf 3490077) (lf 3490077))) (node (node (lf 12953329821) (lf 1135030264486920288) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 954865381221548076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443613413) (lf 11006631972) (lf 16443613413) (lf 16443613413)) (node (lf 3293521) (lf 6936777503711955402790) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409392645) (lf 10939105296) (lf 108864268189756) (lf 1409392645)) (node (lf 24741897609229) (lf 1080973869248479248) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434513) (lf 105558217064500) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 1062958370958917640) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907356971112272592904) (lf 113262784528428) (lf 1044949469739286608) (lf 82209907356971112272592904)) (node (lf 64324987412501) (lf 7084387479601361141788) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430126278) (lf 8855392024062220468288) (lf 14430126278) (lf 14430126278)) (node (lf 139104664527069) (lf 8707800028486463782924) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280084) (lf 1080971125838446656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 9150449844055423057960) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 1135030259721961548) (lf 139103322218653) (lf 139103322218653)) (node (lf 3244331) (lf 801730899531415588) (lf 3244331) (lf 3244331))) (node (node (lf 88255274414891845003001860) (lf 92361929850896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964745) (lf 963880277192015916) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807456308923179341512744) (lf 778328) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342681) (lf 9002857878166480322602) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13356032135) (lf 131952334995472) (lf 8707800054874742849596) (lf 13356032135)) (node (lf 3154468903) (lf 1135020364117164048) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595529) (lf 1008922871206674484) (lf 132505178595529) (lf 132505178595529)) (node (lf 112434676557187076642734132) (lf 8560027917512914272268) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10182836931262867980292) (lf 819750800632234030) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407855654) (lf 1116978477548535836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438565960) (lf 1080973869248512072) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2040049) (lf 6936777493816350752788) (lf 2040049) (lf 2040049))) (node (node (lf 103914386137229) (lf 117660831105100) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570745373) (lf 9298167911833444024360) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101305041) (lf 9150666037728258162766) (lf 15101305041) (lf 15101305041)) (node (lf 3506491) (lf 8117414159328276348964) (lf 3506491) (lf 3506491))) (node (node (lf 6715398561535624495238) (lf 102258474057744) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99739700883462732043010058) (lf 963886874261880876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9150634525732254580904) (lf 1062926485121237000) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3514795) (lf 9002839868166017318962) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624270987) (lf 954870333855924252) (lf 129755660517446) (lf 13624270987)) (node (lf 4362444841) (lf 1117015860944044048) (lf 4362444841) (lf 4362444841)) (node (lf 133605361361107) (lf 8043744286519220420662) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306077785) (lf 6936804511016068513804) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1761431) (lf 113262784528436) (lf 1761431) (lf 1761431)) (node (lf 66524816023607) (lf 837761893560320040) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410617757850) (lf 8265123239698251857992) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293449) (lf 115458653700116) (lf 3293449) (lf 3293449))) (node (node (lf 778263) (lf 1117009268907638868) (lf 778263) (lf 778263)) (node (lf 11806208975238779568160) (lf 113254932578348) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 8855446079352376918102) (lf 1990891) (lf 1990891)) (node (lf 3162443) (lf 8560226089090658467876) (lf 3162443) (lf 3162443))) (node (node (lf 7046766629) (lf 95662612267024) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688525) (lf 1135043453861691436) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930605) (lf 801731996492808200) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457393) (lf 9003056040948131495986) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 891813887195267128) (lf 1138823)) (node (lf 129205167055019) (lf 954868679756480528) (lf 129205167055019) (lf 129205167055019)) (node (lf 114363102445710) (lf 8855401021365870575662) (lf 114363102445710) (lf 114363102445710)) (node (lf 62129856946281) (lf 103359999082504) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 95668450738220) (lf 127558113624156) (lf 5301739535)) (node (lf 1089973376620322978) (lf 963856087935975452) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120960574963860) (lf 927847081589702720) (lf 120960574963860) (lf 120960574963860)) (node (lf 68727329366109) (lf 115458116829196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 963877535123947578) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648939) (lf 1134999473396023336) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556701) (lf 1135023662652096588) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490079) (lf 93469494558756) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 756690501989793808) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 105558217064492) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 990889780932476978) (lf 1892455) (lf 1892455)) (node (lf 3227987) (lf 115459861659686) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11074117765) (lf 13086654480) (lf 12617187388) (lf 11074117765)) (node (lf 59926403964941) (lf 116553870311440) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192781) (lf 1135012667535654964) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662547) (lf 129749620555784) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 123156241842220) (lf 9003002015344788996178) (lf 10134659219)) (node (lf 31339638464533) (lf 8855301932278463594524) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211594469526) (lf 8855401031261475225664) (lf 118211594469526) (lf 118211594469526)) (node (lf 1139544861982818492) (lf 1098955282677694476) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 86322065875085) (lf 109964249628744) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064438813) (lf 8043681228427855724584) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976811344028) (lf 8265096221399022469198) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3375413) (lf 9002812838871671652388) (lf 3375413) (lf 3375413))) (node (node (lf 1026913085091496068) (lf 837761893560287248) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874249) (lf 1117002666804314156) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 16375513183) (lf 132506789404841) (lf 132506789404841)) (node (lf 3539291) (lf 127554758180906) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740205152082650513412) (lf 878294296783290396) (lf 1098981670956761148) (lf 9740205152082650513412)) (node (lf 11745443982) (lf 1080980466318344208) (lf 11745443982) (lf 11745443982)) (node (lf 131955422773448) (lf 1080987063388209204) (lf 131955422773448) (lf 131955422773448)) (node (lf 139104664461525) (lf 91268860657676) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295408787) (lf 107214061273134) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957911) (lf 8855364982673246896156) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 8855365006862502707272) (lf 51133398278219) (lf 51133398278219)) (node (lf 1974465) (lf 801722103438393364) (lf 1974465) (lf 1974465))) (node (node (lf 6936696433977169445004) (lf 136352529055820) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105565801365660) (lf 95661001654316) (lf 105565801365660) (lf 105565801365660)) (node (lf 942183) (lf 8855401042256591503444) (lf 942183) (lf 942183)) (node (lf 3408193) (lf 111061680865316) (lf 3408193) (lf 3408193))) (node (node (lf 8486322024707295297670) (lf 113254932512784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 1135023662652096556) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449976939) (lf 1098959680723648520) (lf 7449976939) (lf 7449976939)) (node (lf 3260771) (lf 8117414167024857743410) (lf 3260771) (lf 3260771)))) (node (node (node (lf 7453250302387237781643) (lf 1080971123422527516) (lf 13556711498) (lf 7453250302387237781643)) (node (lf 7583834157) (lf 1135043453861691408) (lf 7583834157) (lf 7583834157)) (node (lf 8929206034056095482002) (lf 9298023806540972556346) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872496543863466164312) (lf 8560117989505461846028) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14429905047) (lf 123158389325876) (lf 14429905047) (lf 14429905047)) (node (lf 66524279119913) (lf 927833887449907240) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057755) (lf 9150593976835685220424) (lf 68725987057755) (lf 68725987057755)) (node (lf 3244301) (lf 134150351650836) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 1008923977362178134) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 123151745187884) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 9298239994716249522262) (lf 1990819) (lf 1990819)) (node (lf 3342667) (lf 8707809048879858073636) (lf 3342667) (lf 3342667))) (node (node (lf 7046897705) (lf 1080959575597105168) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162573) (lf 7084369475098456277038) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630434348) (lf 91265370996744) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3539315) (lf 7674692312553558081592) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 9002947957855609290808) (lf 1335435)) (node (lf 1053944579064422562) (lf 1116998268757737488) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750412365) (lf 9150666020136072118318) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194641) (lf 13288128520) (lf 7584194641) (lf 7584194641))) (node (node (lf 11745222791) (lf 107214597963820) (lf 134156257230956) (lf 11745222791)) (node (lf 33538930286643) (lf 1116978477548273692) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 1080969471202000960) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050138345532) (lf 129751768203276) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12550627467) (lf 107215269232704) (lf 12550627467) (lf 12550627467)) (node (lf 103366643826858) (lf 9150404808059149271080) (lf 103366643826858) (lf 103366643826858)) (node (lf 123709890978005) (lf 1117010363385823308) (lf 123709890978005) (lf 123709890978005)) (node (lf 3227941) (lf 8560054952304818077732) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 85767007469584) (lf 1351843) (lf 1351843)) (node (lf 7896134315035445444742) (lf 981890277923356716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 12617244732) (lf 6912794663) (lf 6912794663)) (node (lf 3408215) (lf 8117513239619590307878) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617319431) (lf 107215269134352) (lf 134153036005436) (lf 2617319431)) (node (lf 4094009357) (lf 131948912148496) (lf 4094009357) (lf 4094009357)) (node (lf 53331750363153) (lf 113254932774964) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 6789068428839538032652) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 131952334995500) (lf 1062977062656868440) (lf 12013723795)) (node (lf 64325524299813) (lf 7600959364060951412764) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332287348809) (lf 9150593972437638709312) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007679) (lf 6789140490831622602772) (lf 1007679) (lf 1007679))) (node (node (lf 121506572230797) (lf 981894683016511560) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977629) (lf 8265096200508301541416) (lf 35738221977629) (lf 35738221977629)) (node (lf 778331) (lf 8265105228598277226574) (lf 778331) (lf 778331)) (node (lf 3408183) (lf 828752497295687716) (lf 3408183) (lf 3408183))) (node (node (lf 88859811084653856798556166) (lf 963862685005709328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035271) (lf 117653516156972) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 1062977062656868447) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293533) (lf 1062942977796276266) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2885787659) (lf 107212853116956) (lf 9003056046445689634876) (lf 2885787659)) (node (lf 3154485265) (lf 1008923970718318608) (lf 3154485265) (lf 3154485265)) (node (lf 1728595) (lf 7822284278442500816950) (lf 1728595) (lf 1728595)) (node (lf 1117027414004498644) (lf 7305676342096147333132) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 117108525670533) (lf 1080971124630487086) (lf 117108525670533) (lf 117108525670533)) (node (lf 101167352135830) (lf 8265105201110486532124) (lf 101167352135830) (lf 101167352135830)) (node (lf 104576584825608357357895706) (lf 8855392028460266979400) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 6936804515414115024916) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 1008919577168183374) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138551150198940) (lf 1008901980485435436) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925349) (lf 9150593983432754987092) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 120957285662756) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 123151745122320) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 1008926169741606956) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726091) (lf 828752495148040200) (lf 15906726091) (lf 15906726091)) (node (lf 3309929) (lf 11946098738) (lf 3309929) (lf 3309929)))) (node (node (node (lf 42334217707533) (lf 107213658357800) (lf 120960238452816) (lf 42334217707533)) (node (lf 7583637521) (lf 7822176177757792567324) (lf 7583637521) (lf 7583637521)) (node (lf 48933972369429) (lf 1116994970222952506) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872496542763149099064) (lf 7305757406889440149516) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10738647188) (lf 107214598144054) (lf 10738647188) (lf 10738647188)) (node (lf 12416639145) (lf 1008898681950535720) (lf 12416639145) (lf 12416639145)) (node (lf 51133398294557) (lf 954876376337989708) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178773) (lf 1098959680724205588) (lf 3178773) (lf 3178773))) (node (node (lf 87971266216078) (lf 1135024766928781398) (lf 87971266216078) (lf 87971266216078)) (node (lf 1663171) (lf 864791188308672556) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 9150666044325327929434) (lf 7852597349) (lf 7852597349)) (node (lf 3408207) (lf 1098968476817227812) (lf 3408207) (lf 3408207))) (node (node (lf 128105521160359) (lf 113254932578320) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197556295) (lf 7379562416274619760686) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091621) (lf 11408850952) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309941) (lf 8707709980683172020280) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 115461069619256) (lf 155655)) (node (lf 127555698237606) (lf 138546787024912) (lf 127555698237606) (lf 127555698237606)) (node (lf 114912858300615) (lf 8855301942174068244526) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554371817700) (lf 936849882931986440) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 85771370446980) (lf 864783498371137576) (lf 127557442535506) (lf 85771370446980)) (node (lf 32439150206995) (lf 819740897712635932) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327403610133) (lf 7822320312737077985344) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905574121656) (lf 8117414146134136815628) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1269787) (lf 1116999922186387510) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 7822203205952626606120) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 1117005965339246668) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326229) (lf 6936723459416915230756) (lf 3326229) (lf 3326229))) (node (node (lf 6509830161) (lf 1135026965952036954) (lf 6509830161) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 1116992771199516716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709733) (lf 9396019212) (lf 15906709733) (lf 15906709733)) (node (lf 3211601) (lf 9003056033251550101540) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 107212852920336) (lf 8707854095871248138296) (lf 872488965)) (node (lf 3020251149) (lf 963880277192015888) (lf 3020251149) (lf 3020251149)) (node (lf 44535523123217) (lf 954865381221548084) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175177937) (lf 15570108424) (lf 16175177937) (lf 16175177937))) (node (node (lf 44531361882121) (lf 109962102112300) (lf 8117504252211544850506) (lf 44531361882121)) (node (lf 64325524299827) (lf 864776894657495068) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426915254295) (lf 8855365002464456196160) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980484317) (lf 8117477196528920117260) (lf 16980484317) (lf 16980484317))) (node (node (lf 33537050976269) (lf 1008911876090257472) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026805) (lf 7896071247040891846696) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766813) (lf 1135026961187029068) (lf 139103053766813) (lf 139103053766813)) (node (lf 3211559) (lf 7305712384087305895972) (lf 3211559) (lf 3211559))) (node (node (lf 29140078370853) (lf 1080949679992307728) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852103) (lf 109956263641132) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642313) (lf 14093533247) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227993) (lf 103365502009386) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13355835527) (lf 117660831105040) (lf 7748542341442337062972) (lf 13355835527)) (node (lf 59926403915789) (lf 1008919572671741968) (lf 59926403915789) (lf 59926403915789)) (node (lf 101553901283135817486237712) (lf 1008919572671742004) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 112434676557187077582389332) (lf 90169349013516) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7748434236364146507923) (lf 138551552344108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 963856087936237596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426865737) (lf 963880277192048712) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072817) (lf 8707601874500905631764) (lf 2072817) (lf 2072817))) (node (node (lf 103914654638221) (lf 113262784528460) (lf 103914654638221) (lf 103914654638221)) (node (lf 33538661785629) (lf 9150548923247225389096) (lf 33538661785629) (lf 33538661785629)) (node (lf 12986944728738600517664) (lf 8855446074954330406990) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3359035) (lf 7453331372673524531236) (lf 3359035) (lf 3359035))) (node (node (lf 100616656707719) (lf 95660598984720) (lf 100616656707719) (lf 100616656707719)) (node (lf 15570960585) (lf 981897974504865836) (lf 15570960585) (lf 15570960585)) (node (lf 9150666052579048063176) (lf 9395339272) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440993) (lf 7748461271151486107698) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11476770955) (lf 900827138327379996) (lf 13288276038) (lf 11476770955)) (node (lf 4362461201) (lf 1080983764853276688) (lf 4362461201) (lf 4362461201)) (node (lf 120410953392339) (lf 954863182198439990) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986798647) (lf 6789203536828359393292) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237139) (lf 107214866432052) (lf 1237139) (lf 1237139)) (node (lf 31339772813353) (lf 783718697226567720) (lf 31339772813353) (lf 31339772813353)) (node (lf 990912328639266970) (lf 8855401035659521736776) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211529) (lf 846758099712180244) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 981901280086278228) (lf 221207) (lf 221207)) (node (lf 516143) (lf 105557411659820) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 8855419057754612645974) (lf 1990887) (lf 1990887)) (node (lf 3342663) (lf 8707755005684329529380) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241161) (lf 819750793317302288) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162635) (lf 1135030259721961516) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722712141) (lf 1044925280483049480) (lf 62129722712141) (lf 62129722712141)) (node (lf 3260781) (lf 1062947375842787378) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 129754720993336) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1116994970222805008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114363102478534) (lf 8855337970971087274030) (lf 114363102478534) (lf 114363102478534)) (node (lf 7449927727) (lf 12616957960) (lf 7449927727) (lf 7449927727))) (node (node (lf 10470137988) (lf 1008913530189774888) (lf 15570108504) (lf 10470137988)) (node (lf 102816619585683) (lf 85767007600668) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319253) (lf 8855337980866691924032) (lf 134704470319253) (lf 134704470319253)) (node (lf 2072701) (lf 108861046964236) (lf 2072701) (lf 2072701))) (node (node (lf 3959644171) (lf 900827140340645946) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124558541550665770) (lf 900812289283096616) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 1008922871206674508) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522845) (lf 8560036937906308562980) (lf 3522845) (lf 3522845))) (node (node (lf 15100813469) (lf 1117024662070427760) (lf 15100813469) (lf 15100813469)) (node (lf 118211393167559) (lf 1080966172666970156) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676901) (lf 11140849702) (lf 15906676901) (lf 15906676901)) (node (lf 3342673) (lf 101166210285606) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483134469) (lf 13086588944) (lf 111063291478076) (lf 2483134469)) (node (lf 59926403964965) (lf 1117002666804314128) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 954868679756480564) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 114355115524104) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 116561319460908) (lf 1062963868517204048) (lf 3422724115)) (node (lf 33538930286629) (lf 9297996768450533867548) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211594469526) (lf 9150539929242110165056) (lf 118211594469526) (lf 118211594469526)) (node (lf 139104664527037) (lf 990868890010189836) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280076) (lf 1116999922857476160) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504365) (lf 9298023796645367906344) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053717661) (lf 1117024657037197388) (lf 139103053717661) (lf 139103053717661)) (node (lf 3326251) (lf 8117369123332002562084) (lf 3326251) (lf 3326251))) (node (node (lf 88255274414894044026257412) (lf 783718697226534928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 981894675969933356) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 14764728412) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359067) (lf 108863060230186) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926016521) (lf 131954482479120) (lf 9002947960054632546364) (lf 40134926016521)) (node (lf 96218744414351) (lf 963886874261880848) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353743) (lf 1080980466318344244) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905641320661) (lf 8707601870102859120652) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981046450943836164) (lf 837765199141748782) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 1134992876326453276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449987498068) (lf 1135017065582264392) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2040033) (lf 7305712375291212873748) (lf 2040033) (lf 2040033))) (node (node (lf 121506572181645) (lf 119859854393420) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187741) (lf 9150666016837537234984) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890896033) (lf 9298239990318203011150) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522875) (lf 8707709969688055742500) (lf 3522875) (lf 3522875))) (node (node (lf 8486322024707362447522) (lf 105557411594256) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291179273090748661770) (lf 1008922871206674476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579047833768) (lf 738671705165299720) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3539297) (lf 103366038880306) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11476885643) (lf 963877533110681628) (lf 134153707094086) (lf 11476885643)) (node (lf 3020234769) (lf 1135030259721961488) (lf 3020234769) (lf 3020234769)) (node (lf 8043744303020015894674) (lf 8265105215404137693238) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306077753) (lf 101164465455116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 116561319460916) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 864783491727196200) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 8855419050058031251528) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 9932832788) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 1135023667417153620) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953559225) (lf 116553870114860) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 9150593984532266614870) (lf 1925315) (lf 1925315)) (node (lf 3195211) (lf 8707800041680603316260) (lf 3195211) (lf 3195211))) (node (node (lf 57728185999397) (lf 954858784151683088) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710733) (lf 864786790262145070) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 828753594659684360) (lf 62129722466349) (lf 62129722466349)) (node (lf 3482023) (lf 9003074055346641010738) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 909828285704781880) (lf 1204359)) (node (lf 129204361715851) (lf 963875879145439248) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813011087502) (lf 8855446057362144362542) (lf 113813011087502) (lf 113813011087502)) (node (lf 7584211053) (lf 990895278289027080) (lf 7584211053) (lf 7584211053))) (node (node (lf 5301985295) (lf 107214061027372) (lf 129757136912476) (lf 5301985295)) (node (lf 1089971177395601554) (lf 981870486713892892) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134154714497172) (lf 954868679756578880) (lf 134154714497172) (lf 134154714497172)) (node (lf 68727329366077) (lf 9395961868) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 1008913531397734458) (lf 12550643867) (lf 12550643867)) (node (lf 103916399583387) (lf 7084369471799921393704) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718491165) (lf 981902372551442508) (lf 68725718491165) (lf 68725718491165)) (node (lf 3522847) (lf 7305676355290286866468) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 85764859985936) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 927847081589604396) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 12348809272) (lf 7449944167) (lf 7449944167)) (node (lf 3277139) (lf 11140792358) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074183301) (lf 107214597963792) (lf 120958896275516) (lf 11074183301)) (node (lf 4094009381) (lf 117653516156944) (lf 4094009381) (lf 4094009381)) (node (lf 53331750395921) (lf 954873077803057204) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 134148203937800) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 123151745310764) (lf 9003056058540317540434) (lf 10403094675)) (node (lf 64325255864357) (lf 9150449837458353291292) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348821) (lf 9150548936441364922432) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007735) (lf 8707908114877520871436) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186389) (lf 927851487487967304) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860077) (lf 8265042157312772997160) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520860) (lf 8855392031758801862734) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3391797) (lf 6936804524210208047140) (lf 3391797) (lf 3391797))) (node (node (lf 125355399856260) (lf 864783491727163408) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745161) (lf 1135017065582231596) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608430249) (lf 1062960569982206015) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178845) (lf 129753781469226) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9740205152083120300038) (lf 89620667007004) (lf 8707854098070271393852) (lf 9740205152083120300038)) (node (lf 11745411214) (lf 1117009263874179088) (lf 11745411214) (lf 11745411214)) (node (lf 131956429430990) (lf 1117024657037197364) (lf 131956429430990) (lf 131956429430990)) (node (lf 9298276040563618513108) (lf 6789167508031340363788) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537312389) (lf 954870335063883822) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 8043735265026314502172) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694859) (lf 7896161336625625464904) (lf 67626072694859) (lf 67626072694859)) (node (lf 1843393) (lf 8560090972305744085012) (lf 1843393) (lf 1843393))) (node (node (lf 8117288054694580748428) (lf 138551552344140) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138551351550138) (lf 864786790262095916) (lf 138551351550138) (lf 138551351550138)) (node (lf 942187) (lf 9150548947436481200212) (lf 942187) (lf 942187)) (node (lf 3440961) (lf 114360215797796) (lf 3440961) (lf 3440961))) (node (node (lf 1384489) (lf 116553870049296) (lf 1384489) (lf 1384489)) (node (lf 129206509461643) (lf 1008923970718318636) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 747687700647411720) (lf 7315742795) (lf 7315742795)) (node (lf 3178857) (lf 9002857882564526833714) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1155085) (lf 1116999920441557020) (lf 120959835799626) (lf 1155085)) (node (lf 7583670289) (lf 756690502258327580) (lf 7583670289) (lf 7583670289)) (node (lf 1744981) (lf 7822320309438543102010) (lf 1744981) (lf 1744981)) (node (lf 13872496543863466164280) (lf 8707691942095406694412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416376981) (lf 131954482479156) (lf 12416376981) (lf 12416376981)) (node (lf 66524816023593) (lf 954855485616783400) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555816989) (lf 9298167929425630068808) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293453) (lf 7453376399873705295892) (lf 3293453) (lf 3293453))) (node (node (lf 1269911) (lf 1080981569252753494) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 131948911951916) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 8855446081551400173658) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391821) (lf 990882084149723172) (lf 3391821) (lf 3391821))) (node (node (lf 7046766601) (lf 1116988373152940048) (lf 7046766601) (lf 7046766601)) (node (lf 59929625468941) (lf 8264961095818015064110) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824868412175078228012) (lf 990883183660941320) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3178869) (lf 846777890921480248) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 8117513249515194957880) (lf 1597579)) (node (lf 1053937981793255562) (lf 1135012667535654928) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434573) (lf 864791188308672564) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161873) (lf 13959299080) (lf 7584161873) (lf 7584161873))) (node (node (lf 13892706439) (lf 102265520603180) (lf 7674755370644922777670) (lf 13892706439)) (node (lf 31339638579237) (lf 1134992876326191132) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254355) (lf 1116998268757835840) (lf 65426915254355) (lf 65426915254355)) (node (lf 14020088509751603462204) (lf 134149814779916) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 14698373275) (lf 927848738507571264) (lf 14698373275) (lf 14698373275)) (node (lf 103366643826842) (lf 7379535391378320605224) (lf 103366643826842) (lf 103366643826842)) (node (lf 139103322218715) (lf 1135024762163740748) (lf 139103322218715) (lf 139103322218715)) (node (lf 3260709) (lf 8707628904894762926116) (lf 3260709) (lf 3260709))) (node (node (lf 1368227) (lf 927827290380009488) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 1008911876090232876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 990895278490615868) (lf 15638257863) (lf 15638257863)) (node (lf 3424599) (lf 8560280133385698639910) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764803079) (lf 109964249595920) (lf 7453376421863937851452) (lf 4764803079)) (node (lf 7315365933) (lf 138546787221520) (lf 7315365933) (lf 7315365933)) (node (lf 62127843385361) (lf 116553870311476) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727597867093) (lf 81373255860236) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161207443) (lf 131948912074796) (lf 1099008059235991640) (lf 14161207443)) (node (lf 64325524299797) (lf 7896107269240841109532) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526963769431) (lf 9150666030031676768320) (lf 66526963769431) (lf 66526963769431)) (node (lf 974959) (lf 6936714443421567451156) (lf 974959) (lf 974959))) (node (node (lf 121508719730843) (lf 1008916280780783688) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311925) (lf 8855392010868080934952) (lf 68723839311925) (lf 68723839311925)) (node (lf 778327) (lf 8855401038958056620110) (lf 778327) (lf 778327)) (node (lf 3424567) (lf 8560118002699601379364) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120682653817520134) (lf 1008898681950502928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127557309112518) (lf 123151745384492) (lf 127557309112518) (lf 127557309112518)) (node (lf 136905372803273) (lf 738667307118723080) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342685) (lf 8707908131370195288106) (lf 3342685) (lf 3342685)))) (node (node (node (lf 5033271307) (lf 878301993364799516) (lf 9003074060844199149628) (lf 5033271307)) (node (lf 7583686701) (lf 1080981565829988368) (lf 7583686701) (lf 7583686701)) (node (lf 50033618231379) (lf 8855301946572114755638) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513980628) (lf 7674611223571009454092) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954848892909928580) (lf 1116988376039227438) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101167352037526) (lf 8265123215508996046876) (lf 101167352037526) (lf 101167352037526)) (node (lf 121510733439179) (lf 9150539933640156676168) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 8707691946493453205524) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 1008919579315667022) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138551351550108) (lf 1080959575597105196) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990885) (lf 9298167936022699835476) (lf 1990885) (lf 1990885)) (node (lf 3162439) (lf 127554355527716) (lf 3162439) (lf 3162439))) (node (node (lf 57727112241189) (lf 131948911886352) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576127045770) (lf 1080983764853276716) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726059) (lf 11006148616) (lf 15906726059) (lf 15906726059)) (node (lf 3342697) (lf 134152364916786) (lf 3342697) (lf 3342697)))) (node (node (node (lf 42334217805837) (lf 783718705078321192) (lf 127557308317776) (lf 42334217805837)) (node (lf 7583834129) (lf 8855193845887406506012) (lf 7583834129) (lf 7583834129)) (node (lf 64327672045651) (lf 8265069188806141919290) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114409) (lf 7453331359479384997900) (lf 16712114409) (lf 16712114409))) (node (node (lf 101165808402580) (lf 954870335600754742) (lf 101165808402580) (lf 101165808402580)) (node (lf 136901614297257) (lf 1080956277062205480) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605901) (lf 963883575726948428) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195157) (lf 9003056024455457079316) (lf 3195157) (lf 3195157))) (node (node (lf 2214830097) (lf 1008926169741606947) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 900819985864507436) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 9150666047623862812768) (lf 7047258149) (lf 7047258149)) (node (lf 3457359) (lf 8560280132286187012132) (lf 3457359) (lf 3457359))) (node (node (lf 128105521160357) (lf 116553870114832) (lf 128105521160357) (lf 128105521160357)) (node (lf 43435743043599) (lf 864786791067549742) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399416036) (lf 828760191729549320) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3252619) (lf 9002857885863061717048) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 12348751928) (lf 77978150488493595035746308)) (node (lf 127555698237604) (lf 864791188308672528) (lf 127555698237604) (lf 127555698237604)) (node (lf 114912858300559) (lf 9150449847353957941294) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554573168868) (lf 101160975794184) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9463480452) (lf 107213658619944) (lf 129756465823826) (lf 9463480452)) (node (lf 63225878454323) (lf 837755296490553372) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672045589) (lf 7896107289032050409536) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 8560136003903971360780) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 1135014320695902262) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 8855220874082240544808) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767837) (lf 1135020364117164108) (lf 53332555767837) (lf 53332555767837)) (node (lf 3391773) (lf 7674593222366639472676) (lf 3391773) (lf 3391773))) (node (node (lf 6510092321) (lf 1080987068958376032) (lf 6510092321) (lf 6510092321)) (node (lf 98531217785703672605851654) (lf 864793387331960876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 891789696731439116) (lf 16443580645) (lf 16443580645)) (node (lf 3244369) (lf 9003074047650059616292) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 92369915805712) (lf 8707908139066776682552) (lf 1409359877)) (node (lf 7315234859) (lf 981894675969933328) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192783) (lf 1135009369000722484) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175145169) (lf 15838576648) (lf 16175145169) (lf 16175145169))) (node (node (lf 5435957261) (lf 109964249595948) (lf 8707809069770579001418) (lf 5435957261)) (node (lf 29140480991253) (lf 85767007666204) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 7896161332227578953792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980484285) (lf 8707773006888699510796) (lf 16980484285) (lf 16980484285))) (node (node (lf 51129237020685) (lf 1008913531800387648) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026797) (lf 8265006128515753967656) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218709) (lf 1080987063388209228) (lf 139103322218709) (lf 139103322218709)) (node (lf 3162411) (lf 7674647265562168016932) (lf 3162411) (lf 3162411))) (node (node (lf 88255274414894044227608610) (lf 1116978477548142608) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535120453641) (lf 927851479636181036) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642281) (lf 14093639762) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277145) (lf 7674692304856976687146) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208417415) (lf 119859854393360) (lf 936852082492309564) (lf 11208417415)) (node (lf 59927477723149) (lf 1080977167783411728) (lf 59927477723149) (lf 59927477723149)) (node (lf 101553901350691461298454544) (lf 1080977167783411764) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 112434528969722038816768052) (lf 7674584201973245181964) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 95668450787374) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 981870486714155036) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 981894675969966152) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072801) (lf 9002749779680795328532) (lf 2072801) (lf 2072801))) (node (node (lf 121506840682637) (lf 116561319460940) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810925) (lf 8855446054063609479208) (lf 68723570810925) (lf 68723570810925)) (node (lf 12986944728738600452128) (lf 9150593980134220103758) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391803) (lf 7674692301558441803812) (lf 3391803) (lf 3391803))) (node (node (lf 100617059360903) (lf 3490021392) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081294923) (lf 1008919572671741996) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579048063144) (lf 891789696731021320) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473761) (lf 828760193877082162) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13624254603) (lf 107212853313564) (lf 120959567364166) (lf 13624254603)) (node (lf 7583834159) (lf 1135026961187029008) (lf 7583834159) (lf 7583834159)) (node (lf 133605092925651) (lf 8265069186607118663734) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986667575) (lf 6936777489418304241676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237127) (lf 109964249595956) (lf 1237127) (lf 1237127)) (node (lf 66524279136309) (lf 92362466754600) (lf 66524279136309) (lf 66524279136309)) (node (lf 120960977617050) (lf 9150548940839411433544) (lf 120960977617050) (lf 120960977617050)) (node (lf 3227913) (lf 9002857866071852417044) (lf 3227913) (lf 3227913))) (node (node (lf 221199) (lf 1008922877850550356) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 109955995041836) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 9150566962934502342742) (lf 1892547) (lf 1892547)) (node (lf 3424585) (lf 7748542328248197529636) (lf 3424585) (lf 3424585))) (node (node (lf 3825541157) (lf 864786790262095888) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921869) (lf 1117024657037197356) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722662989) (lf 1062939679260966920) (lf 62129722662989) (lf 62129722662989)) (node (lf 3285391) (lf 1098976173398622258) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 134152767569976) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 900825483422728208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 936862535504150670) (lf 1008901980485681198) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449731119) (lf 891816085010481160) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 1080971124227833896) (lf 15838576728) (lf 1171471)) (node (lf 133603213631667) (lf 927827290380140572) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206549) (lf 9150485886046581620800) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727732084845) (lf 111060070252556) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 107214866579514) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 1008898681950601256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556749) (lf 1080980466318344268) (lf 68725718556749) (lf 68725718556749)) (node (lf 3359007) (lf 6789167521225479897124) (lf 3359007) (lf 3359007))) (node (node (lf 1581217) (lf 1135039060579942512) (lf 1581217) (lf 1581217)) (node (lf 127007486189767) (lf 1135009369000722476) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547813) (lf 11409285162) (lf 16443547813) (lf 16443547813)) (node (lf 3162451) (lf 103365233573926) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483200005) (lf 95668450738192) (lf 114361826410556) (lf 2483200005)) (node (lf 33538124898317) (lf 1135017065582231568) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843418185) (lf 1080969471201902644) (lf 62127843418185) (lf 62127843418185)) (node (lf 7718199347) (lf 1044949469739221000) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 117660831105068) (lf 1098992666073038928) (lf 5570207763)) (node (lf 33538930286613) (lf 864776895462899740) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430126230) (lf 8043744292016778559552) (lf 14430126230) (lf 14430126230)) (node (lf 139104664395965) (lf 1044912086343942156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663780156267462668) (lf 1135012670153392192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064504349) (lf 7822320299542938452008) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520916) (lf 1135043453861691468) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3211569) (lf 8560090981101837107236) (lf 3211569) (lf 3211569))) (node (node (lf 92370051022980) (lf 92362466721808) (lf 92370051022980) (lf 92370051022980)) (node (lf 57730333810761) (lf 1008916274136809516) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807751488355205353373736) (lf 15570108511) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391835) (lf 114360618450986) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740061023700435124228) (lf 136352529055760) (lf 1044938474623008828) (lf 9740061023700435124228)) (node (lf 96218677297294) (lf 981901273039798288) (lf 96218677297294) (lf 96218677297294)) (node (lf 132506252353737) (lf 1008923970718318644) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104664576213) (lf 9002749775282748817420) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981059645083369476) (lf 864786796906020910) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407757334) (lf 7896134290838605381660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900407449987498056) (lf 8043708267617806041160) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2040001) (lf 7674647256766074994708) (lf 2040001) (lf 2040001))) (node (node (lf 121508719730837) (lf 123158389325900) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 9298239969427482083368) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709823778976) (lf 8043744303011894837332) (lf 123709823778976) (lf 123709823778976)) (node (lf 3350935) (lf 9002857874867945439268) (lf 3350935) (lf 3350935))) (node (node (lf 8486285992611741450374) (lf 109955994976272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 1080980466318344236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052578913616040) (lf 801722100888010760) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162467) (lf 7674692309255023198258) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13624369291) (lf 981891931620196380) (lf 114362765934666) (lf 13624369291)) (node (lf 7583670313) (lf 1117024657037197328) (lf 7583670313) (lf 7583670313)) (node (lf 8929188018558074372242) (lf 7379562422871689527354) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305946681) (lf 7674674273965792755724) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159239) (lf 117660831105076) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542185) (lf 900812289283031080) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555817045) (lf 9150566955237920948296) (lf 53332555817045) (lf 53332555817045)) (node (lf 3178765) (lf 120956211920916) (lf 3178765) (lf 3178765))) (node (node (lf 1319067) (lf 981902379597906006) (lf 1319067) (lf 1319067)) (node (lf 106115490054304) (lf 117653515960364) (lf 106115490054304) (lf 106115490054304)) (node (lf 1925283) (lf 9298167937122211463254) (lf 1925283) (lf 1925283)) (node (lf 3244363) (lf 9002947946860493013028) (lf 3244363) (lf 3244363))) (node (node (lf 57727112224777) (lf 963865983540641808) (lf 57727112224777) (lf 57727112224777)) (node (lf 59929625501773) (lf 1008901980485484590) (lf 59929625501773) (lf 59929625501773)) (node (lf 68726792233005) (lf 11140382728) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506545) (lf 103366441533496) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 7748569360841078079544) (lf 1597575)) (node (lf 129205167022219) (lf 1008911876090232848) (lf 129205167022219) (lf 129205167022219)) (node (lf 1712209) (lf 9150593962542034059310) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 1062952873400696840) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222795) (lf 10939170860) (lf 134155183489116) (lf 11745222795)) (node (lf 1089973376418857106) (lf 1008892084880769052) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134155184283796) (lf 963875879145537600) (lf 134155184283796) (lf 134155184283796)) (node (lf 14020088513050675347516) (lf 120955675049996) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698127515) (lf 1080971125435793466) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 7379517376979811090472) (lf 102816351084699) (lf 102816351084699)) (node (lf 105181121531399715726983244) (lf 1008923970718318668) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3178789) (lf 7674611236765148987428) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 783712100156669968) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 954868679756480556) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 101161445818424) (lf 7047274567) (lf 7047274567)) (node (lf 3342675) (lf 127554489745446) (lf 3342675) (lf 3342675)))) (node (node (node (lf 90169886736517) (lf 107214866432016) (lf 127555966140476) (lf 90169886736517)) (node (lf 3020201997) (lf 119852807847952) (lf 3020201997) (lf 3020201997)) (node (lf 62127843418129) (lf 963880277192015924) (lf 62127843418129) (lf 62127843418129)) (node (lf 16309182643) (lf 1044956066809085960) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 123158389325868) (lf 1062970465587003480) (lf 12013707411)) (node (lf 64325255864341) (lf 9298023790048298139676) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603593) (lf 8265123235300205346880) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007727) (lf 9003074034455920082956) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230805) (lf 954873085252239432) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860061) (lf 9150485872852442087464) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471708) (lf 9298113889528636407886) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3424565) (lf 101166076067876) (lf 3424565) (lf 3424565))) (node (node (lf 1368103) (lf 900812289282998288) (lf 1368103) (lf 1368103)) (node (lf 12101532535098593321030) (lf 113254932774956) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 132506789388489) (lf 127550328922200) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244381) (lf 936842186887659562) (lf 3244381) (lf 3244381)))) (node (node (node (lf 9740205152083120300036) (lf 107212853051420) (lf 9003002003250161090620) (lf 9740205152083120300036)) (node (lf 3154485289) (lf 1135023662652096528) (lf 3154485289) (lf 3154485289)) (node (lf 1080987069898670280) (lf 1135039055815114804) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1135043461982863588) (lf 6936741460621285212172) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14295474325) (lf 963877534318641198) (lf 14295474325) (lf 14295474325)) (node (lf 100617327796375) (lf 8265096193911231774748) (lf 100617327796375) (lf 100617327796375)) (node (lf 104575551798932480008470554) (lf 8043735289215570313288) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1135043461647171776) (lf 8707664924895688933396) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 8117414157133615939732) (lf 954876383787122766) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1135012671898730652) (lf 900815587817930796) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106994141370981130044981282) (lf 8265123246295321624660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506497) (lf 115459727441956) (lf 3506497) (lf 3506497))) (node (node (lf 2751782949) (lf 117653515894800) (lf 2751782949) (lf 2751782949)) (node (lf 129207314768011) (lf 1080981565829988396) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742763) (lf 765702099425329160) (lf 7315742763) (lf 7315742763)) (node (lf 3211625) (lf 108863597101106) (lf 3211625) (lf 3211625)))) (node (node (node (lf 24740957921293) (lf 1135014318951071772) (lf 129755928952906) (lf 24740957921293)) (node (lf 4362412049) (lf 7084306414808068325404) (lf 4362412049) (lf 4362412049)) (node (lf 51133264076883) (lf 954865381221695546) (lf 51133264076883) (lf 51133264076883)) (node (lf 13872496543863466033208) (lf 9002839847275296391180) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458901) (lf 138551552344116) (lf 12416458901) (lf 12416458901)) (node (lf 106115288719529) (lf 963862685005742120) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398294605) (lf 9298239987019668127816) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326221) (lf 9002947938064399990804) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 1080981571400237142) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 136347495333932) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 9150593986731289870426) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 1044925280483475492) (lf 3457357) (lf 3457357))) (node (node (lf 101716168335525) (lf 100059182432272) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249052440094493458444) (lf 8855256906177794457646) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 110016824881924623227781164) (lf 1044926379994693640) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3195253) (lf 8117414170323392626744) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597587) (lf 3408255) (lf 1044936275599753272) (lf 1597587)) (node (lf 1053944578863022218) (lf 109956263641104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523155985) (lf 900819985864507444) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992464) (lf 14093533192) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892968591) (lf 107214866432044) (lf 8707773038774536716358) (lf 13892968591)) (node (lf 64325255864371) (lf 7084333436405832597532) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587159) (lf 1135012667535753280) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549869) (lf 7453376395475658784780) (lf 16980549869) (lf 16980549869))) (node (node (lf 8043618171440365453450) (lf 954870336271843392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103366643761306) (lf 8264979106917989695528) (lf 103366643761306) (lf 103366643761306)) (node (lf 123709890977949) (lf 1008926169741606988) (lf 123709890977949) (lf 123709890977949)) (node (lf 3309861) (lf 9002776810074652622884) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 954848888546885648) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 1080969471201902636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 13288333382) (lf 15638257831) (lf 15638257831)) (node (lf 3490135) (lf 8707854085975643488294) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4765048839) (lf 13086851088) (lf 7674737350748855124028) (lf 4765048839)) (node (lf 7315234829) (lf 954876376337989648) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192721) (lf 117653516156980) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867061) (lf 6272631652368769122316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013756563) (lf 131954482479148) (lf 9003074078436385194076) (lf 12013756563)) (node (lf 64324987297813) (lf 8265042150715703230492) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426882121) (lf 9298276011418640646208) (lf 66526426882121) (lf 66526426882121)) (node (lf 974943) (lf 7674584206371291693076) (lf 974943) (lf 974943))) (node (node (lf 88521223348365) (lf 1080973874818842696) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221912093) (lf 9150539916047970631720) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 8265123242996786741326) (lf 778319) (lf 778319)) (node (lf 3473719) (lf 8707691955289546227748) (lf 3473719) (lf 3473719))) (node (node (lf 100617059377319) (lf 1080956277062172688) (lf 100617059377319) (lf 100617059377319)) (node (lf 13960290502) (lf 131948912148524) (lf 13960290502) (lf 13960290502)) (node (lf 136905372803241) (lf 765688905285599240) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 6936804531906789441586) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033517067) (lf 878304192388087836) (lf 111063962566726) (lf 5033517067)) (node (lf 4362461225) (lf 1117010363385823248) (lf 4362461225) (lf 4362461225)) (node (lf 102158438020456222141603906) (lf 9150449851752004452406) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982748884) (lf 8560054939110678544396) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1237015) (lf 1116999921649516590) (lf 1237015) (lf 1237015)) (node (lf 100617260679318) (lf 9298140883638609985564) (lf 100617260679318) (lf 100617260679318)) (node (lf 121510733373595) (lf 9298113886230101524552) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 9002839851673342902292) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 1080977173353726030) (lf 270363) (lf 270363)) (node (lf 532543) (lf 1116988373152940076) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 9150666041026793046100) (lf 1876163) (lf 1876163)) (node (lf 3211591) (lf 129753378816036) (lf 3211591) (lf 3211591))) (node (node (lf 3825541159) (lf 136347495268368) (lf 3825541159) (lf 3825541159)) (node (lf 1053962173196812426) (lf 1135026961187029036) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15772246187) (lf 936838887815544840) (lf 15772246187) (lf 15772246187)) (node (lf 3178861) (lf 9002902918560800620594) (lf 3178861) (lf 3178861)))) (node (node (node (lf 81000834017446539126980612) (lf 878297596123529256) (lf 129756331606096) (lf 81000834017446539126980612)) (node (lf 11216124825265393434640) (lf 9297915703657241051164) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 64327135158293) (lf 8043744288718243676218) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114361) (lf 7674692288364302270476) (lf 16712114361) (lf 16712114361))) (node (node (lf 12349259924) (lf 963877534855512118) (lf 12349259924) (lf 12349259924)) (node (lf 16711622839) (lf 1116985074618040360) (lf 16711622839) (lf 16711622839)) (node (lf 51133398229021) (lf 981897974504865868) (lf 51133398229021) (lf 51133398229021)) (node (lf 3227925) (lf 9003074038853966594068) (lf 3227925) (lf 3227925))) (node (node (lf 4362346525) (lf 1008926176385433690) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 100060658843692) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 9298276037806919712880) (lf 7852630117) (lf 7852630117)) (node (lf 3490127) (lf 8707854084876131860516) (lf 3490127) (lf 3490127))) (node (node (lf 101166412513444) (lf 123151745187856) (lf 101166412513444) (lf 101166412513444)) (node (lf 100949364644900102929465414) (lf 7822284274044454305838) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399416036) (lf 1098976173398310920) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375481) (lf 108863999754296) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p27177 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45b60cd916ca2a70dec8a9515586f645528b0c63722c145061bd9140a22b160488a513386c244ca881c19b220545261bd9148a3db149487941af833606ba0d8c19b036108660cf8218843b067c10e421b833e086a1f0c37b07c10f6e1bd83da87b30dec1ec465f8342197a0e8c19d03a107360ce81cc83a706740e9421f833e087a148c1a105210a560d0829488e70df4239446d86fa11b20e5c19d03950e7e1bc839e8533068414c429383420a4a14bc1a1052d0e861bc83a0873b0de41ce439986f20e621cdc37907350f761bd83dc87bf0dec1ef447186fa11c2870c37b21c147461bc91d0a3d70bfc8e55191833e46420d9c58f036505760d0815c8be706742f951e98b0e195a8f3c043039d479612981caa3c702e406e47118e2205b28f0c5870b8e477e2b28656a3bb03ac07d479f8f961e7a39ec8050e79476e074830901fd47660c480faa3af010c8e781cea3ab064408051d380960f0a8e8c04b0b420e828e7c09b012e00828e6c567002e073a8e5c0e905b5151629c8544a2a310cc8a851c984da09bc50c51c7a38e11e42428eeaa38f420423f8eec88df0df4237439381d60e4a8e2c17f0652041c09551c38b0a172a8e0c4c30a0e46d48dfc1810f9a04ac386c75b0e1946f6087868b08ba13622a4c5390a9146ee26184b9168546e62cf85ca85b303a416c51b78f8a200e4028802a36b14e40c085070a8946ce2cf85c6a3633bcc848847b211111be31b846ea35f0df424a4393872612c28d6c19101f911be061846ea3570f0c1e28405074146a61bd85df0ae9469e0ba80f88e5b1d3c39651a5831205d40ab51a3817211c28d0cf5708ee3d62144c1990511467e1348c06a33b0df405c846ea3370df4237519980a61f6e3ed86eb8f7e1baa8cbc0e905b946560ce859f0399464e08a8158a323177c038821ea31f14ac22c518d8c7e1a628c5c18b06dd06d60cd858f036946268c48e57044e3a228c4c23d04463982875c23b21d5461e0cb805b041d461650f8ab900ee2e928c1d08d075a41928c0ce971d360fa4747517f87e20f9c83a4dc1814e02a46e0517d81d612ba8bdc635064145e61f59094a2ef05bc0ba80faa2d7066c8b551758cb245ce3198492a2e305bc0ba8100a2df163c32b47038f7e1c0a8b6c033035d45ae01981b4a2d3162c35686568e0b1d3c3824b1b8b422c6a8b3c4c30a8944b62bf8029225945962bf86950be91cc640587308367066c01a81b2a2c7098c13c89e68207040c2c185812135040e7af857f1ec103fe07f8171020545860618472859b0d8c166515f8b121f5a8aec379008a027c1d0515b85a22c6a8acc58922af00cc3eb515580ce0f6a8a9c11702260f6a8a8c43f084e28c2094c5390a8e04a48a7c7c3229b204c383514b831e0236075810081130224005808c839f06740e7514980ce0f7258dc19d1635451683f914520dd451e08484daa28b0fb47485143813e10428a0c06707bd44fe23584e6a27b41fc1fa8e90a27716142ed8600a2731d5c3e4c7cb0f9144de01880b3004144d6074818f05f20402899c68b021e0c3a0aec63701860a520adc15b02de0572898c1a900a244be38c86e5901a1b92896c19322570aec12181aca25300c4042512780260212067c0af057e033a892c03102960232891c7e30e354486018814d0109447e0f781a8a23b1a4c1fa85f4a23700941f980a500fd44662f885570fbe202c3e751178d26121c3245115832600b412281aca227063c07e5111831203f2041c083026604fc0bd47e38ffa1f8a887c6950c9144360f581a8a21703cc16d51098b060afc0d6510781e612ba380c71d0fce1c023b5c16d0f5e204c38846ef8ed6202c37751058e7220743ff51038b1206c26decdbd047208dc6e54dbd9b7a08fc6f350fd80ca020a2fbc37b21f917ce2cf81fb05aa011c0e845518bee15442f9510181ee43fe07a817aa1fb177c03883dc816702d4059817aa1f71cc440587f4a1cf0684873475d90161daa36dc6db0eb91f5e0cd81b28eef1fb43bb472790161c9a3cac0eb02f51b7e36f87948dbb1b743eb475f8dba1d7a87cc76f0ffa1e4a87bc5f50ed6202c3ef4725901a1c92391c80b0e451cae3fe872a8df3066c0da45ad8b3216b2303c7c70fda1be2076c0ed01e20082301c6070ab6180a87ac0e701ca0082879c11709cd317e2f7807b07f12c6e02581d08cbf02dc14a46598cbe157432c4b15962a0bc417182ef16352c5658a8c5f05ca2caa58ac2e705e62c52878c239046e088473050ef9ef208fc72450ed9f0e08fc72750eb847e08947d44c71865a31c2874d00708ee4012873c0b70c6a0a52800d00907d64002872c18921c703a408050e18226045c1ef50dda0020fb480650d782e605dc0ac41a9832606a286ac19d0aca0a3c0e9429b8536435486e8f4f053a3f5214dd0d705620a6c1568f32a1bf045418e50dd853e0ad479150dba19e24ac41d826911a1433e86788db04ca213286ad0d521af435c15282bb1e41435e7a082a11f95435679a8fbf05523ff282cc61b0c3a4162868d0d521a2435c86cccc9087e287a86bc4390846340286ad0d51a4e28ec21d8ccaa1ab1064869ccf1086a28aa20cc42d0862106452250d1885e10cc20e8cd0a19f099c13e8830a19b010c023817aa197099c13e89f4a193047427350c785f603a407f50c580620372861c18706d5) (q (ReplayFast.packedGroup 6 0xdaa94cc3610d121f3a94bc19f033a094294ac6890d354a4e03c817d02594a462ee85fca51f063c1b7528d820e1a24187528b89e60e0a852c4f1078e106c8525289a19a0952167c66701c60b3a943c73d0e913cf688b869c9c1338240fa81e91e79382670481eb1bb54a163e287c710061fac33c86bd0c3d4a0e3a187cca26f01940cf9136a503198c1674e4b847e08e4725527f847e08e47204f3f9cea08dc79f50c19f0608dc75a5027a4fe409c33790c0a4ff19ac33890288623041c19b868906211e7e330922f100e1f243cf854902c2129a54ac4f30a1a2a52877d0ef047208dc758527d8bd61a7293dc0f3096549e6343911ca45f198433b5075a302151c83a40bd818202f40bd4adf8a12142c2788adea44705648c98113043d42a68c085e90a8e42a2893c009224d435608a817a9afb02749174d47a1aa488a696cd471a5a35f26a3d279087e10ac6a3527994d6109c5245277813e104a927c0e3249d49d60a080b2a4e7497414d527180ca49be2ee821ca4db0d4491043118e8a0c42510c41b086a10b45104d2d9a5a106c6a54a0b85c6282a2e7c6350cb517362e685590b9d49ae04d81c704a949a606980d90041499e23284aea4cb00ec0de526382f20b7a930ca1b197a09d45d0525f8d0e1a6a3a5c74b02551df63be87c6a2670a0c899525d816e0a4292dc7452265496607984b0a4af09ec13a8afea4ab151488b8698a4a7473c12a44e586fa0dec2725251813e0952927c667059949368a1919124791e0608080ff01b243d2370c6e10f01492e071866710454926274817708210bde17b9240a48f4804096474b8e161d2a922c03121f91c1e2868706a48706fc1285241837e09540bc82dca41f0474907523f88ca441a91ec09f04a548ee88b854482db1d3c084868702da127c26c5239822e147c0ac5237a1ea040291ac55b0ad6196a919c55b043948c62c686f8a45f0e44209522d831205625bbc7af0f85280e096870b0ead1996501866516ed39fe73f80a31c2131560c481528ccb199462a8a02a45716242e55211820e4842914c11102260082913c0eb0961484619b9210a44b0a5c8e5522385ae0a52910c115063d487e06b80fca43b0f1c3078400a43700d437c52198eae1f242a4521782fa484c144c3370511485601a80f8a42714341c1520fa41e139a908c6890621483e0ae831c9cbb08dc72e4c318fe21d4a3b4c7690f8d2dde618827116ed483606a80d10041482e0a780fe8eff1dfc3e8520981ae03fa903c46522f9481617080fe98ab09d45bb480d8d160f1c26d46658da63152306c17302f203e2144c689020e0d8428681810a721f043e18745229a1fc4188830f025604b434d8699101a016c2eb862d015a01e42f887df0e4e1cc4387820d0512199430687cea407453438852018e1a20628ffc2451cb947f60b991fb82f203ea8fcc38f0ae9447688e8382a3ef167c0e751f58b1a06c28f9c11709d147c60b391e58c1210028ebc5a1073d472689185f4a38f062406b8154a37b03ac06380faa36344e41c151ab81d203f28bcc1070259458e033808aa2bf04b48a783828fdf1f243f751478d0e136289ec0d701f51f4e3f887d2a23b1a6c88bc7f10f85442601a915ea18716742c285c6904705b43e84821871a12c240fc68707992076286854490371d343e64813818618dc14b48118fe21a72406c6990afe1a6a041c0310105202e1bd91aa900b06748f24129830204a23fec19d23ad1fe68e391b08fe715fc88b47ed8afe44723e5d13d20f51efe13591c88f6314ec8de454787da45e21e7c27b22c50f3629d9146841f00bc8844197832e083a106c19704190dd61ba83ce870714e42a3437386e60e0a1c4c37307110b3e1b182ce837b06540de41bb832a06ea186c37507990b2e1b182ca85170d8418641ab832606aa0d3c193034d06b60c981ac83330664145475b86be430a1b5c35f06d50e161b98384870f0dcc1c3438b86e60e2a22fc37708bd118e1bb846288c30ddc23044d78a76135a26dc53b09b5100629f84008dc31d6c37047598eb61d623a6c75b0e991d0e3ad874282db1f2c0b6470b8f961c2a3bfc7cb0efd1d3e3e587b08e431d3c39046f78e9e1bda376c74f0dd91eee3df87ba8f531efc3d4478b8f7e1e2a37ac7bf0de901063f680408fd71fb43f5477d8fda1df23b4c7ed0ed11c5640287148e6f201439b479d900a1e723b3c8050ecd1fc640988108f5f204c3d7477590261dd23a3c8130e8d1cd640987348f9f20743e746d9903a1b623d6c81d0f591e6640e87988ef320743bc4745903a1d1239cc81d0e711f9e3f387f88f731f9c3dc47a78fce1e9a3dbc7fd0f6d1e1e3fe87868edf1ff43b746f38ffa1bca3d1c80d0f451e1640687848e5f2034397470f90161c3a003c80b000d1e3e405878e8d83208c36047d3903e1b023e8c8210d811f3e40d86c08c631fcc31847158fe218c22abc7d30aad1c4e3e885568e1f1f3c2ab416d8e2605b2370c71502d91b66387816c80831b8402040078db2001a383c1810a72151c3e188130e0e041c09588110d121a643e0881d0e8a0aac187512b832615fc895430f86c20c3a188c3610621136629d84d8894f14f425344a98a7a12a21ffc53f07fd100e29f840287970dd41e543c986ea0f222a1c5390a8547be0c38544a353067c8d451a386fa468a8adc5a122b5) (ReplayFast.packedGroup 6 0x286412c89f2a73b4e743df89bea7b7119424853d98c7e19da9ebc5f302f54f5618982dea77f4efc5c282e317414f4e13d89d495cb2b94131827b13894f4618083050b994f3e16a81d0a79b2ed42f48ba4a79700c407d53c99eb237741d58f50a433061c90c53c780c604e404553c1891245f27c1cf832782379a9e2d22717311da63b48548a7870c5410f53c1875a3d929dfc2e705e22dea9dec181274d4eee032824ea773054424b44a9870212a292bd25713bd4ede0c384c724314ed657e8b9f04ee27728f7c9c704fa2d9289cd1ef22721d6a90cd2190eb54ece1808b9ea76319b485e53af84fa277a9d6c14501114eae5b68bd30c7e2f429d4d3a904d2099c4e653a996aa09f44e2535b82a20222572d35b15c94e9e26393a5a66e15229d1c1bf05b94b160df92c4a7431bd4985539f84f626527adc6630cf13d4e7ad83e91ea54e76138826d16512f262148bc8a7374e6c4e6827913554e6e13d827d15d94e668db8548a72f09f44f05395867a2fa29c9c26516b94e468139020971f4e4419e8325171d4e465c3833117454e3e5768b0106562baa9c6cf5307da39129c3c6430c822faa9b7c0bb05294d6e13489aa94ef2cb41a58a76a65700d40d752c380524b0a97cc62f25f11e7e25e879e8c8b15fc322527983d24caa887c2bd221d37662bc8dd8a18313cc93c4d47808e351a725ce4b21811c1e1988706904f4e1c413535189ea4d6a9a6c57d26994b9601692e4a51300bc9a8420f8326083a90ec09b2511203604a921c821f043c40651678a72459a106c233041903be077936ea23f00a488f526583ca4992962c0e925894a3619b928ca473063491c52138302484a9c5c19101194a76246929ca713112c6be4fa7846a08847d3538784c2096c43c4885910a096412f8878910b221412b88a0904f209c12b882aa70b0d549c1c35d022a0c82704c61915f907ce70481e703e63792106c05b0bae08321efc4dd07bd4e0601a937f829e03729bec0b301b94c7e261931ea6f3148c9bc537b8cc60b323bec06500c2094a201c3830efa100a9bcc46521e54dde0c6854ea27b062489e53758ace157c2e2537380920e6a518ce21074e4192212c17502e20552022c04502f5106620c8a31147210946804a31887610845185371a6e210ec21c842d14754dc69b88a69085e28e29b8c43d0862349a9b7c1c505b94db60f88e089b934db405480a71b914db671680a31d514dae9b58ed305423b029b5c2b905463caa7f5c27504fa2e4277ecefd054e0afc7f04efd9dee0aa47674ed59dfa3fac15f8ed49dfb0aa41538efca587076c961804ea6d312f49175367a06a0fa481653658a7214f46b6536385060b129b0c5df00e214941ef535fa56e18a2897d12f009d4d76032821ea6b704249ab5359830204aa945c18508524a2a9abc181025949160a5924496732ce425e8b3aa6ab18cc23953538c6a195a9a8c2b303554d3e0a59128a69b07bc0d5534b8ca214d29a4c065010d4d1e2b5855d0c094d16032821ca6870a5419046458d2619126b0c6411ac14436016857d046e44320ddc599007607940dd511f8afa447a9a0c5dd043d4cfe357865c8dc31b84200533d8016087a99dc635267302dc14b5337a36e19e299ac55b043d4b6e2ac92da8fdb08cc3f648238ad611ca1fec3fd07f6208a999c58f22d54cc618983528dcf1bcc373532f830e1a1c279932d867a4a6c6188698a6570094051823726534b0c02b5327817211b28b0c37d22c14c9615f81aaa647163490d5321823a0c7a8ebc04b23ad4c7e29c85050c7a459c98ed1b70ced4b1617d82dc9bb307d49624dcf807e06ea107c245041d1d1e3a3830e9b9b373c15482ab1b99373e6e782bf1bb14c6e31185fd0ac61a0c96e5319857609040d653178da2180a98ac66b09914c4e2ee8604a6231774300530f8bb60f72986c5df07bd1cc63988198a61701741f6807ea61314bc29b9307822e13aa982c313052d0c3602e85d506190e1e2cb83ad007a0e1a8c3c5d70466461a932c59924c90c361f6830ca6070b4414a4cdb8bd2336a980c0eb09594bfe0378071063d4bf600983dca1ef01742ea83ed21ee0c3297dc02d0052371297cc0b10542066439881aca5ef13748d152f586d64bc433b47318e621c5a979c32b16c94bc63ac8808a5df0eec2e252ed8e4606ea975c00d0032021a974c013010d4b9e006801901094b762c292dca21f11fc315910ea5cb09140d447ed8bae1fb2891d1230be14b8e02887db0b554b8612d827118094b7e319919aa5bb188c2e24b53938e2d4c1328b64a42b485437c52db8ac6181296ccae504ca2bb296bc5630bf94b562c586550ad617f2969c27d04d22ffa968c58b0d561952967c56b0cad4b3631980b9091a466a965c03d00a54b260048086a58f016c03f52c58c3216aa323c57b0556191a961d12f0351191e31686469443288420c8cd1083e28a2960c5a10096074a95fc4050bed0dce2cb8372a57b13748a052bb80ba0202323c66b090a191a14cc0c30c6e0a6295cc5db0bf92fc6617826517e10a4e31a8292a56f16348b552b58652309a0dac03503694ace02d8080a56318cc957c5870cb54ab60a690c4a5571aac32c52a9954a2a8c1958aa8a54f019410c4389875a165c01e8388a54b16741cf52a3835a191c950c7e70e394a7e0908356a53b18cc8d1529b867a))) (q (q (ReplayFast.packedGroup 6 0x3d1c7e782a92099412682586192091430639192649e6317a48604ec59d8a0aac79854658c6a0a5276bc2a91dad44c601491309c6737347195463a06e0ed47064a31946241e2556c32506760cf45565329a4d203ea65ac581265125064a08ca3994632d425e8938928325044c44cb5898e328a653c2f118c532966538cb5097e12e4642494192f212ec4a04ca392e612fc49e4c93994a324c651841d1931324e2138433192551860c0914ea8bf14542808d1e940705fc19d8a0328b151762f4909aa2df18d48b7545b80c601840bd54418d92181293fc009001602828c4c283249d375e6eb822104723ed287ecb4909762d12875c06d02f51fbe2f685030c3e1fbc2a14cb5991e12dc6564ca7996a321c2628ca69f4f0df42484c079f4e3d1c1118f1693eb43ac4fa8271180d43ae12d82591435397e1138e5e9e7f32e41388a689e1f00cc87e4f07a1d6462276ad27f1e7d2d7628581289623148ca20426f962209bc7874a7d96ba29f25a6ced5169929c6538826f04ea270a6f8cdf103d23c1a5aacb5513a151660bf833b06d54fa69f48b90a8af1aac3025455833a066c0ff4df383d237ca91dc50524754ff617893fc950f2a1c541832916c52a1e19d8325150d514e2848bbea8a31704314544f8a162efaa26c33b138d2d7e5af8ba088cf119c257544983025122a25d1b70cf551261a4850d282b18fca0a85448e974a3419b81070e95511e54c834317d1511631e86768117004400e808aa8870d24544542da85a2eac5d984b91751510623590f2a7530b8c9d4543fa87615d2a1ec4af095603c41ce543b86fa0de425548b783420df431b8574916722cc45b8574a8730bc45735437851e0c72a1ac2bd1ef550ce1558f2aa863140c5df542fa85e2f8c25d8bd8a85f131c25f8bd4a85b50b425f84b717a150b65e584c517b150ae1d083c2a85312f42a487c50e7a200c16781e31eb54db6233917ca4af495c5f341f3a6da07caa13cbfb04b6283a5afc9df04ca2d7aa12c2fb03a54fa65ab8265139d2a8655089daa5b34b649f451bfa37e096c60151b1830e14248d8942385de4a6aa10c5091725507e050817aa82f18fca0b541d83022662400c0eb22791cd6141866305861cd44008674a83714242a154198a0614145e154178a8650563e287c310061fc433b86b52319504e1fa8e94a82301a410e53eb99f2337c3208c38a73f34bc3208c42a5b308e49cf4f15a5b23c52900c68702121a64900812aa777190c332539f9f7208847b652d9844208e47dd523b867a44e26fbc1eb03ae37da855c66d21553c360fa81e103d23c32878d0f1277546fe50b911784b227c25adc52523e52d565c9826516b12a865ce826516b5279e03d8077154127165aa9117138a09ac12b89e6938b273412f89c4a22f2d544d589ad04b226d25aad11704da09dc1308b54a22f4b64138825b16053e1607982de8d3b48ec34e4f3d8c7e3cba253c0e3094d2d3e1a28b4e9e5f143490983491e792d3e31f911694fb3cbc53e4a71969e09b45384de988aa37a278fd1bf07053bf621f8efc9c9f3c7c1128e4e9e5f2a6413689a49dfb109c4e94ed5a4ae09bc9f54ec39daa3b0c7978f849bd33bf47b78ebf05563c9a0d1c1a31bd12d365a6826d14dd3c3e9cf8b109cab3c3c72082211ca93c3e11b82251e1d3cbe15582bf1e5d503e12e827513d150363648602a81714142a254098a1a0d0c89c54078d8e180aa02c5a5098e42aa8bcc585078938be71781f503d6377a7b5c181066645e2717cf6b03d238baa01d1b10eb53b0e76a8ec2a7530cec90c5183a30638829c9d2e1275227749c98b9e95670d145595401875a3d4218bc31702f54ffe5e98509177120464088752a1bb4374736532980524ca29fec33b22714fee01e804ea7f3166c1c54e5b81e60b726dfcdbf1cb60eb472f52eda5da1c5a6e5c029005a372a303c27d13a102ae30380aa9b9f166c6e753f7822a0a5418e53f5831202229dac17f1c4f0d0c1b54dff8f5e1d4a6e9ce271b9b41ac1d5908e8e6318b439841a3834637346e982a71bfd04c63678a9a825f04bc0af8130a73718fc384870b1006205c8c6869d0d6a4ed293ec07915e12c469cd8b10a22f1434909911724f9453e2869213229e04c29dac6190ce94e7e5ba826d14014e6e5738275135d2d765ae826f273d2d764c9827514e92b969ce8ae515fa27741308b5ca2bb1efc9cd93b498a747448ae824e988f311c500842918a54fce50382e713f14fc6139827514254fbe139827514354fae4e08275169940a673b823f20514b86970827304ea09744f34dd5808e07420efc1f103be37529ddd3eb27754f769ee827304ea283a9f6c067010d4f8e7af823f1c894e769f1827504ba09bc4d647bfa73a1efc139827513694f3e2f585ed19993e0e7ac8f5507623772652cc9b1972106c6524f53823a0c8267bccf70bde332a78dcf531ebd073e02581ce9bcb37540f18de49e33011c9e74f099bc207847844f159ef2089c78c4dd79bae3e0c1138f1b075a3c529ddcf1d044a39326f3c0972775375e6f382271bad4fae11f82271c7d37a66e68de8948f291c534841b14754fa67b682271e2d4f9e1b592f10cf14c7631f931d0a91358631f8d60a7cb198c98f53e3a7c626fc12b89f2a7c7096c1368b06a7c328ac12d8c0ca7bf09c450053dd945609c464652e1a5c2) (ReplayFast.packedGroup 6 0x14ec1e5549d8916468aa4dc48b25ed145e29d85390a2d526629d853d0c56117aa4bcdaf20ef0ebc6d5447f829a05446c490771b35033e01180311b1211fc06754938c5614ec29e9492a92b36448ad8d8ca927117ca48c4791b55523e6d583b11b01145e3498516a91b132c01e87a10db60e12a44c53d0a7211ec265948929171e3c3d0528986e6133c3d38762879314fc29d85d507910dce29f853d06e507b60f69288879701741e554898a7614f40578460a90f1d743da54858c3a1102a41c1710959520601e8384a2c7052c8b1547f888e51f63c3871aa807440ca00c589243607f407f53eb887e10ac6224c15830e500a510cc15144233242148cc0a61b01c49864fb380964faa731c1910a9d393e72782370442398a7d6d0cd03a537ee7d68fb3075a37ea9f8cddd28023d729f5c5a107394f7e5da8b670c7e2eca234c37d08d2473a9eed3eb269a30d431f8cdca547160c95153d7a7ae25b44c8864111ed4f5e9a6896b0c7e23b29ddd3d704a94d561288253013607429a6c63d27754ca66898c3d0c7e344298dc09704a54c2e0fe9102a373167c0e8519783f646e2865c97312e24ca27e3c5850b892fee17f919697e30e34410817908252ca698586ef06192c1e1e98414937f0e3493b4057830a10fc2a440559f8e408c1548f3a8003015c0008054936b26d458389bf04ca2ca24f6d0cb13d92c0e8bb815494572fec51549e397e2278a4dac9b504fa099c4d649b5960609a44da51efa3ae0952859c0d501a2473c0bd811324193fae24b9355092531c617d90e48e0313e422e90b2819700bc0d587010195294e8f78b749427284c98d827d04e22f3a509ca53142530969ee89cf1fd62ec2537ca6f04e22f9a5c5cc71184a2db41928b8a984b0ce41938c2498e32e5c6388c2c94a7294c13989d4a6372e5c9f88caaa5e730e45b38b91067a2ed261cd2f318520d0461c52f386720d1c64852e5896e25aa254c661097e12a2453c8a7185e09d44fc48a784e64f7a452c8a5114e008296bc55925ad4b8e4e38b7504f62b9a8c0c1a101ca03a48c0473b96c64bcc5bc415f82c2057c39d4e6f8eaa1d4439e87451cde0b32961c52d0d654a8607482dea3ff3134616827d13f945160f48f0aa21f00f430c857903ea165c1d692e2a0ef15fc8874d478176351a7dcc02926993c2e2c092e4839f16840e74eab86a2437a0b6c53b02d91b8629f86e099cf161498d4c639d563c2c67984b519cd2d0e63182ed05ea316259acb431669318e63182e9191d3db68a28e3f9c7e0fcc1f28e8e9e9b08c47a64f0b9d56130c9614eab99b2337425e8cd49bcb3c2c6f28eab04563db26fbc977130211744b44231846237da71fce9b07ce41da118c2470462090c71f4df79bee390c1168e569bef09146fb4f9d8b0a1802325d2a10c953df627f850b1aad047e03784e1023d304612f827918211f863c287e10aa13c363c286f09bcb3c2c7dc4de39bc637940f781db1f393c2e785822d23fd3c2e72382331e2d38de5768aff05d62ba26fbc233048e3c426fac47b090642ca6f1cdf51bc6077471b4de59efa07947854b3d9e1a37dc6f24b05960a2c8c1338b3ca8f70bd41768b7a8c9318b432454798c5619222e4c5850b914b0e25c8ce2a1fb00ec9614b35966e2cd425e8b30968743f425f84c7168551de6fd8faf07663ecaa3ace0d206e0ecc8175473a11e426c23c908697e718dc5f9547189ea342a7a6ce891f5208ac7a6546f817a11b29acc10909ea4d62a36c379078551ae1bc83bea423030c24a481ba426206c908543fa4ce14d2500c33d140251629fcc4170c514fce404875928b14f9e9b6943ea74f12f49cc9368a3030a542b890f49cef39dc0518e0aa2bf05d40bc807321e91cee39d937a8e9b064417d90e28d830d8433182e705061b043a1874d20eb4dec737c165061d279633189e49b8306146e04e058c7a130c28292548a8f460483a854707ea41da6e0c0790a16457a500c51510211d1e97893d8837b370473780a31c0900fe01f81bc8e771d1c39d49e5940227929d2c32f06622ada8f9c51f23e51f7638287dca5a7518c81942d5840e0b54100522f883e35128cfc63f03060bc494d92f1245d3bde15c8ef6a1974b4c6558265182142ae28a8a3893db27b45094cbda15642ba4f6ca5304ce27b2505c1870a912806505827d140102ae05583829973198425e93a499670e3492c4bf3818611c2505cbf318b927de4fb93f3143527de50582f105d627da505ca0b0cc930565108419143d1a3e3e7868f0ce5304e1a1866305d64f9a504c03f27f1279650389e514112fce1348bf2981b18fc3208a569807061421d93a697ef099446f4a0184ca2fda4f2c26713c9278e50089e297e32fc413e826917d92806500826713f12fee5fd8c0c980305fca364a6986864f9a515ca0f197a28aa4f7ca69197227ba4f8cc0113e129a6534826904ca32ca600cc1504fa300a534cc0104fa304a4f8c9f114d132e650a826714b9305665c8265182932f613389e8983751ac8658cbd04ca306a865d0cb233d51aea358a6e980709a4601546d86764f9a4f8c9f104ce285aa35d0cb14352fee13e826917f5006e05c8490801f003c00d8084a8d311541df54679c0e028c7384c8d9c26028c7414c0d981a0994646526585061d2a3b4c58b0bf90ee63b483b89fc33f841508f6ea097)) (q (ReplayFast.packedGroup 6 0x69a1cbc3970fed069e06783910da21e2436383d32572105c6d981a7071e1b341eb87831b76337c66d8cc287a7105c06781a7071e0e4436686d107a50f5e1ee83d3881a0e341cb85c51b5d0e3e1c8853d071e1b343688d711a3610dc52f438f9b660e3c31e83910a7a1b4436383d31a390e3e1c8853f0a7a0e3c3688d3d148210dc67e438f87221e24067853d082e0f5c28d86c71f4e4ddc2a792490da205bc0b983d1257244fc209840b129228d468c8575087a0e3c662440b8a7a102c218843719ca25d48fc440b8a7a298452e89a10bd214546dc43d7872214f468486d10db90f4e334863d0c2e10dc6b943918a7a14e41eb861d0fb20e341c88db3189e190432193650d8635ba1c8c3d70c3a1e2429e8539082e11ac3ec8379071a0e446a88495081610441e985390a7a25c493447d9882e0efc30e446b8c3a105c1df837d07ae18743c480cf0a7a14e420b838d07220e3c4b88d5108d615d41e8841102e605e404c90ca87bb36ac24084791b5a13746d343d78a7e14e46d980cf0f12187420b83c5077e16741eb8d3307ba14fc29c8d01148a1b1421b8d4487bb35243218c4487af14e429f853d1a76058c91f8465092212549bc8c6709da14840638ad11a920f5c37b8c7d0e960a0c62243d78a7e14e42908d490a7a34ec9bc8ad1018e13b491f8c6708ca058c2fb84df07ae0f742b587d9001a311414a832124ca31f23ecc53f0a7225744ad853d1a7603b425743d78a7214fc4ad895d0a7a34ec1eb936d0ae918763c48db30a721f6430e8465291e33645148a2719e210dc6644a278a721b143658cf50c7a33ca3fbc41302f212c223fc47f1b551f668be861c881705dc20584ea8f1b14f429d87d88f1314f43c6853b0f121b446b286d5195e09f452c47d98da2359468a843714b11e363c684170f120efc29f838d0a761b5465086d11a8209f4521478d8f161e223c1c1a70f051e2e368853b0f161e346638437144d1e3629d842f087a28da3c5c53b19da34842188a648f0b1e1467547898a7214ec3c48ceb0a7214ec3c24789882e14fc29d85391a7e14f45f88d628f0b298c2188d1e8edb05e4259471994b610dc68b46f7823a13aa36eca4d086e354a30ec53d0a72345c671843114b5185e530863d14bd16be67584479a3e10bc6ba44438b8a167420944418bd236c20d5cd070c7a34120d3cdb3034e14f429c8dab1b4e0ebc3358479088e13220d3cdb30356185c6d583af0a7e14e40d384410f121e9c22141a78356185c6d583af0dee36cc335857b019e0fbc1f98da11b5a361426e92bd0ad643dca4e87a71b121f640d385af1b1607548ab447f890236b2223d48b293107b62ed8574835741dc6d881ab03da36146d98dab0cd614fc29e85390c3a029c23f844683db033c0f581ed0c8f18042ecc6c50c09017e29f853b00be17641ba41ed8a7e14ec2e885db0bba36846c7805f06ea1db43af878506e6367c04486471b422d6c0f646478a7e14ec29e85391ac60e3469f41ed8a7e14e4301861108820f8c6d6935b1b3648840f6838d178e352419a8c7c83db14f429c8c8117aa0cd46b741eb8d8e4c5a0d5cdb120ee06ac0f592b71b0907ae067853b0a7207ac0f68ceb19920f9c03e83f11b422afc6d685db0a4a18120f6c53b03da176c6d083e7198e47cc8c241ed8d8e18120f5c53b0a722e945d68baf07ce0fc46d08dad0bb6147430241aba0ee36cc6c58d8103563ee415d82bf1b36362489281ea835736ac38c86dd1b1607bc6d9857b0cd618742d741a78af6121401782bf034e1e843d587a30db61c843fb837303da06ac3238d9f1b2a07540ee94948f0f158c30047839b6e0ec46c147058792521c28b46f78a7e14e41f283c908821e143b6447f8f121e9c26744438cd614f429c84ce834f14f429c9314819f156c6d987870886069c6d883f307ca36146d092bd1b4e524c3cb878f0e0a1fd423f8daf0b12033c6c54577a25a366a23fcdb30f0e110c0d38db107e636142ad83e51b424af46d3806729261e3c3fa847f0b4616440198084834f523c2c28daf0b1a362c0d381eb9b0a14fc29c861d221a029ca3f41a7834e4d6c6cd41a78b1a362c2c28daf291e15dc15d81a70a7e14e430e81eb046a1e0c22341a78b1a362c15d85851b5e523c2bb843703d608d40d387190dba16bc3358daa88871e1c6d9948f0dee16346c584431b360aec2c68d8b0b0a15dc11a8daf0a7e14e430e81eb08821e0ea3e81a6888716346c585851b5e523c221935b1b09110e29f85390886443237bc7871b66523c29f85391b621bdc3c587830c361102067c55b00ce4af46d3847f019e02123c5c55b0eba1e3c1e48da1257a524c6d346f78dee3612221c71f0f16029c22146f79b6236cca47855d0a7e14e405384430f1a1bdc39091630b12362c122802d222a083c963912b055236246c78d9b1b2202dc98251639b6236cca4785390a7e029c22187830eba0f246d087890f4e1e1c2ae8daf1b5643de29e85390cd6132423a848508f2362497b8da68fc343dc32191148f0f36cca4787871b5e16146d885891b1636b41f786930a7e14e430d82390fc211023c3c7871b551e9601891628f0f36b46d9878707de36c42c68d8b291e15dc29e85390cd6120426487a70fb21874a4f47879b5a523c29f853d0a7236ac335848109921e943c39484a93f07ac2d743cb8a7e) (ReplayFast.packedGroup 6 0x1374238473385520aec15f8eca8e2b1c5415382b91fa91c5677382a11db11c3e0df82548e070c0494746ff820e0cdc09643d38ab60f4a37ed46323051bee1f4908e8dbb45d432b46c1a5522ab49d28aaa8bfb161431185fc8d7f1c9c125820c8d7315ac23846978aba17f233fc58b0c0119362c6820687bf125c1ef84948c6b160c98c463188663cc230ec4f1078e0e0c5bb84da8c2f10d46e046138ab2159432e40078662001a10cc2190beb01a487545f1a6524d349cf45d387e20fbc74d45959d6a19b475b456f8ade158430242299c9a08a473044478b0a0f442fe443da0f20fcc74a43d18ac6156c2e3430f8ace157c2e342c38ade15842fe428b8ada157c2fe41dd8ac6156c2e24193a4b2073c72d416b85e20cf431f82c482d3028c03f4167a7421c7a0afcb7f17260bac5e0410da11e3bc423d90868217175c2fa40e18146443a066c4330705010697681a8800f0b9c14186630d1218fc73783d102be1ccc3ff880f06d64d8c16193d90cea1a6434b802f0326120c2bc80e10e924a34187828b02ce05940b4810b021a175c116937b0d821cfc3a186130b2a05ac2d481ef03ba033437d86ff0dfa1f8c3d185f10a12132c21e870f000e18c424d8040887b22d436a86d1125105ae01781a90e3e1c0c06640e18c7e1a2414182e707a2203c34b86990cc61ffc33a85790e664d8c9ec8483058600bc0638e6f02be0dac16386690e7a0b2c9bd924f03ba166406f816b01c21b0430985d3088e10f42d786170602444a30bc193005e32a44928cb122fa499c22d8cb70e2a140438786fb019916be0c880fa887b10f436a83092359111e241850d098e03343ee85aa887b2d1c3698b2682bf0b9c141815e87a31ce43a29074871f14340c09254835713e43d841638f5e1e6a067c43d02c6033c29f853b0a7a0e3c69c84470b5e1b3436893c102c6033c29f853b19fe4b540d5816307b245542ed83d08b5f058c067853f0a761aac67f81ab22aa0f42223c4171cc610f21c7c0cf088e161c20b948f02c614fc1c783c519810e3e067858b0ab6058c1c7914907a1111e20b843d0d8e033c22386330f06146c3ec4447882e10f406781910a9e1b34350851b0ca910f60b1853f0a7a14e469d80eb095e058c06784470b5e18cc95785390a7e058c21e84470b7a351452284371a0116be29f853b0a7234fc29e92071a750f461e88db0888f10f420b83c4887b14e40b1853f083233421ebc417077d0f4e2b5865c87a30fcc6c2439781d647621c8c117031205520d3d2470d31058e1e8861d019e162c0d3841717e2058c1c8853907a633241cb84dd22f90f4e1e8861d02c6105c0d38bf10a720e3c66443d1834e105c5f881630a720f449b883d687a3069c1c88635019e481c36586c50ca9069e29e853902c6185c6b586c502c614f429c81a70c6a185c6b586cb0cae033a0d3c163019e14f429c84170b0e18741e28ce282c70e4436386cd0c6a033c29e841702c6069c1e8851b0caa161c30e83c519890f4620b8e62834f0e4436386d1019e105c0d3851b24920f443b48396834f1b1c366843c82c70f4c06786350d8e1b3420b8391034e195430e8bf10daa18ec35c81631cc645f4276851f09ba0e3c55c8c83199a0d0c38c43918c6a105c1c882e1088e19fc3c644478a7214ec1c8853d1ac60b84067917d253a03fa1c8c53b0a7a14e420b85af1ac60e445f88cea87230e4435f85af0a76058c29c84470d8a1b4c6bc864d196d1afe067863b0d7e19dc1d786748c9b20243ac929b18a116be3c6841717e21e2a1c8c635082e16bc36e83908b5f193429d8539082e35dc3658bf10b5d1b76170864d0cff03ac0c88e6301fa52748be43918722193629d853d0a72358c3668d6687230e44067853b0a72105c6bb8bf10cfa19fc6758d99075e365a1c8c53b082e1b343688d7b17e20e4467746358dba1b5436386cd0c9a033c31a863b0d7214ec0b1853d082e1db46b48caf1ace398c27687850e320b8417591cb18d51e1629d853d06460d0c1958ad921be31fa38cc69918620daa36ec5390c9a14ec20b80cf0c6614f46b186dd0e31193606786330a7a14e432690c909ce43cc0b781750f0a1fdc4a484af1aa22b6c2888dac92931fdc06786330c9a139c0ba853d0a7212bc68b47f7882e033c319864d0fb3139c0b7854e8f0b105c2a780cf0c9e18d429e853908ce35bc68b8adb189e320428a83491b263674141835718da0db416d464d819e13b435087850a36148c326936d0d7205a40b1853d0a7235bc68b8adb189e35b41a4918d102e1c2c096878980fa2f523c2c0cf0d421db43c287890d9619623c4c53d0a7235ac6b7855d0ad6345c2fe84408f0b033c35087838d9a19623b6c0cf0c6645f238cc76d0825187630e80ce8dbb0e343c2461d8b0e525a30bc5390a7a1c62235c63321e510f632c80ce8817047418e43e5a5e219d21ebccc9145210dc67843979b5a0fbc6d84391885e348a0f6c37b0b1607b21c7c0cf0b1606ae1eb8db0819f105c3c48391071e069c06786d10a7e06ac69a8cfb086e28fa0d5c53f1b660e4436686c7019e06ac36883971a9a18f46a54397819e0e4436386cd1b6614fc21b839687af0f946d043d385c24e2a1cbca4b0c7a29220d3c51b24ce05c42a740cf882e0e3c5f883910f12033c28d93da819f105c067838f072e0e4436886cd0b8a)))) (q (q (ReplayFast.packedGroup 6 0x3dcc24d8f7889671814878412d821e0fe43bb812c86c70be48e5412d884605f443f85710abe15b42b3837906fa04b445588c50a7e024c45182f711360d8c36a88b30852484c3e0890b0db2037c07184b3115d242e1bd837d0212041c45886f7113d228e211812d10f609ec36988be825b1b4c096481b86f60df448686f7127504b621184ed10fe09d403b837b06fa257c4c788a3069604b44c086f70daa245c4c386891862089c40d412d82fa0424096914d0f864a2c36a89869147107c4a84837824214d23bbc6c9021d108e211868b8daa2122211c4230da62132211c82d0eee20dc2768423104a060443f8841084e0e0c3e1914d0d163daa3bbc423104a21fc4208427105a0df41bd86f7108e0424276818107061f0c8a6883309da0d149ab868b80fa20fa211c87f108214fc2768571003e108c41a83630d9e213c33186d3109a182421387770f821f3c3458837069a4fda3bbc543097a1dd2345c37b06fa1a2c98388468847108c367884e884720cc1bc837d24f6211433084bd05ee20a443f884105e61b4c42684270b4e4cdc2a143f9821e0fe4369842310fe0de436a94688eeb50ec4224423909a21fc420883d08460de41bd837d287621141c087752146427485084d309c6211a3bac6d508ad0fe608783f90d921b3c3bb877490c717b44aa483b8bd217ac45447778ae2157c1be865709211dd627286c90d9e15c42af8655003a15b4008837b010e181434d8547129a25544a988a909f218f485f8401847e3a721fcc10f003a004404283f887f7262c27a898487f30dec1fc83fb0abe15b4a2043fb8a8e1b4c4a843f987f218442af856d0c020dec2a386c912a90fe6308855f0ada0dec34685ff0a8e09d445443f787ee1404286897e87ef21c4279886e821f043c49386d11255043e41d887f123a246c20f85710abe0de41bd837d030a34f4276810f12461bdc48583f707f224c41c187c3229a10041fd8775125a1bfc4318523123e195431e906c8dff01e437f47758d9624aa200cd3d09da20ec43f891d1236107c0c283f912620e0c3e0837d06f6043c49186f7121624ac29f929908021b2c496440186f224821fcc6c512550fde41d887f123a246c20f8d3d09da061420083f71076246c087892306f60df403c930710c5043e69e84ed1076061443f891d1236107c1e3810f0bc6100469a83f888031ddc3e38382821f21fc48e891b078e34f4276883b030a107c049837b1a7e0e0c3e087c30ef21eb43ba8401021e228c62f86b7121601ec49883cd1d4e218c11e83511cf934fe00e8011010d34f641d891b003a0044043887f123a0dec691892309e20f1c7528d3580f6228a691c37b06fa138a495c92b107609d44514d218a3e139268cc5c328d9341e19b92949a0b19447d349218cc2489c490487f86f20dec672425f90fe09dc12f883090ff20a4132887e99eb0df426084b722fa25ca272c11709c9234641d88a304b6234230ec61d10d533ce145869b86f6151c4a3461d8d36045c4b28115122205dc0828ced12ce33cc48f8843030e1a2c67a8957085218744a34cf586f20dec20a4cf38da61a6c0bb8ced12ce045c4b2837906f633cc2078957214a251a679c69b02ee33b41bc837b19e3105422a4ced90861b5448f827d0da225a2672c09f08291a6e476922d0ae2157c672865d12da13944b2869b067a247c4a386d309fa0a2c4b486cf0bd24f5c85f469b8ae2157c672865d0d36259c36693d720751a6e2b8855f19ca19744b684e512ca0dec279905727ae1a6c82a9367128d1a6e27986870bc64adc34d8f4b10320ad43ac875b0d9e247a672c5710abe15b4361865b0d661b143004cdb85763caa666c2ff235533062849138996f2c6c9284caf95da50e457f4cab83124352654d38d1ebd32864e782771721325e5448277132932061a186c0955b1b0455692b498ff406c7b782ad209931f663e82bb0e2931f663e8ec7054a3ae263ec2a3057a3cca636d43f0a6d31ae2c58bc898cf10149874c51881249fa16cc2f905b131160c084f51e3d0ee626385a907712b56278850b0a062b52618c50d03024472408c50d1c4e0d0c4084c1da8b6507a608cb65138e09dc5734c059df63b041548ed297ff0ad41569052969b2d3492b4bf3867e26a25e4c5750bba094a50dc26d04e22caa18bca1b138209ac4ef42d785ae0c5a5bbc69f0d4a125a5a3c9dd17922f825a2c55b259d29be0619106925302644944a6182e6094a52fcf770cda3dea52ed3b1217529660c490b301f929369308a6f27de4eba525d2510bed29261a48c72948741648244a3f898612d45a24a37a00a11e48074a359de612047774a27836a1a1250acc1117fe098c65549f389ba12524a4c5dd1291268650b84bd14290f3e1e789f31341286664c84bd192d27ce130825f143126864f98277180925d63be8086833318b40cc49718bb218a24adcaf1172609dc4e84949a682086c034825492530f5420849258d564ae245ac18109ea0e0a404c59f0f351fde2ee935c8fbb0bb460e47d9830a15223cdc0e91ba91e3626e8bf28f17063c8d5472f86620a0c8999287249d000605180008e530bec9604471891211c213fc7290e5e09fa070c02501c11e162028fb28f074c3491e83da880f01ac20383da8edb15942ae85c48e9307448ca804304a51d0e31592a28e7f10141ce44718c66) (q (ReplayFast.packedGroup 6 0x28c48c192dd211e00fc11c86f91eb100fe1bd907304ae01041bc91830ace28c496e908f0baa157c2e28611019607540578e2106fa4204832837105fa3d640fc8f95032a166c01f90910c5615fc88c403f86f2460c0658e21015e075412b80410ace28c496e908f0abe1714308837b20e6175417e8f5903f23e5402790650ae2007c181868d0aa21f7c391803f058e0b2414a8fda860701042b8855f0cad0bf60148302809f010406581d5015e38841bd907304ae157c2b38379200e013c2e281fd0c223d6401482fd14624b7484785d504720c0e2c0912303510bf612b80af1265013e057837904ae013a020c0af04ae0de4020804fa30624ca020c5031eb2032c2df82570ae2007c027900706061a0417e84a521220f3414a85831fb60aa447a827304ce0102027c5031eb2179c819804f1d2a48140a5808a809f388401480cb03aa02bc1bc9065007a0dec83982370146017403f86f10dca013a065ce210abe004406581e90fae3d62065c887015f0de42f68a31230619e43118e33015e1a2c065887b047a40ca345c3790bda157c0578e21002207a43eb93c8815f19e436980ae81970dec83983790bda28c48c186790c4638cc1f68e950df6422c0a8808a815f129433c83790bda460c0ea837b20e628c43118e3307da3a5437d908b06fa420400e8011010a04840a8814d20663bb41b480af200e07f49e485810572032a33cc3790bda460c518825726ea114c367861590fe436a020c1d506f2460c7109065007a07f40fd93c91f2a00a42cd80408bdb007400f80170022095c452883d010e01ec74a45e786d2179636784a48a07157c00886f889a707e40e843cd86fa42041bd907311ce15c400f88f9052a3f6c15482a705064244776881b121a0f34269848f21150f362b8801f0abe004432e8eab01b9098617d829484af0f340ea855f0022095c08791cd0fae3c240eb8df284af51ac1bc83c3079a098412b82791099095e2d18417089e16f4427876b1092095c17a93371415095e087883104ae20b2259c10f11a509861e6827704da09840878894879b1dd41e684b3021e129428182690daa2362281c4b3094a0f3434544b386f20f0c25985c10eea140c13e85e50516423c2f488508bcb1dd41d18379078612cc281827304ce09f41b8837b06fa17b484785e50bce419483990811c420fa401e908b22623d640fc81fd1f2a401c0ca859b1b9e0da439290330e261abc31590908bdb0de41e184b30b82157c2b68600879b1dd41e685038a0609cc4544503821e234c12e88a889e3182c30484d591a621fc4a243cd86f20f0c25985c3079a1dd439988df04d2213a1e6d46b082e0f3440387c92836282c2a184a509da13c41bd837d0d92138c4c243cd8eea0de41e185a328d6105c26a86bd0cc250ec1e689630fde22ba1e6c4d52876198435a877506f20f0c2d1946b082e0df4281867b0c7646bc24880c709da150c3e092850f5a17a44bd85210a5a25bc4368109079a0fb409445038cc650ec33088ff0a0644d42524503a876198417888ee89ab0de41e185a328d6105c1be86730c761354a0d8a0b0a861294276850309221b244b644d586f20f0c2d1867909aa0b841bd837d22e213aa26ac77510c61f1c3f587c10a720df441d85ed1b52420430a87cf09aa22c241dc3790786168c3ba946b082e187c305883b0e6620c241dc83b0ee9218e1bd9072907709d439988948eeb0de41e184b30b8251ac4268775130e20ec46d810f04e222fa41dc2490daa436a3bac54108aa21fc46d825b117d1dae33087748e67043c13e8273105912ce1bc83c328d61ccc3b5830f0d9e1294259888305c62202259c37907860c3ca3584b317f6115443f91cc8ed751ac1bc83c30e6616f444886d3094a0bc444047338b46105c1bc837d0e66113c2de888d105222440c287d919721f14445880324f63d6c4414733861e223c36784a504fa20a2259c0e905fe475201fc59b007d129608788d0893b1f4424e84a50ed61362211c37906f6113420643fb85f20d8c189836e87ef0fdc1fd887687f322244b485a712d504b628e8d22821f043c1fc812d09661b4c44d84230e6623d413a88988e6715c4163801f052a1ccc36486cf118a2304003889f0eef0d3486f47338abe004437c873310fe00742b6883b1d56087c22a8601010e1dda41dc733084621fc2af856d0bfe0074008837b08aa021c7b6827512a11cce21185710abe007400885290a56197414580870e6620ec4b6894712d217ac03d8e9a90771ccc145883b131e254432185ef213520ee451883b10c5228e1be94728e670a2c1be88c5117e22b441d94728e2b1ccc38a489b8da60b1c00b856711360744429855f00221f5c367830f1679226e18084230da621cc43f88690856216c276889b0d9221da44dc6d510e20df40c786cf06de21d419182e7282e12f48be886c896704b408784b307f11dde1bd8f6d1bca253c8a889508967157c00e856d00221b243bb88a3115605441a6821f0df212cc44d48ab8abe004437c889b05f215c42af890711c60d1c36783010cae2414441863f034a3d3a44dc2f91135228e2af856d0da617fc2af80110df215c400f801d0ada462c0a8834d043e0a5c878836311351dde2af801106f20df442e885b24f60bdc369886d0fae214c43988770abe15b41bc837d10ae17fc0d285eb1eca) (ReplayFast.packedGroup 6 0x14c21dec6cf094a0de4047895902460ffc4b78109188a105c21383bd0b7a25da1ffc18106f60df437b8913020e3c7c20d894a82470df423d903080ff50ec276837b06fa01fc091897312de060437b8521122625ec1f3c689251a0cdc3a58745018e203c8d7863b0d31048e03f804107ce048c1fec37d07fa126c74943fd86f23a32091c37906f60df4133812307f341c424d905e824b0de41bd837d1ec6126c7b34123824a0de4091849b07f2123c77443f9893611d41bc8f5120da0aec120802d0e85048e23a837906fa0fe424790630246060429e84a109460ffc1a4834b00ba0df47ab8da5211200b4348863525461c5c2aa875d07fa0dd21ffc37d1eae422415d802d0b06192c31a43f9824a0df4775426786f20df413343e786f20dec1be897f0dee148448a898b066e099e818849b205501fea1d804100fe26244b986cf094a0ffc133884900f2253a03fc4d709a250ec2cd807f05fb2564047c84510fe099446b407f8082134426b859b0bda01fc047826705fa210403c894485fb21fc418807911a5023e19d82fc80ff099403f833b106501fe03f808f03020424276837906f60f9c78f8417081e21021f3c4d10242031c9a591ae84cf0de41be8e7b09363a0203fc60f07f212ec1af8181021214ec12c82670e221b648a687c126a24d6445a805d00560f9c03f8f0d0889183e1bc837d093e128c82045ed92c221fc5fb884e8b37048425286c90a69136e1a1818102123c7c1c180c70f8646bc3f8863b0e65135e2688121287601042768535012a26244b9894f0bca0f1c1fc83ff8ae2157c2b68567067e22ca1fcc37906f60df481e849b20890256084837906fa060404a894b12a612ec32886cf1266125425280c711d20cec1eb8f1e812b0604084841b07f2129418786cf012a25e21fcc41b078e060408483830f821eb41fc877905810fe60c0837d12f2194424a80c71e3e0cec378430f821e129436788de8583136c26b86b709360ffa04ac3c706ca203430780950ef61b843d7849f09ad05ae36a84a4809f0f1c40f4041a876166c2f68571003e157c027804112c605ac4b586a90cba0b0414a82ff0d790b0637286fb057e1dd20b5c5ed009e258c33484bd12ce05ac35493d682d71b442af85710cb6007c1be8775052a1d3418783f90fd6126c85a404f8ae2157c027866902d646bc357865682d7013c2cd848f029e05ac43684bd10e2149c368886710ee0a2c439863f28b905ae2cd848f009e05ac89a836d0ae2007c14a82c10cde3f02160c571003e0a547e5877505ce23fa0b5c0c7064613b425282f102fe0dac3aa87570e6e1c2c0b588150d521c944c2404f8b360c8c276837b06fa1c4c170804f018e053c33c84a505820bfc43a94590eae1c2c8e2881512321bdc4c142c1829e19e425280c705c20c8c2768571002e159c32f87ef060e07443a0888b10da1dac384873710320b023b5c37b06fa471440a89130dee25ba3a0c0170ace074437d8741249e20644414741802e159c0e884a5064613b43a0870b0d521dac40a8853103307a40eb8dea902b05fc084812a8fdf0c8c4bc8875120a1bec0bf924f0e821c2c097812b046e242a33cc571002e159c1b3830105f20c14087889103a2197c482897911be1bec0dc81e91bd5013e38982e10ae2157c8d786af0cae013c8f58679060a1dae19184a50e4a25bc4c28901249e1ce43a8875b276a25fc294886e8cf3166c38991af0c761abc2b8855f0cae013c8f582e106460c14252876b0f8e19e44bd47c789da4cbc399881510321cf43ac924f276a25cc294886c8ed713b4483932f0e66240c40c85290eb24ed442e47338d0e1a62392c37b06fa1bdc2918356809f46bc2b8855f0d5e195c00f804e8e27166c2b8801f06f60df43998713052e1bdc39289790d861b3429a47258ed6118c39287c706f23ffc1598ee88e4b0df424d87251eae0df41598eea8ed70df43b587eb093642223f5c37920d91dae1bc876b0f8e0ad47ff47c786f23d423b5c37d09361c9415a8f568e4b0df480247138b360de41be876b0e4a1bec2478775056a1c4a3bac37906fa3f8c24d8fde8ed7166c4bc91eb11fe17941718fc08e67166c19184ed0ae2157c0a781490a52148c29691af0cae18ec399872512f625cc4b78ccd0d0e23fc34c880f0e8a44cc489834d094a0b8c99747338ae2007c66682948e4b0de41be86e50df60acc389cfc309363f1237dc37906fa3ca424d8f248dcb0de41be8ed109363b322cdc59b029e1b94378d43b11dd1b961918571003e0074008837b06fa19e442d8295052e460437b88f10dca12fc25d86650d9a23ca372c0c711ce1b9408491d528d623cc20b8c448dcb0de417f82fb0786199418784bd0da223ca33cc37906fa3f6424d8fd68b3719e42f6859a8d7b0dec1be80e901fa05bc0c881890d1713ac29946798ae2007c2af86af08c6195c33c829505fe03fa33cc37d287623bc33c849b1fb119e61bc8fd68bdb11d400f801106fa17b49bf87f88bdb11d42b8855f267d179e1228f488b3746bc4764551848a39c2231c48f00810f3608a831886e314f429d84628607035c24942fd91d621fc46442c985760ae477d425799022ab20cad08f20e60fb474a40cb8ae2157c3668656815f0cec36484a4809f0bfc14a4041803e00449bf403f84ae02bc499804104ae157c2b3801106f2))) (q (q (ReplayFast.packedGroup 6 0x21aa092c07f093201042b8855f06fa0ffc0b5840d078e04942078445126e2194363814f08c719743fc444586f20dec25b838110d6053c77a82a711d9103e23a8267097e0bf636682fc881b21bc294859a87ff0de403c83ff078e24ec1c08e8c86bf0d7c1b284b287ff0de41bd837d1d3e126c751432992a626441bd828b131a3db42f48449077a0f1c4b0407fa87601fa17ec96b0a5221d2133c9370a52219203fc07f04ce25ca14fc37d081e39e4749846308f638f2133c6d112ee128c42241a78892103203fc07f12c604a626184c112f224e42f28095a8da16f42e1897704f2222a03fc5710abe01fc1918095025225e40d3826710da053c1f3426792e60dec1be88370dee244c4a581070c2e21120d3c97b064613b4294851b10da252c4b78687021221140be8079034e18fc477412980fe02544bd832309da04a44b985290a3621b44a5896f0a6204244ac83c7103e1ecc3869293108904a6020807f012a1b3c252818712f60c8c140837d11de1c944b781290c760a7c15584952536053c3ab886d0e164d62094c96f12f64cbc8f582e311fd025619184ed06f60df435786b10a5a149c290849510da25cc4b7894b018e06040848e3f1e3d01fe03f812912f501fe04a807f10da1a344bc85710abe23bc32b83490c7e40ea094c07f10da149c4b981291295025603f886d008213b433486cf094a099c4bd85270a4225cc4b7809505f9099e14088ef04ce47ac47f426786860dec1be828305c6244c9da86f70eae1d4c4b7870b0fe21a1c40a82ab0d3101fe02084ed07fe14a4291897b12e6252c4b7807f11de17941bd833d011e256420d83c7182a0a747a2407f8ae2157c31a40418ae2157c020943b00fe099c43683ff088a18d422283ff06fa0ca406b8494865325ec247863b11de148c4b781890d9e333425288ff067a0ca2222c3ff088a18544bd86cf094a0cf4477461592c625ec2b8855f06fa25e432a84c312e61b442f6c9770516252c2f49472888b258c1ff897b0ae2157c22289790caa18f481d44458d9e12944a585ed088a34844b783c712b221fc21190ce8bdb0dec816444587fe0dec1be93070a5d0ffe1bd852d0d8e2d6c4b18973129625bc26189790d9e12941ff808f12b20f1c81643ff8ae21b1c4b984c312f21b3c2528189003e007400888ef064a244c755829523020bfc080426780fe50ec020816b04ce11141ff88670a5a25521ffc07f008250ec0b582670bda0ffc4388123097a21d21ffc04100fe50ec0b58267088a17b434684750c86254c1ff88e88bdb111443384ed0312148c06b894d235e054c343863b022a1a64487925b101d11164a784b5128d0ff64c584b512d9099e020943b00fe05ac1bd837d04ce11141fe8475096a12e4297898913161bdc367861512290ff6222804100fe50ec0b5826707fa190c325896d0bda25aa325c041287601fc0b5826707fa11142b8855f0c6a1114020807f287605ac13383fd07fe23dc06b81890d9e054c2528115065623921ffc571003e0ffc14a80d7031233321ffc6fb07fe0aec24787748c8715c42af8669097a259c31ac0d707cd185619584a4888b010403f943b02d6099c1fe852d088a12e425e8966888b0dec020807f287605ac13383fd16b614b4276844519ea12d449e898912fe117436784d70c6a0f1c30a895c8c6b0dec1be907089af0de4160444586f225ac4b38965097624dc36780cd058316f41e140cd894a061c4b480cd08661f043bc87ad088a135c4ab91f10581135e43f89ec888b0f1c4ab887f11aa09a442143fd90e212f443a86cf094a216c19c885682d71b1c0b583fd12da12e4366899087fb05ac1bd8445097212fc43589371a421b444b2894705163db41fe844909ad183e36784a5128e128406588e9067a40ea250c64311d111160b585710abe1b344b58655088a4d3425045ed8d9e129419e88ec8aab0a2c1be84b70aaa24fa2cdc965096e24ea2aac5e9019651ca26bc37d078e255c4af845d0bd2421a1fec37b06fa0ef42f48df720e10ef61bc837b06fa0ef20b5c5290a4e146c0b5886e877b429c24d909e82d721dc343886704ce14f41bd812310ea12fc33088650da221cc14585e91eda38fc224882510d2024c30483c723ca36d43bf41238d9e129419e885a80ff01fc1de812280ff01fc091816b07fa23a403c883282d70cec0b5407f80fe048c25e84d707fa01e442444d7897a253a1f3c657235d048e03f943b0082048c4b984c312c6252c4b98181024213b41bd837d025225ec29a86f707ce244a094c8450a4225bc08484ed06f6185c03c84350252031c8d786ab11de0ae4654412382461b1c4bd412382462112251c26904fa043c46b412389ae252c03c8e7880ff50ec020837b00fe128c4bc812312c6149c28d894b12f625bc26b853112b20f1c73e8079108914c643f842311ae2114134897689af0d2447741238242048c26b85e4824711d400f80110246037477044d7867623ba251c07f077a1b54252833b067e2262250c37d211111161bc8479093641b2207c37d1d2611e474e43ff8dca0ae437d43bd8082099a194c2e30f8d01fea1d804100fe0ef4133812106f60df4207896b0d9e129419483ff1221103e090837b06fa12d44c486cf094a0ca41ff8914877b0484276837b06fa258c4bc897319ea24e436784a5077a0ca448983ff8dee) (ReplayFast.packedGroup 6 0x32c04584b5097624dc68c88890d96210c13d896881970074682407580ea022c25a801d06f60df424884e312c901d604584b5003a01d4691865112c901d631d801d0ae2157c1bd837d0cba124c06384e30302022c25d893b130a23c4065914f1e5e01d42f1812d1299022e00b801d06f60df4436808b12c61244249863b018e23bc047897303020334328897b0a1a0d24900896f0dee244c99d874b23d60a0c47f40cd802e21b40458963011e25cc0c0837d003a124c47780c71282348c4b7810909ea032c78f8345115d032e1bc83d6811f0df400e84910ae2157c36686c70cad022e00b886d003a15c42af837b06fa11d409489730daa129436686c702fe25e4271897b0caa25bc1a185130c7a37d4900404181ba00741be8eef08f6420a00bc0170082022c00e86cd011e0bf468c856712e613944b7896309de032c0e888ff1116157c00888ef0fae0b940668305094a378c2de827912ed033600e900881970bfc872408f803a1b3404584e5024215c400f855f0ada032c066861d011e052c8f5869b052e1b2c1a885fe819b00742af801106fa12d425b897f11e624f422e8d19111a1f5c06682ff17f6473408782ef21d24072066c88d003a005c2b3837d03a203347b88f9b03b638c2066c37d23423e4c0ed8e1e81970074366818909ca0df4666808f096a25fc22e8eeb0906420a047c01d0d9a022c0908571003e005c2af85670022259c30e88fd097624dc68c81d11112023c1a88911052e23b43eb88ad0506069437d408f81161b344b384bb126e135c0458947003a13944b286cd12ce0ff427984bb126e3464444855f06f625a414580cd215217a47cf830522d63dfc0ec90248083022c0208329011e024404acced12cd024619485710abe0df425c87f913121b1c32a408f81160ca400e84e50ae2157c1be865b011e12e44c489830d8e26449eb8700811f04844b3861d0d8e1b440a58cf2811700741be8302808315c42af837d061e258c4b986c70da225ec32a85ec803b0074045943b012a1b2c4a0401da876022c04a8ca3011e007425d893f012220f200ec08b287602544a0898702da022c04a898708b2022ca1d809512820c1c49e88f3011e010400e8011129e10bc12f808507021b3c13384a4812b022c0b58041019650ec0478987034e262425c8967003a004404a8084834f34640b6c16d111905ae065943b011e010425a84bd034e25a44c68d1911ea223c00e8011109a254404284350a5a1b3c0b5898e82db1b3c0b641a7a876023c25e8091034e3464367816d1051097e1bc837d2022126c80b41a7811650ec12f808e8197010400e8011010a032c0a6813b028e1b4c0d384a484bf212425e884e834f44f4a3680ff02f217049dd825e8197022ca1d808f06f2032c4b382c10651032e045943b011e0de425a84b905822622045c6d1003a0104008808501161b34a1d808f008215c42af837d029a14a4363865501961fe449b408b86c21b34045943b011e01042b8855f003a00441bc837b06fa0214090814d0a521b1c32a828b0ff225a44b685e9077a0f1c0d3829e86c31b34a1d808f0082007400880850a5234844c184b912c9032e25f92e4811701042b8855f06fa022c0a685290d8e118c4a3408f811e022e0458040811f032c020808f094a25cc1b086cf01290d86367830e811f010403a84ed11de032c4b9808f061e25e404a836110d902562b8855f029a14b41f3408f81960104361897311de13b42b8801f06f60df44bd833d011e25641b288ff23d60a5c37b896f070221b4299809509b6108449c4381829a051c6664365811e256404a82e31272108460a40cb80820df4363808b029a14a406587f912c50d86178837b06fa280c082810909d625ba1afc189234e054a194c4b5097a25aa187c963098625e217ec96319ea24e2133c2e312050106281804082db09e4252407f860e03fa020c07f008204b42af856d0c0a01fc02086a5025905ae8d884a4824b0d0c2f2409184fa09a41874041808201fc4a784bd0976254c499946d0b7a170c4a8888704f620fa020c07f0da21b1c145812d06be1b1c03f86d1051604b44aa8041050220fc4a884f102d6253434380910a7a13b409289470a52219c0be810902da1272092c6c700fe0494368828b025a25540208281107e2544278816b129a1a1c29e84ed08ea12e419484a123d6183c47d83230cce1f4c34c416b812214f41bd837d0dee146c690890f128e219c1b081070d1212e40be895323d6492c47d40918126024426a412d86f20df417e836507da05ac749412580fe049449984bf0d9a254a092c12d00fe049442184b7107904b603f81250da204b402084ed06f6149c28d828b04ce32a21b2c37906f60df41fc42fd86f20df4843849b20d5099e1bd828b1c7e3db429e8281107a21342298851108e12fc43f85e902121a1c42788311b9647ac1b2860b106a199c3e787d10fd2203c3a7861f04ba497c68384d90afa4be2096c825107a14a425b8842824b01fc092812d04ce12fc25b82fc853f255c294886884cf099c49a86c7084615544a1412d80fe0de403c812d02d7126c746412d86fa3a4a092c07f09da0dec1be812509a21bdc28d812d1a4205ac03c8381103624dc4a18337053d0e0603c817d012614f41bc837d096e0e04488896d1d42361c08386ff093e480a0b5c865096e)) (q (ReplayFast.packedGroup 6 0x190e1208eb08c6b301415f82a71fcd18c6a178bb3175612f45d7411982360464010461f8b0a4ae230ec669269a130c28290b88c2f03a40bd431ba7060c6a30ac0eb0021183e1e380f8888b1c542228ebc8c170c4c40940fd81d603f22f6c48b264d16b62bd85ac8bcb4df4099817a8bbf123c95645c78b8e4f345d845c7a79e33da2cdc11d063e0c742fb88b70ded15d658a8b090cca0bac58545338a662cfa2b9c52d092d15c6022839c89b72b7c26d456f868630522b6c4bb1aa915a626184b9189d159e62584bd189115862ae85c68abf12f43324555a68a156c8b541db8aca196a014c0290076076c0294533947e2d22298c213063d134e2cf84d28a07084412945018b3a0e8227ac58305521922278c4bf1aa10fde0c384bd0cc20fda275c50509de2f7a272ca4f0a0a299a271d2db03a1136e26c8acd09e62b1a26cc4f50a1a349226bc4d70a0e51c226bcac709de2b0a26ac56b0aba1802268c585262112ce00492e8894f130c8da44a59d8a0afc76b44a38a123052250c1cf24b1127e04c809d06f5127608e9321063a11740ae86f689370afc7644499887e4e9a105c189238e035c8d341098a0204220cdc19b003e09a400f825d1055066e00f84990336082c0cd882a89331b4c425801f04b622ea231c36101f50116024804488bb01c42ef821c888b3d3c1558f22884702740104421830a381220cc32102f609348f3440f84e226da084c109228e37fc9da440d839e450c7d94167846e028c014816722890ffe2c3848d0c661a0432d43fd891a4ac213fc22504fe08321fdc5690ac2172a1fcc02700a5058e0b1807487ef0bc43a3929a8023004452c43e780222f221f2c01118d50f5e0089252879f004491443c7802242ca1dec011246d0e06008915e86fb0044906437b802249a21bcc011226d0dae008878086cb00443fe4361802243d2076c01101d900860088020866300442ba432b88922fc2194c32904423972194cf17044a391a181c30321d90c9698d8782861f08dc11c8e9a860708dc11c8eb6834b0d0c0d240cd89020332027c4fd009d095e1b3825685fb0c8c63e42d9831e0fea162c41914410b0617c878a819f033c6d1429f8022092400f91ce85170bc460042798a223df212fc3252749076691e8c52801f007c0ec800f04b6096436488388417099445041d99056007c13288270e0622820dcc07d1cad066e00f825904b620e2007c01f04be003c10581d9033e15bc0cd8fa8801f003c12f8279003e0964484419b833e066c12f81d9003e082c11c8f10801f06e40d0819f0632045400741b983b206e412f41d98516097c13c81a1033e0d041a581d9079a2182145c25f003e09e412c892e84bf09e40d0819f058a230c145825f06860c6408a885485170a2c16c83070ae6158444b8657053e0b0216cd45505150b0600f819d033e0b0214fc29f003e066c0ce819f05523c441258f04858b09e445042c19f22092c7d5429f803e06840ce819f1f46092c7c5425f84be2282145c279110a007a13cc703104e007a133c4c32815097e195889c83b3228449783351211007e94b801e82c7058c3d8408b8cce022a00fc893003e233c138882e8373066c0cf81b91c86089478841b9844208dc72b41aba0ae3d2c1548fd2834b1404399401f8342067400f82d91195007e36781b90356007c46685730342066c0cf88dd034a231c14182e71f963efc7d08f2122d23f241168892834b23740dc81ab003e23340d0819b033a0b8418088c710fa0a0c44981a50e6a078c78041b9803e23344638331037106ae0d581b98d9223820d5c6cf11ba18fc463401f8342067c18d81a1033e007c1a788930336067c007856f21e1069e4e089bb097a26f20b6c067225105ae8dd8b38825b05cc0bb852b06a2055a094c43f08662742092ccd718ea337c66a872f18c1043e0878a3082470cf4566410f821e386c1d28e1c821f0eac1d89060819b11e484140cb890211dc84440af866e30ca055c1810a1610d403c80aa812b0f3c4da4091967629ec5919409168101d63338074811f198c1739444811701d40b181aa80eb1174253404182f2105201fc18705e24e9a00fc34d0799007619e82f10eb5005e17a9408802300fca1d801d06fa005c03a808b0d9a21c400884910926032c31d80c711e6262c1a4801f07ee25fc020870b102e1cca020c109025605f4424401f803a348a008c075003a022c3668967002e21c400f80111a4625fc27d8040811701d4045809109720254479808f11d902560458091097201d404a808b0122198403a8017003a15c42af837d0922023c31d865710e22504a3685a30d9212940bf833b05e20f941b5409180ea022c00b801f00222624047896b01ba024203ac08b002e00742b8855f06fa150425a84bd00ea25ac4a088750922124c06386650cae348c4c180af02120de41eb8c4480eb022c25d84b5002e00741be807510ca21ac68c84910926032c429863b018e216c43b8123019a043c2528859239a0c145fd885d05ca06e47c640cd86f60df40c3942305de1d54997873710de0b1437b828110be47ac141885c80eb022c25a8075024a1b3c252833b11ee032c476407580ea00741be8129092218ec24980c7025a042406688510c2e2552096c4f503024802094c075019a060404584bb096a150449b83fd09ae25a43188946819b) (ReplayFast.packedGroup 6 0x8e2ec812d0b1a1be410281c30012088c011823b0dfa0e74988923c847704b42ec835f0f05088e0dd823d04763a6c111812d03f21dd432ed3230c8f183412a4223825a1dd411d82230376008c102865d0c8e48f47d98dbe8cbb197436980230d8a30e23c5c60d04a519763ba812d040a070c11d81bb06be1f1c32e8e6d06d226641a289f886bf1b241af4783804630923bac23b047a06ec74d85d9825a07dc2c6877504a217742ec4775825a16340fb878084db09b43ba905b0cde413a3bac66d0ce2414a391cdcd230638e41d48e2a86bf0dbc3c58a60804704b4011916d03621634380426d9ffa3fe43358ff48047008c136812d03761c042c686f900161c8c937835e8e471e0c12a41bb825a00cc95b934903751b8e0fe83c480471c0c011435f8ef20b5e73c82251f4906ee0dd8223047a3ed2011c26d025a008c2c481fd0e6e096612a817302f248520ddcfa5044e40e2011c1d50046022438041b98bee3db2011c12d04da0e8c2c692b70df2002c011877524de1de416b835f0e1206e412d89e71cf106e601d80510dc61c8c0dd8259049606e44cc41bb932e06ec03e8e868ef3088c11d8e588eeb09b4128812d0c8f16342ee86468e9f1894300465d84e21972380c6ff0dcb08f411d8e9a8b2b1de4138827519350d7e7c482251ca10b5e6fc82251b8509b6096826d05ae1d3c3ba812d06be3c1c0d781b1001600d42ad821f022a31521afc12d23ea0b5e3a78775025a07dc8c587af1e0e165422e87090a8e0d7c90d8137028615642ad90cd03a6086ca0882d7063916563ba812d03ee1d3c1af812d0eea1ebc0df81f70e021d3c8c581b50dca1b2c4fb85950f851b9638086e50d0a16523e3c00f025a16343c184d507cd1e0e0bb81732646054a3b5c6d313891d3e3b587750e9e1b4c3c18a7c8f1716349484783825a47d43c186c914e11e0e3c1812d036209bc2c786cf169a18fc745823f20b91d3e3b587bf0eea1e2c362874f0dfd1e2e09691f50ed704b40fb928f0eea1ebc3c593930d8a1dac37f478b825a07dc94787750f5e06fc09681f70e021e2c37286cb13ee1f0e73c823f0146385a372c701025a1b9411f8e17014627dc3d8ca2700fd1b963d986e50f611e2e3c586cb0b2a1ece0da80fe8b2b08ec11e85951d6e0ac4332478b8f1606d42ca87b18d0a29323d7c12d03ee4c8c07f478b86d201fc4fb865d84ea2acc32e476b8ed609c412d8c0906962a7a3b5c78b0ed5165611e823b0b291c06380823d047639d2372c6e51d0d1dd6096916d025a00cc0fb877522d615642ad855d268a021c975801300c60c7c91281d28eeb04b4389c03312e91c26384827104b62ff2380ce6b047e3fea37fd039047e39e2370d1d1078514ae96083c284db07e4881423586c205ea096c235025a3d0a135ca1f04e2320a096c77504d61c4c11a86e10e0249446f3826d0df614ac22880870112188c1288255001200c410087f7081e04b49f892db073909b637f862104d91c360bb817302ad1c0638686250e011c36389870104d61b843be852b8c061164229808701120634295923d013e00c48d290d50fed1c0637f86210dfe09ac11a86e10e2a48f46038f830e011bfe11a8f43046a09ac37f826d0d8a1b4c61c46ff9eaa37741d98f5c84db09ac11a86030d921b1c61293711ea909ae37086ff04aa05cc0bc87130efa4f2c04341a7834e09c41368b27165612f459241a7862e069c13589a08277051c09d817a8dff1c3437f474f8e9e09ac136876a8e1b1c3431083c3078a1c4c370870d0efa021c018808908960e5c8e8478b86822fca386c2351e861c343bac2350ee91e0e1a2826e8e1b1c3437086030d92457410085850f0318042ee82508ef707ec8d9470d8dfe1c4c044870d0dc2003c37d860309aa45743be81c3010e00c43bd824d07ce0f942c284d50c064bac04483c30d8e4afc22a8b5b071a11cc2b9877f8ff2284a3bdd23d04a611540bb81730a56055a3bcca3b04e628423a5c0650e9644a2386c70d0dff08d437f8775847a3d7a3b5c99906962872386c70d0bba45e4300470d846a1c323a7ca77067e0d0453f4713846a1c4c37f47158b0a177438a46ff9e8608d611c82350dfe40e23a5c065010604fc02383788e03309436a90d08dff1c0431086fe881f103c135826d141d1d1e2c594568dff1bfc31287008dff1c0437f8235206e1b142ee860528ea162c36886cb0da640bc706903b01520f145168a0f145228bc50f866b0cda33023a2c1890f291d0e7fe82bf1db5103e2078b208c97192c826474186c232aa38ac59f0bfe1b0c2e247018dfe17747ce87010dfe1fdc37d860322ba135404492eb1d56081c98182008e2302a46e146e18e2208f438a86e11ebd1cde4e285c127251cd60e98fad022a449a392c5590ac625c238ac6e10e2a49c438647158dc21c44389c23b1c891c463708f428e1b3d0c1118f128e13284412c89ea8dc31c0411c8235207208d493886e085a70b4c14a4701846a08dc73c46ff844208d47d246fb8da6503237bc2d125811bc615b8f4e8dcb19b474546e184423e9236cd42704e209644f446bd8f0e171234dd45b010d1a661e7817a851b0a3410b80208d234efc5b08b6505d6199233cd2270c6119761388275185d12b660d89ef097e28aa017c583005e4c92076c0ed0959192e15f8ee28c930afc82942438486))))) (q (q (q (ReplayFast.packedGroup 6 0x4e74021860f801a4e74180812c847f089411f8fba8b23486c09a85591f5913be757866d1d65138e2718e5f1d69138e112823f1f790b06096802309c602240a582c089c7138c0198023278e00349ce812d0112062c2774533808a0e7a277d16b0ab23eb4180820489c704b400686ff27390eb600493c7219905ae0b5853286c7156490d42d78012004c91986f8846f003410092c1046d074600693f10e0208849388dfa825b003497040438a560812006c0430da6010c3648043001a04b43018363058202dc129829f006a00c487840f9a69e0b5a021c12d0c8e094c0bc8173001a09449358249003e008c362835506ba0f1c88882d10635003607c86d30046003409680f904a6094402181d10ab206c404b8179031e0eb4878840fa69e03ea1d6c6c9075903e600687bf0d96003409687bf04a6094402181d10ab206c407c90f10d8a0034096825104a6010c27140f9825a00340118253012e05e40b9934f061203e21d6d2d726a90b6633590ee84df3d0479082ab1d7504b61d68249003e008c0c7812d05b20b04074926b078e1f3a096c3ad0d9e003409686d309de2d340118591081e29c413781b10c7e163c3f44591875a04b4369800d09de392c3678b4d004643bc338836d1da913ce1bd80fa89df008c032934f075a063c0068089069a04e49ae856306da4874279440f869e06bc0d8800b26690eb632386c50046103c074835d06aa0c4c1d68caa881f191c36286cb001a092400f80230c1e04b400686e51636164420781bb89de06ea2c8c00d0b21183e12a817302f2026c1ae83090c1d1b9632386c500461e0c37280e90112062430b8355049a4f52372c02300ca4d3c37286fda3fa0952372c12d001a45b458d87010786103a323c00d0f7d18d609e85468b232c6c1e144ef847e1c8a096c0230d4e04b43698602825b008c1ae812d06aa0c4c006860303121b2c90e84ef00460d541088249003e0d741be92db061213ce0e8864689df185c07483ad849a0b7a055c093015506ee7468e99075a3712006c00d0da6003436281bb04a2094c021809702f205cc124801f00460d741be80fa89cb198c231c2e726391006602863528663dea0ddc00d0da6003436281ba862b0eb4831906d08fa419a135c18508421ad498f41bb80460d740dd8249003e0d541088315031248741be80ff00460d740c481f723f609520ddc00d0da600343628401040e0b84100824d0382070c0068249003e008c191835d06aa084c18a81bb060e1d1437291d708c618a420b86d109ca114420a930d1622148c879833108b61644380863b04d613bc1388c8719161e7c64744ef945228bc2518a0e89cb19643808c6327ba4242231c4e50c4a1b4423144e58c0a162c9dc803688c749dc32c810f18c64f7416290ae88030034369800d0d8a008c100824d001a0d741aa8189062a1e5411ec3c3078a112c8e8422789ca13bc2798a56841737ec1138722801b082c006877504a6088e0bc81730201082e00684010fa61b3c011834d0d9208f437e91910316088c3e38205049a082a11ec58f168a4cf437c420b81fe008c90d9275029e15742a3820b011a466c11e8e9d08c608fca3947e99d3a08fc84d47d38f8e08143e380ff001a10041268023006a1f460c787410f9f1b241ad47c7860210023d7d02714b9118e51982751a1d1006111800d004610043d787c706a2464437e920b08c51f1e3d7802306aa081410887af0802092400f81c106fa03fa3d7c40103120034124801f03ee09540bc809b078e03ea3c5c0332691100600682230802081400682230802008c1a983131e1e0d7445381bf0f5e00d43618a4d0cba1a8c3c547af837e003411184011e1e229c37c858f0d0a29343d7865d85ce0bc432e440183ee09540b98179080200d407d440183ee0c1c12a809b02f205cc526802306a6084478788a70492007c37c83d70b1e03ec1bd80b9142651cc32084008f1740a43c582ab1f9208fc73246fd8dfa45aa3e1c0bd23351ebe81487af047e4e423d7ce710cd639ca3c5ce3b047e3b723c1c31502720d623bcc4850906425a3bac1f704a1003600682068e83092400f8211062a08d2006c3010019176632c823d060504368a8810c8b2b3be411c8ec088c7151c2ca410d886a291a006c223061e176410081c10386088c0118089027200346128741049a1e548eb8700801b008c0a8814b02721df4124801f23ba118c405800d0b2a3c6c27482391fd6284c236810c8bb34eb401142739e7e09cc2ec430f861e4f8a3a0c3a3247a3ecc6eb4701a7e208e439146ff8602081a37ec55b26b90ca636683288dcb092400f824d04221d0211bd3f1230608dc74c83b50752371a22bc94904a10ca691e90d108ae0ca232eca0704ea31722ecc275142d0d7e8a889fe85af4b54727823d847a0b5c52a82751abd0b5e16b82751ac2313216bcc0d13f908f69a6823d14e609d46bf423d8c824d3462b82751409088e01186a70c0506ee124801f01ea03dc1e3817b062a0d4a096c31500da4d02011c223037604b4011916d0dfd088e0dd812d004645b437241bb825a47d4011c02303761c02011c023025a163437c800b24de06ec16b8023025a163437c800b24de06ec3bc40238376088c01186fe847731641738c8e8047008c09681f90bb21972011c12d0bb24c8c3c5812d0b1a008c2ee862512e1) (q (ReplayFast.packedGroup 6 0x4e1218dc3f107c63a3a187c2d51a3e343427d8ac885ab2b5426b42418a1a1a72048c073079e046c1ac40179a26024464a8ac31a22005c68640f9962a03e2024c04901d60e8205ec0b3017a1252117c06d0f2908a67a68229045e090478e42439c92090c74142598ab2159432a42399c1e0e9470941d1a0a2190c7bc41a7a07239e41f6902c81f315d433282f50fb900be81085511e75008e19c8345068e2ada006c0f9034e008c006802f04721b3c3df40f9834e003401785850336008c16a81d10d9e0c043648259252207fc12981c1012e18341bd80f883a30b540d3800d005e16140e881fb0f01074616a81a7005e0034187831b0b86074419481f92646183412741d1801a170c16a923d034e00bc2c2916b08a61b3486881d086370b541879243034e00340118a4d04b2094c04b860d269e229c32e8e5485ab069c006939306020b52187c02f001a069c268430381ae0d72138c5850c09069e0178621001900be011800d034e00bc3df86cf07a209c418d90f105b2063c9ce819b061e0c0c16b817b00d2026c10f837b069e1762181c31b04e243bc0d3802f0f7e1b3c5a6800d1daa19bc36491e106050c3e00681a7005e1efc0c7830f27390c6e00681a7005e1efc9ce80230efa4d3c0c7830f81fe03ec16bc1790be609520d3c6d30d960b5c01789c504e2066c011830f21e243bc36881a7063609340968397026a1d1218dc0eb04aa05cc04b809b01f60df418493d506a50c3e16b802f138a0034011877d269e0c3c2f993f501f50c3e3be934f0df90b6603693c285af09c4011800d005e271418d8ed505ae43bc33783030da2069c07f8dbd03e20ff4883857485af286c18b4271801a00bc881407fa4c60952017c07f061e00bc183827080ff008c017912500fd00be01786d503220b5c0cd800d00460b640fd825502f2025c04d80fb06fa09ce363835c805f0b5c017800d05b207f40fd825502e605e404b809b073a0c045268273005e066c87780fb09860dec509439d85ae003416c81fb04aa025c0bc8173081e008a16cc2d9073a43c41d682d7005e008c0ff824d0d92176407f80d901ae1f421d6c2d9073a3b540178a4d05ae07fc0df865d114d0e7601182d706371df49a780fe85b30b5c00682598b1207e412c42d7805e4e4c180802f2726003416ac27105a707fc105c18f226a45c41054271801a162412d402f84e200bc00680230efa4d3c07f81fb0df900be0178271861e00342dc930b04b7486c07f402f8da600ba11fc5e1066100be0068627005d06ee10581fe805f00342df85c10db21b4413886c50b7207540dd802f25b210b4384402f804627d436c8271098e01949a292a7269e15ac18583130112054432b802e837706ec00642398d4e111a017c401005d089603384148443162490d420b8b3e3eb20e8cf5504423eba0ccc5850d7902b6537910a805f16540cc90bd1ef23f9401780ad0e61066611c8f2b1ef606647ba41bb8b7245aa0ccc0ad0c5a1fcc87d81988087162c5a285fe801b00343628042801b010c36582d500860744314800d00461b4c4e2825b0db208fc102835d06aa04540dd831b0416351c3c28fb3081205ec0a481450a8e1c220ddc1d1001a008c1898555044a06ea11fc00d0086074436989f50da209c412d86d9098e0b54314802305ae082c16981d1047e3a52169c35d06aa04548b581450ab201141ce840925d60b4c0bd42d785aa010c0e886d3001a096c368845d0aaa27d413886d9098e0654384425b80861b4c011825b05ae43941ae42d7801a010c36989c504b6081416b82d500460d740c483550b220c6c6a3911084b70b5c0e882d909c6003402186d30da209c44fa82d50c52105c011832305c20d5418d916f0fd219ac90c825b13f218fc50e42d980861b4c044802305aa00cc04382d725d60514a2d82d3029603fa169c35522d60c6c2ae82d285af010c0e8862905aa1e2c006845d0da61c24225802306ba151c0a782d684b7096c604863f17d90b5e16b839705b2158ca1542d985ae087400583c30df215641d042d580861b2c16c804303a2003436986d1138a09c44fa86d9098e0eb416a90ee875b003402181d10da62714100820705b21b640118dd70dee4e1216ac0230402010c0e88089028a0eb409c8629001a4d149a485630e0231440e982d502f50b6602186cb0086074400680230da62714100820705b20d741aa8115078243c418d917b25d64c0a1e0c02300860744369800d138a18a422583c1061d0b6616c804303a218a422590f1001a008c36989c5040202240a283ad0272307416a852a85b3003402181d10da627144fa86290896008c1e08e4b05b20c0a1e0c201268a02243c18563028a43343078fac83a300340e889c50da6010a11bc0450741074602186d303a10896960910b23ad074600682370b1a1be4005926f03a2010c1e086d90e121b44312827128ee10b41128e908783010c190c625078908de00683210db2081c0e882fb046d0c86006820704021ca41e141d180861b1495b8201040e0034938804300460d741aa814502720eb41e086d903a21bdc19043c1a56e080410383c108964b6c39a860f85aa30721e0d27106361bdc1e04271a37e09c488b42c1992230a431f8c8e825b1b141ae4043825a44d409686c9001a4e7416086030c1e081496081bb0086503c9f04043801a) (ReplayFast.packedGroup 6 0x2bb457e827d1355072636581938326187411182531389064e0c9861d22b9064e07f822303ce020c0c9828b2386188c2ce922703910a2e0c980ff0446020c30e91090b46079c2de90e50abe2cd48778aff15da2bdc53a866105162b9a2afc1e71cb649640068afb15fe2bbc4d584c71b921e142af45bd81fe088c041861d0cf216f20c9c621032603fc111808303ce176422585f7001a2bec57f8af715e212f40ca45d983ce072600681c88b7b187407f91090b46079c2de863715f62bfc5768ae915ee26ac20b81830bb1020e0cf803100ca0d84041463783ce16f40e4cafb15fe2bdc4d584bd1b91064e2db861d044619e472d8193221602b488386371032072233cc0eb09622c6c406461d831e1b4c11191350202039c8dc825515c917fe1dd8cf08bb30bac65c455f832a2bc2206cb010c3a2bd20f3c1e7081a1546367915c881b1b2c0f343fb8b3a14ca0f3c0ff03ce1c8a16dc551191e0bcc61441e783ce173431380ff03ce44240ef859f0f3604040b9855f07f6176416d80b7001a18c4223867903260364206804b0f02094a2ecc1e701fe44240ef859f23861e6c080818f0312157c58d91b9021e19e48938b431da9079e0f3872301fd079e07f910903ce157a2c8c5510bb22d920f3c5ff0b2217fc8ae81e70fde012c3728623077d1b963f781e70bfe1b940e389c48dcb079c9c487ef0b3e1e6c0808189224e03fc88485ff0e9216f427185f721ba1cea2dec0f91da9079e2ff81e70b2316f48ae41e783ce17fc8ae41e78c4245c43f7859f0f3604040b980ff23ee094c3a585b72372062488485ff001a16441dd844b24b217dc37290dd03ce32a22c8c12d0b223db439d47ef81fe44240ef45ff81fe17fc391d32b03e517fe0c7810101ce44d407f91092372077a2b3c5670cc90a2614487228abf157c3f781f10abd1786209809d23ed077e2ff85e103bd0b7672d937305b9207603e807b132513be52f824509dd206e1cf801310350ece83c8e210766423240dd2c9073d1d262cf874885770aec7f9481984260a5a255d107163612aa3f7c1e71bc1072e0c981cb039e03c425847cb97fe3d241588f7a8e871d0c79a43f19e763fd415d902284870fc48014231a74e2e620e8c1d10462090a325cfcf054e3b8a2f3c2bb1ded174e3258f46874b0e943e543f3886e48ba1d2c5d3212a0fcc74b431b86361fbc1d2427984f22b5a118c2470bcd08a611882288247048c6158aa70686310a40bc2a11fb9205623c9030888b0bf422241238246327c1a48aae82470cec091473182ea1cc2408c149027a05ea00fc00d003d203e0a2813902f5098e2ac91de803f007c43c82631175203612a89c48ffb1b34363865887cb193c1f24471801a4b8a1f0c5e91ab90f662b583d887bf125424b83df09ba208a05fd465017702fc05d817a87a711c426e848900320f4c1f047eb93e6125a3dfc7eb0f7d11b626e846c8fdf3a441f5906e8fd7454451d84291a050d7e62393eb06bd1da615282bb1e4d0d2e1e98768867f0d2c19f8c328fd302dc9084787801a1e1a1e8c3d11f391f7636186028faf400473647d3a00e402c1d48ffe8fa332dc93b47cfa47a464467247c7942a2c123dfca391a0210ac693479f977e04a45de478793a22bc413d8bbe8ac315942b0478395a626942148ae08f0301c401047798ab21e1a34bc56b0d2d1dd60e785a103b11cee006895a8e6b2f0c5de8b69151a1c1c5c4473182e2054a146c19f051913461d592ca87cf066c1f343e583360f921e3c189078d0c6e20b831a86b30d645434023804613421acc33906b1136628584d887af4a5c1eb4675806a19d2391c181103917ee04b85028bf317ec2fc819b06611c260c088108e03062458146ff972e2bd413b89d48393442c0e488b68def0ae415d8ede8dcb2f045de84bd177510f621e908e890f121c3bc8a34890f422c84884871dd908fe0cd823e8db3286464e43efa11e41e41f7908a8d7b125424b852308e51a7615d82a51e5919de0f48e2c86370c6c1d24675a67215743eb423b84760b8c653466d87563ffa1f8d00907e239b2070ce072026408473880e1203d197625e8d0c89e313c46ad46558032046c9a1427f96322d2c5878b49000e2c7a125c24b04fd191e9b58ee51e920a9c7e8464398322fd460b8bef000e2fe231ac63f0ce902be0578c2284bf097c524462d959634bc3838c7a8adb1304263856c824b049461a460f97222ecc1788b668c1b19048074555867a2c02207cb910aaa103a295cb790a562d92302cb8f0e7513462689443174517fe2f08ddb03c23c0a2f0c1d703d2079c6f645d985e615445d0459580de0f6a2c8d191286e46a22c4c3ad179915d6a108ba28abf381c0f48f3a8aab2a2c19d8b668597198c39e880305960a9433b44a78c82512c2534447888e15545d784c517c5155626084c31765154617782f50cc914ae1a18a8289a30cf419d8a9c894312842688be309722f52268c4d1096a2f62250cbd109422f321d3c3f31cf108e6295823907620e9c821452b9c22411c1d5903e89f7023431844e3a8f62e841748b8488df43242378f5289af2dcc2af8b6e89a3130c250c4bd1795111e5d48bd1098e2f32207cb9124322eba1f1d1530c690f062508f84875b50649ff43a5a0f645fc74b439d80462a941a08aa886670ccc5524359864e0cfc5514329852a))) (q (q (ReplayFast.packedGroup 6 0x4adc26a86030ae61bc413084708de3062495b8445052e0454352815684c31b1c0c4839704c21bc414a8eab2336079c8f680cd801a0332378c2fb235509862228261055904a63788129086a2772378c9db086e2f82338c60309aa0ac43388eab0d92062437890d702b2044c9a086f784a64e4a378c6a50c0519c606880d526720af4936829f0bba504215ed3390cbe03a465542b18e624762066cb6316de2da45b68b71019a2d82157c18903360a6c1569339016e197c06a81150c2e108c22a810d05750ab615e82ad055e1bc475e42af85620abc76342bd8e861bdc7a082bd1d750aee15d8c7f05620ad47a341f3877610520efc1f32366077a15dcc7f05763ce2337c66f0ce242c2159c18528390ab615982ad056a3b9a187c30f1c45207e1e183c508920e82324c03526f902ee05d82908593192416494351d8113fea2f84fe903b130c25c8d168c933b943248f488f5f310425e8c3e8187030c3d74819821a174a3d7c423082115ee9b887ae89d34c9c08b84e889f3127c2094227844e13e2076c0b901d9058e0b18f610af63d7240bc06d0cd920561b686d68d831b049604473936226cc00389c28037124400d8472901b47bc04d809f073513fe69584ff1af11efe3df8a6a83af07840eb8dde8037006c24b47ef93e2306c26189ec8c97192c15c82a11d9d1f2e71480a31d391efe4d38a730e0e283227cca5114da13e453147af8f96434c21b843314511dd640a903a89e70644279469da06640ec33590368cbb48f49868ce485ab344432e8d0883db1a5c96b81ed082907663ba81d9284909e616a869d04f11ca6394820089d313a499346c1a47a3ecc12843f383ee456a086c7bf021a0fca0a9c3e702ee05cc0a9441d878a10241e143b3853e094a1d7c06b261d0a8e1d983af05460ed470e42a3875e41f212fcf4325f6058c3d7425785463afa057c0af0d82095c12f40af84ae02bc36043f387e6291420e8a468847026421147cba6e2436466547af83521c5c81b8f8f21823832213c42713391e969508308896f131425b8d6c8ed3050c07d43b18ed2412a1d7c3b1075e38920a1c143026e05ea3c0c3c521860efa152c6e5054a047a372c7812069160e7a18fcd055240ea27bd22124b9058e2c1857d2131033627b81628197032c066447da10a11f484c430f9c3e11f471440cb81961b940659090854b0a9424088171ec109e616a8279061d1e0681984812075033684580cd212d1a7618784f70a222b72278c65f052a039407d41ab89e2318a08fc69d03550306060811e8ed31da47f0469d8d3a3e041508fe88ed71dac152c781054a336a3c0cfe705423dea3b5d0531fa20aa47a447498f06268c2158ad089e315b427846e588fa42022f3cf4b1d7a049c72145d38ba6179c7b782bd1d7d16462c88cae8d3704fc34d45998b321b9417882e318d116ae101802e8b331b9462d82e719590fc601d859907e103e607c85aa8e47276c03c8a968e23028c5944673a73219ca372c665185a0bac61046799c1a028c73c4571808a05ec2b88099004119b6022817b00d2008207cd40301f1029e73f80a70e2118de00693e881f307fc07c423b847618dc332464f885a10c44ed4637983e0bac614461d96d22f041788b928bb3516c894439987320e6c2b192fc8b7b3a546e283b51d3116ae102802e8aab155458e4569801a2d522aacb171662058c599440d881a2b9c2aa8aec8acf102c2974551903a29e403b89b8844b018411244ef9c42028c74a440d881a2cb419c8b1289c72a2403c89cc88532ef45db842913a110361a3834116150fc68cc85aa869f193c3298330810b516c04242dda01a40241fa8e6c814301ac05042db946e401a145c66d1c0509fe16d8b21161a0bc459b41e78cca15a42b341938d56180a017c193005e074636a915c8393138c71b41938da200ba07cc02f0daa45c411181910202185c07391b910190386070807d00f6267a070cac300ee28ca052cfb305b900fe2278602805f079c070802f001a1b2c145402f83ce003457f80e115da2bec4d5803f14ea072400681e7135600fc0c9832314ea2bfc0708aed15f600bc07f80c722e22b9c1ae835305e21ac43ad87570e164d6457c84e921921e942328af7097a381c90c80a51ce100fe0f3800d15fe03845768afb044603fc8b890e50e8a035c07c816b15ee2bd45738e070c8202a401f4193801a079c57f80e115da064c53a41c995ea130c28393fd15cd064e573833b05e23fba070c6c90da6180c017c0e122ba0d3c36480ff2656035c11191710e8a43940c981e70392052c0a7834d0d9e19640b5827f005e103457f402f805e154459f850516a107261a786c901fe4cac06b822322e21d140f386cf0cb205ac0e48ae70f960fc20e4cf15039207421a7c34f0d9e16f2231c3b51c350d3e2de85d901c2079c89a914b001a2bec57f8afd14ea2ba457b89ab097a015c21f87c50e7a118c580834f15ce2bac173918888c7198c0c0846315cd00be01784ef0f5d176694785bd81c245720e4c223010603fa070c5bd03261b2c36981c90446079c07f917121ca06243a280d7020205ac07c880d0f36168407045bd8d8a064c31484170da6079c07f80c7001a2bec4d58a7515da2bc45808079068651822afc18f0779154685b8f75048a3ab20e4c0ff0446020c129876a832707242a881928517) (ReplayFast.packedGroup 6 0x644022844d032247741cd4393992e29d218ad40708b10c3e187831508f90d665bf8b6917822f0c0038b88865f0cbc1ac8ba486cb0fa48394359976210cc5d7432f865e10b42178be0865f2ef421c8bbe855f511c5cf40bd865e0cec5c340a186b2028405e82ae865b04d487f43038ac24aba177c2dd19850bae755856685cb0b942c484eb1779075e0eb8df085cb0eb42c442df8eda4aba168c1bb040d0b1e19d8b6c854b2ef45b48b7f151a4ea45c9425fa69a4e1c5bc41db83b6141c2828a9c84af321463082eb19b908be2528fed1f0e0a9c77f41db97ca144c54b41c785de0b945bd41498ab2076a08ec023023904f615192a5021d048e4138ae6823b0a94295411b8c1e103a060c4df0b2902f65c3832f1511028619682ae810b475c101406d8c963c9c12b8f4680931b14369806d0606012203fc4070b2a1e52036c06d02d601fca2886cb00921fa4369830905a203641eb89c480db012403f816b078a1b2c0cd86d3077e034c06c80f728a20c242d887a5039e071c1b283b306f601b49dd407f8092066c227844b01ae03d407b80d901a601fc04286d301420bec0ae8291052a12442b2856b0aba166c29a40a1889e1b2c18482c705a2028429a84911026458492c83950042046c336831e8143189c1e180a1023a19b499040a18cea097a03fc049017a17041e183070da601fc24880d301b203dc07a80d70896113c20b816b033602140508465072a13640109035024602bc97f8546814305ac2e083c3093e0f5c050840b063a136408d83db0a8e048c81a40a1814202bc2a390330e1e18b441240a18182028205ec6d300fe124402480d301b203dc07a819b0d960c2431383c305be0f041ca8469076608bc010407f8092034c06c80f501ae112c2278417091614d420586d300fe0c1c17d85c109da031c1708c6d093e0f5c05e40a1a202011405040bd815e190a03fc0f50da645f436583090c4e0b7a024c16b017a1b2ca2886c500fe1b4c184925919660e4c3688049092d01fe0b580bd093a1b4c18480e9092a125c31485b1138a11141ae8355027a05242919161083201fa222c1b1088a458440988b704264c82222c445001a304224ec5b7078902f63628497089e127429a8627089602f224ec497092a1b4c22784170fd61194291849d0c4e08f437e449d82d602244e282fb06ba1274057800d034e1cd216fc23d05bd02f60c4839723fa08dc05e85650d791c3e3d78664874f0e9c81c43db89c20f6a12fcb3d001a4e3c12f46fb801a2d7a190c6ab105505ae0b586fb0642170c1e2433f86024e4a190c321067e1a7c02146e18b161e02287c70f27250e760df9250867f143c3538606854b0cfc1ce416b82d61a7c287416b82d60c1c37d416b8a1e0c8437d816b05f60c0437093231056284c13080cb02ba1a9c15246e18a1e0c8441586fb060205ac2438a128c0f0c84066416b8a1e1b1c190850f105605ac24b449f83f61b820b5d3230df6066c22a816b093e181a287c60306431bec2e083208093012489e8c6c875b0eb42878be4905b00345a9469b811200c434d46fb8df61b0c41647dd8d961f72416c82d0c051e0626a865a8df71bec3c0882d8c420f1437dc6fb0c4a4572415c6b1019920a69e98bce904f2bac5808ae9000e2bfa412cc991472099460748238a7214f429f8d3a903305e4008462d8c5a12f463c8ac50e0e34723dfc50d0a1628f236cc9a3133614244d444fd8b420f0a26dc23d0401136626c84db15922b8c27e8adc8d3b08f407c4643903240cc34e86d9182a190c51c469d815e1a743df8823182a2ad465f807928c1208e65d864384ca190a40cc69d0cc9205e70a80a31d09140628083be88fb11f484947839e963f4c14e8ff68bcf1e0c2f38127102d0d2e355834a902f0a9c73347839e960a9c7e9466f8b861a1227fc66f19790ab693982ac89b3136427f45e58bee48821a3c347171d0246009809085970b9c16543e382720f8a2dac0310bc9129e26184a6866316d4198474997464e5c5f4442b968e3bf44ed842b178d109e3c18749087e1e0c21387488f3f095422b817706390f9e96b869707cd0d161e78158865b0d141ac832d15550d1e19c832d068e31ca3a1c00d150209a454c46f18de20d1419d8b9c8de32a5c19c8ab08ce32acc5cf4607a27617fa2b9cb930c0e2efa20eca8915320f4613e8994866701e44ea412982521e7a13cc9db17c209f45ce40cd8c061b248ae86030d920334130416b8402034c06c80f501ee066c1e191d3078a1ca41bd8455102e48f2066c6030d92180c363816b066603342c281fb2622047e1289392819b13540b582fb0cbe03d407b9323019a180c0cd8201078a0f0c8e984550e52107491e817b0d4a01b408f837b2682483c13c4333a646135414d93390cbe081c2c29311063e05d49d19392846f45dc1e191dd046d05ae33884710c061b2433891f5055a15cc18480e90b5e0ab422282d105920f441998cb3167a05aa338c77909aa47f407f83010ce216341f393928ce303fc180826101fe0c048638573088a05743bf457396ee180a199c45510310abe1ac8c2306662d92130c00d14a5079e525845c819b13543018671256e098401893ed26922d6c93686c701ae468c8be8133027e00c404380610c2e035c15781e701990abe06b8031010e018409f82af01ea1792130c67125d6)) (q (ReplayFast.packedGroup 6 0xc7e3d983d0851b0a3418f449d86ba01a41aa443ba2ba4b149c9435984ee2782152d0dd02bf0d6433686d1001a2f045de864b001a057c5b4849d16fe198c21d89d1054a2e4c0c182e10ade4c7c1fb8093177220045dd443b8bc600344e8815f082e18a43688bbd087605ac5d245e3801a274424e8b7f02be0b842f185a30b8216fc5d28615178119b60af83070bc512762f182fb02bd0a962f1830102bf178c24e82a503fe06fc1ac82070b8216fc2d186d3001a27445d28b7f1782057c30ac66318061b445de457383121a62152c5e306b25004369849d001a08140df8573082e0a94161815f16fe2f0430a864b8d8a2f0a30ac00d13a20d643698b9303061b445de93e50ade2ee49048092854b0d643658573082e178c24e8359280208140df81c10da6066c006815f17822e943e9880d0da218545de84c7054915ce2f1849d06b2500410281bf0c524adc1ac86cb0da600344e8815f03790d661ac85728c6b06441b54573801a15ca1acc5e30d921c0c36a86cf093a0bdc0068359069a2f045df8129177a2dfc5e18b6901263cf433182e7242618648db863486b3178c36486cf093a0bdc00683588bc71e1c369873a8adf14342b7449d8ad21b4c006849c8a57178c9fc445da35214ac22e4399880a0e62324c6af06b9078632481f503c23e5a324ce2503c637ba123c24722c9190e81985e1a0560eac70645ada4ee1782199c00d223d038607083330125000600086e702d100ee01d83f90cd616b21fcc3b507f116b63ed81e50b5918b620291488c1307f491540a981522772270cc85165e09dc51141118222138435c90e082d300940b445a1801a328457741ad8b021e5c3c787210fea16840d64341829a0d022d0c5ef28f116260908088886f16142c442c38b8610da159c3670c6d026604c8b0683db061c1594091801602420efc1d503bd07662d081d883430b0c0f6419f833e19b2061c1a1018510de18387b0883f10dc20f8cd28c0b1a1c38c4345801e06241a245e5860e1a122a8c551012649f44d543318b760cc2222c4452621177e7ce82068b63003437f452ba4a2168493b4435807a0eac0f4442985e22dd214ec29d1fb90c6612988050a56074a187c031010d05be3c5816e857b284c1878c2482df02240da814b029a04fc099921b0aba08848b6869b25d605e406b80f5057a185c075868502de114c3818b8b0b323fba0b7c16f0631106e4f889ef097a306a1a0d2e70bbd05be0b78177022a1922193cd131a1631dc632872f1a110c161a38305064d0cd60c4917702ad0c9e6198b79064e309a182c68d0c0a0cd41a08c2280d301a410180fe842f10a410b89db0836274a10bc41f086a2f1a101c305060e06ee365915c80d3034406a8069060e0c1407a8cab053e2712034c06924da062408a80d50bb216c406b819b0446439404685cd08de0d340a58091040606ec91e83d90ca9080e342917b0ca901a60c4811501aa17642d880d700ca01a410882172446185c017835103761a1410186131f5906ee0179403037517660cd83bc8b6343942d845cd822a13dc18c45b1829e035c06a80d1022a06240cd85cd084643541b0831d029e13dc03885b08b9b053c2f290df0b631b0c0ae86cd2611166e70582a91bf9162622283c4874f0e9c817456d8ff2125466e426984d22ec22b3ca23198610d466c454f8d8e18c229ac00d0c6e1bec2638aa08a5716cc10341e9801a07a489843378d5a010a085c4dd2619020602d872b0de61f8c8c38081066e042a28ac0f701ea1762280c729040d13ae0068e0889b338a484c83b5212112de36486c522b9129636987a4813b02741be41f383e6104224fca330876343224ecb59177e09a44e8447da6ba11f2248c53d0a76345223ec2d902a90cce1998bb888a711d48cd80ca888b1894222816b062911162c6858507a110e628a850b17c910ce08e826c883b44d458d4403823a4b4a1e8c207005d080e0da867d04050bfe07a873083b71b2c9c941318a9e1b442294093812626540988a8903b61b2c54d86c5153a04c454483d108fa1b4454b840305fe305454992071529100e098811c87a31b44222413182620f4418086d5152e10cc17f914b15250f463698a7c85ff12f417f41db84fa2a62049c1db1522024c54b86d508390e4e0da820683b72a4404986d1152d024e2a08445132a06142a082ff098612d42608a9b15262a2c91380eb10420dfc54780930d86076c20186090d962a6217fc2ff150a127454e8995030a0e4c54486cf09222a6a1c9c995030a12742a487cd0eb20f4454c8a9d0d96127c54d42ff932a10e454484a515360bfc1c9826524822a02252c439151226540c2849d153a15243e68759093f0074541443987a210e224ec3d10d8a2a621e8c611083a1b241e88a9b132a06142a487cd0eb2184454e849d150a2a0c00e8a89093e0bdc53e449f932a18443a1449d953a0f4454d8995030a12462728a8287a31b3c1e88a8888fb0bc454144698cde00ba222ca97086710cc54644398da62a62219c435132910be2ed867e883314041e241978bae065a205c40b2115103e83f906f07d241ea042d2a50109102ea09908e81b7036c24943db8b3a0eec39f43c18d06189c2e643ad8b7e1704126c00d285906ae0d58c630ada12da10fc24d0e9508760cf8361043e087414f8caa872700341c94395a2ee) (ReplayFast.packedGroup 6 0x101c05c82471b4208cc913846c848f11d429f85d507da0c343ae87df0826362c9c082471b35104e18687730e4215fc12287e0880f36ac2428d8887bf14fc29e8a0887bb0fb46d043d99b6612046d543cd84b236c21cfc53f0a7a14e41d5948c87370fd428b43798a7a14e426541dd84b236c40ee81e1074614fc29e8d9f1b5e3604012803d070a1d94376872106f236046d5802f03aa13421bcd30b228a362a0f0c3bb1b5d07766d98dab06f236040f0848508f212046c48da71b5a08cc0128da10a7e0772119c40507ba0f64a4d41e186f236cc6d5866b074614fc29d853d0a7213243d0875d0f1e0c34a4c8da11b4e101495f81e11b1e0fd41198dad09ba2f121bccdb31b3e36ac33583a30a7a14e49444369848a447a0f0c53d0a720da4225844903c2345c2328d0c86d314fc29d853d19fa33fc2328cfa86cb14fc29c82350896113c680807b14890ca62ed874e85df363c02f8da085830eac6c042bd9b02028c36889da856714fc29d8539178a11345ed416980ba0f2c377816884ff360413ac3b51b5509bea488da684cb48f41144259801a14e412c940717c2276c13e86030d922e7212cc625019d0936202854b08a108d629f8539089e112c5e342298d924e4a0f0c53b0a722f6c53182751ae90776006871083630d9484741af9daa06bc0de83a31c063cdc65a900c835f0eec098d0071cda380c0518f37201a3ffc2c0843481b747f4209409197ca30545d1407580ea1b4436386030312036c06b813101221a6c0d8923903ba1b5473186cd2326056422483050b2a06ba0eec0db0122035406886d102860a7c36a939283a302640a141b181b61b5436880d501a20624048813502f6026614f93928123036c06a80d101ae01d43638189033605d40bc80e901ce03ac07a8361005e02640d8814f02961b5473182d106aa11243a08091065211bc1ec4099a436088404c41b1831201d4368817501d2036c07a802f0daa0b440988469033603541b080e702f2035c3638603036213dc1e6829b060a07440a686e523fd074606d80f50daa1b1c074818900ea1b4430180d7026205e4073819b01aa0d84234802f02ea0b440d884f7079a0c1411486911fdd06c61bc807104220c140d7c1a70be240ea098c0db01ae1ff206dc0db024b1b440e840db80ea036c8ec86d501fe0b5c39b40db80ea476407580e701b6080427e881e81b71b4406d80ff0daa07dc8fe82552725036ea018075035e06c41cb80090133156440f407582be01d436886c70c0606240988e63013210148f986cd0daa151c97584b301b6475c1cf92a50aca04947f5825908a6284a092c69b02de03d42d540db81d61a6c1cb4099831201d409886cd0da21b543639227013247648fe870101ca105411293ed024a0f7c06d863323d2022c612412580ea0264380818923fa476436886c7234a03940749177244e1b3409284e725be1f0c3b681dd0117022c8c141dd8c064f742e3909a824b04c420a86d50d8e4c348a0856b0651026603a9227031204c436686d10daa1b1c0cd80d701a2035432c8423082a026487980cb261a04940bd90e103ba0af2092d227013243cc06b80d50d9a1b1c0cd80e901ea0d842cc8225024a195413782dd25ae4c8c7e382070cba1f1a092c76d0d2e1f4c177409981aa066c0688423082a035c0c493270222026411a40758a3e19b4294812500ea01a4126408b81160eac1d48e248117118c834407583c2049403a83670d8e09940a7808b073609fa045c1e10312022c080427f860a1782132c2c103c1095e8ed91d883c31b340f0812500ea0d9c28f852909da1b1c0c493dd04ae31c4074827f23b21da415980d101aa0a7c25c8c0b04ca289212bc36727ba08ec15984b919d2289461b825719c10ace3328cef145a33e412bc33d030618120f0c07506ce147c29484ed0d8e337c5118cd703061a1c36681e104ae4f749968c3483c30d9c63884e0824b0624294851f0bda13b43638369056603fc8ec82e101d2101c0348307024a15543fc86810c263c640f0440785660da40c485290a3e17b403a86c70cb21fe42b68cdf19aa288c8cf8c3485670da403a818901a2035420380f50ed20a7c159440780ea0d9c29486c721ca1b349ee86590476408a1b4c2c106d2475c1cd80f886d30b040a780750c86101c1b49006880f043c8c1814d0a3e1b1c0c480f519ce1da420383fb832a057a160c08b23b101d636385290a3e192c36a82c1072e03fc17091d901d201d4045c0e70a9604f203acc85190e32446448c5900ea022c333879918de1ffc0349445191d0b0632586d50312035409b82c10c2a43941fd854b0d9a043c20fc23b200d0fee8eb853307f6156437c85aa8583147c16084af07350b0606880d50336062407a876908460a7c294814d0c961b5428f86c70ad21b34368810f0cb20b045078c83083e42ba2b4c4070c6e460c67381950ad1192e36a864a873706240cd80f501a2035409b8143084601141cd45ed8bda47f4a37466d895e489a325c66d244e14a4325466d8a52192c28f84af81d6066c0c491d901a2035409b8571095e1594a4e464b8d9a329230ac1890119126e2029226864f151c0af426f864e30f20d4c581239206a20bfc26f02fe3bcc1538fdc82ff0aa424d417d812605fc0be89cc84d300345ab8269139d178e5768c1515f510ee36786cb0875)))) (q (q (q (ReplayFast.packedGroup 6 0x369c357811118a900ae090802b0a7614e468f8d270a4a148c69586031a1a36c423d85eb1b4e016c26e8da0824f017c04080e11b0a009402e84251041038601f8d85019e02041b28454807f361401280cf0102017c02e853f0a760cac22786c7007e36c40708d4119fe17a46a1405d9b1214fc29d815b065605a45608cff024e36b428d8cfb019201720b4c53f02d201ec4ce41698a7e01f403c89d282b7057c29c815b134601ee03d809282b714e403e872280bf02040678d850a7a14e402f824d0a7e14f42248acf19fa01e4520405f8102033c29f853b0a7a017c0ad84490a3e34e20adc53b0a7a14e46b188230a4a112c68b8d6f0c0611046b5405f8102033c0128dad00be056c29f853d089e1124363818d0c0633f41f18154810300946c2853b0a7a14e40408ce119c633145128079157a038628f8117031a0552040c0251b12033c6c2807f0a7e14e404080e11b5a049c55d8abf157211341f583f51b4210bc6d840e1819e152c0408d850a722afc6648079145102060128d89019e14fc29d85390102038403a8ceb19a2148c66c8dab008311ec6d384dd008212c2070c54b0a7e14ec29c8ceb19a2045c20487448103033c6c2853f0a7236b404080e119a210146d083eb199103866d680cf004a361429f853b031a055408b8ccf080a331c1f58da0810336b406780251b0a01fc29f853b01021b1c0c6815502ee045c667844d198e06841fa8db08103009429d8539072233aa02fc4ed0a7614f429c8d631046045c22581551ad6296c0c5827d1961016e1e586ef25750146241839e804b033c6c2802500b601fc29f853b0a7206d40288d8b1b6209145d68baf174e147422685c680b700940288d8500be36b2028c53f0a7200345d78ba7089a0c52012cd8500a200940068dad1b02361402d8db101c236841f58168804b3614012807f1b02078424781970102362a0cbc07f06d236c41b2834a810306d403f402580fe00940da8d8a80bf36c402dc3f502bd009603f87170eba017c6d0840500ba1e3c39392bf1b1e08ac012805b230e36c42c582351249016e03f830b267636441508287050a366c1b886af07a6369a012c7170eba017c6d092bf1b1e08ac02d81e11b0207bc2be84050e3e1bd4393871b004a14fc29c8dad01c236c41fa85d7032e34040d4808125660c2c36a868d253e366a070c07f0b1608d40d9405d8a7e27ec61d807b16d501466cf80cf00fe07742c380e10eca1c840288db100ba188c6d081b38d3e4ae2070c0e11b0101466c0807f004a00f407087650dda028c8a280511b1607540d941dd9b5e165c1b986db0faa07746d88dd91b0107766d7837300fe162c02e83291b41017603f87610ede14fc29d805d07960dd41f585d10e8e36b202fc07f0a7e0f2c02f830d07d6363c6d88dad0b161aac989416d8cfa172a058c62f01620dc2085c5db0d3e17f2070c53f0a7a520203fcdb301c211fc070807f04b236cc29d85391b0a36c46d6869302161ed40b6410b80fe36146d982591b6203846d686930a7614e4085816d8b121462085cdb304b236c40708dad03ba368403f8d851b021ef43dd87210ff608340b7816d0296042a106cdb30db6033c12c8db101c236b40ee8da10d26360429f85391b1208346cf8405092e34cc3638d36841b14fc29e803d070e0e141c58daf0746164c2a987f30c8a0afc15b86691b1618246ca41dd87d21c12085c5771b150386085808901c107366d085d506e906b6033806505dd042e6d982591b6203840a88d9b0d2a36ac0a68d89090a003408585290d8e2f4a085c53b0a722f6c2928be481c3361403fc0cf04de08cc6d983cd0afe077429d853d0a72368408581ad1b4e0ddc31594990f2e1e4436f872d0ebe01fc22884051b3e0f7c6c680e1261a25f46b18d8f24f6175c10685570492164c2cb81cd03f236ba070c26f1b4201fc0ee8db3079a06b46d38451080a367c11994990f261edc1cd8dad0f221d7c085853d0a72137c0708521041e3542070cda729321e4c3db839b1b5a14f429c80e10a46091c126cd170f122b6a123cd9f1b4e52643c8875f041f49eca4183df1b1a14f486684d31b5e0e246c040e18a7234346ae85ef179901fe6d983cd046606b46d394990f261edc1cd8dad01c208cc1378da10a7e14ec29e807f1a9e126c698407f879a08cc6d981ad1b4e52641378da10f261edc1cd8dad041e153429f853b0a7a14a4293807f1ad234e456c85e9089a0f0203fd301080a01fa107c53f0a76083c28d8cff0922101498040e18a3e146c070420f8a7e14f4684849b19f506b61378da104660f346d9853d035a36b434983f50a2e1ee43f287ed1b1e083c98686c71a26119468e420f8a72091c68641ad84de36840ee853b0a7213742a5845119d610146d582c11b3d042e1378da104660f340ee8db31b16057c1fa8dad035a369c08584dd1b1e083c38b8727230e0c2c1598d91053245841269258856736cc6c581dd079a08cc1378da102be06b46d383f51b5a083c38e87e709ba091429d853909ea17a4159854b1ae90f0603c8a6485671374159420f841e44546c482a909161e346c841ad805a52643cb8791035a1c843d182b51e1636540ea8dab07da19ac1e08dae87db14f429c84cc87b3182c6c8426f879a0fb40af42478a7614f429c8d1708ca347a119c3d91b5a11d41e68db304de) (ReplayFast.packedGroup 6 0x17048cb8621033602741de814d00ce00140af40ad826604fc018819b01da054405680f30ae10546360821f258103b609f8133219a066c07641499eb2388484784ef20ca160401e81e881db00c492c81d30efa03b401041478c42051631383a482831b1432c413b858e2e5a093c40b02bd04861af8d2d05e2324a077c01b0111033e5cc8b9d1742273424c8b9e813b035c0d540138012004c2ec401b803612da03fc0f5078d000e001868e804b2e743398ba080370094351801a804b006c03f93330312066c0678133004a0274041861704a60b4204ec13301aa03440c48061053e02741be4025803601fc06786c501de035406880d70d920c1c01282df053e1cda077c13301aa034406b801b266606243618149040e0bec0128201053e3eb2067c0cf066901fe067870101a2035407780f50036035c183923502221b241d9807e822306242fa821c81df006c35180ee82171a440d740ef81aa033c0c4819b068a004c1de40cf8d42006a066c7ef081502ee0cd837c813b03bc168401b803602ea03fc6c52725006e362801b096e066c03f80cd04a101fe00d807f019e0274359919101fe052c19340cf831201fc0cd811524da0d441088157243a0df204ec09d003612dc0cd8457019b094c0e08818813b062403f801b096e17743fb922305b2055499185de80ff1b1404e80cd228601fc00d86c90d8e0434067871301c21de426a93230b1a054a070cf6d02bd033e15d8260819b14949b08324813b149400d84b70d921b1c04e86c50d861a949208455247a19749b083bb040e1e2c006869105490276362918e80ff482c00dc01b00fe1c04354809c81771b14114409d803601fc158401b819a0d4400d84b725d60bec148401b80361b14067807f0d921b1c006939304c2027c2158de8803703340a8814506a21b14067809d00fe12dc36486c7101e0bec07580bb001a1bdc130847d232210042b58b5b00361282066c0cd0d8a01fc36486b3258614940a380e1027603aca37877e81c305e403f91d8819b1b1403f86c9019a1a9c38691a50dee32ac3fb40cd813a1b1436480cf00fe1b1c35880cd062a15ec2e98260819f1b1436380cf096e07dc22a92510451033e06786e3096d033e25b81fd05461b2461240b181160f0c31b409984a2494422a81b880ff01fc04c86b30d921b1406880d501ea074204cc6c502821b2406880d501320cb203fc4b7060e01fc991816b096e0804040c621033101fe25b807f03f605ac0cd86c901ea020402581c1001a022c9f4409d860e12da040c0d50ae501fe362819b00fe0ebc035809c80ff1b1c0b5845902f21a6c352831b02bd014e2c880530876071c57682e315d1017e0a0832c80bb276c13b8afa80b703a489e405396ca2b9c2c882e908762d82028c02f0b860f4201fc567093e10b42188a508057176c13883c480530b8400680291356276c283802b139a513460a402b85c2003436986cf138e27744ef85a7094d00a600689db001a141c183830113be271c4e684c327f9009607a80f70b6900160d8908a800736ac0028d9f1b02000c6d7807f0b0e0144067802b018e47f407f8681007e465c1ca86d304aa14d2001c02500fe017c1da81ef066601fc01594891b4e18cc0138051019e14fc29d853d0a721c5c38f875d0dd61ea401480530996133c6c6800308ea120c33487851b5a368496883750baa36c2028c0cf0056009403f853f0a760e8c0f08d812912009c6d380510ab6162c2c78db11b1607bc02d87170e3e1d7437580530c5a000c0e6405b80ba3ee46c782b9054e0f646cd4051874600ac0678d812912369c0f0802500fe14f429c805b035a01446d092bf080a319c8aa8d8f1b6213746d6848309961eac390805d00bf4ccc6c5405d845a447a02dc07f005652246d386330a7a14e43b887a70996133c23a805a80a30f34028807f005652246d386330a7e14ec29e8539079217541f483751b5a000c24483f90dd21e9c267805b8cd2196a028c02503aa07bc8ab8d8a80573624012802b027e0222015c051004a066c015805b026601141be405b804a44a4015c02500fe018403186170f2a439c96681ad1b4e00ac6c84051800a367a01fc5870b3a4bba002cd81004a36ac01f8daf07520dcc3b0876f035a00148908d890eca1bb401e81f507f100166d5807f000a369c319837f1b5a36040288d89091a489c8ce40418d3e4b5c33e8fc6807f00fc23a8dab073e360201fc07f0b0e00146d386330cfa196a002cdab004a01fc002847708f636241a08dac800b14f429c80050f221e8c16084ca800b14fc29d853d08c2117c002855307161d8c3d382c106f100ae87c80b0804b01fc0128daf005636b40678d85007e057c1fa810b1b6100fe6c2802b1b5a36841f5815e804b09fc012402b80fe00ac6d886ab0c06033c0158db1004a188c13f8dae8057361401f8d8b048a00ac29c82bc807f00946c0807f0b1e0e8c13a8daf280200fc6cf83ab1b5500fe2ce816c8057033c01283a308b2152c067402580fe033c04080e10896049c0c98db11b0a00946c48081019e017c02e803f01c2112c0938dab005614ec29c80410a4614b46bc85e91ae901066c280251b120204067805f00ba00fc070844b024e00ac1ee853b0a7201046ab8d590a4a0f82020cd85004a3624040805f00ba00fc0708127071a01fc020847b0a5e)) (q (ReplayFast.packedGroup 6 0x11343ce85a109522bca027c00d039201342d8802b082e457402d8093009e2c04057c56f015d013e8ae800d009e02be368805c8157003457482771391016e06b8189061203f2027c02b082e0034036856f1002024a026c5b10056105c0068ba115da2734026807501ae2e740c2857507061f1439e805b03922dec02783971731013e65c81e3059d0136006915d009a1b445ce404d801a05f404989cd15da2e8c5d085b10056105c8ae92130f821eb405581f503e2013465c85a11732112c0af8b95005e013c5cd923f061102ae0158417001a024c0be8ba1139a2bb48ae80ab0b4216a41dc837f00a632e49e240ab801a112c0af80ab172901b600683591745012e006831704ee2e82015d15d001a012c3688217001a457401586d1138a01b44df81bb03364e243149143247a01c42db845d005e12dc92687d1051e0b5c05780bb0942440c04f8cab06ba30440a0876a81770124319837b092502be04f86d1015e14dc024848f0c9245dc18e40af9022437a036d15d00961b4400685a10c9e057a015d15d0da2188425b804b138a00340af8725268e085c327914300561682025d15d0d9602bc4e2802f05ae0b848ae819b001a12dc368804b15da2c0457d856f0126476403f926b0611012e057802f2206075c4e282d7017612c4025915b095612dc0cd800d182201b403f83fd06ba0ec2036d1d906ba01b205dc0af005e440c06081d722ba1b4425b89c505ae066c00684a1017644f48e8915b009607641ae924d042230441bd806c818319dc7b440bb821e0efc2d040afa2ba18a48ae86c502be02bc8ae86d1001a014c8fa8e2f15f62c0420685090bc502be310915c815b0034414402b8bf200aa052c0050c51019e183805185860142032c19b27ce1674913406385aa207468d84b51a5100ee15f8e45074600ec15582b70b460f0c7368e6907e6394a01dc1e5007500fe00680a321f900f60028200802300440c786c9251e0c8c36786d5069a003457d8b0115fe048c57580e90d12108490f8af480231b2436786d5251e066c4e089bd138626bc01e8473136603a43838993135609744d6926b002100f61a689ab169e264a016c18325e90056044802d07761b2c00a86d3072e136c12b4015896600b422580330df2156400a402d88960eec018802d01f2021c8e8816f00c201941298207039500b628a813f0266011405d80f528b500561cb83a0801313e406d400582be1b4400280670b82188400484511ed900260028067005a07ec2df85c10c42018c0ca4005801200b40fd85bf0b8200540318004802b00b40fd81e70012019c2df85c10c421b44128800d03aa1844327803d08a23edc8568f991b92092c7544009807e00b40fd85c10da60292002c067005a07ec00294010b8218842d981d5033610f41fd81e700120052033c03f005a170404486d300ce02bc31b4067800a00b401f808926b650040568067015f0b5c8ec4067a792190c03382b90da620b2056c03f011212cc2e083972549029637e8636813b4f746308c3518ea0a0c7ee40679dda37441d58ee8807f00b4002803f029a145201fc5c1005a07ec002800d0b7e18842d986270da210f4223863100c6122ca1e4015a792374c01f8e9480130e641ed8405001200540788451018215342b840638da2018a01fcf0b0e2e3ec435f8f94800b00fc0a3802d0b7e00342dc85c10c4203bc36e91e9168a145404e846b2282001201fc621007e0512031d251007900fe016862100c60014033830f0da2125c243802d00c6170401f862720f1018e2df800d0b82018c04ec6d10a2a035c2234063801a16fc2e084970da2111a016c0ff005a03e201ec6d30a6900e636c87bf215629b2016c5c10b7e16e48cb8063005a003401c89cf0c4e06f201cc02d0b7e1704369823b037e18da016c00d00c607e42e0862103aa00b401e803907f613bc3c28dd327923a5497d8f0b0e3e388483286eb27f500f62df85b90b82465c1d6938b088d00e621e815e805b018c2df85b90b82465c2d9819b22e2088c369803906f600f401691d71f664f9c9c583d500e6085429a402d807a00b436985bf0b7217048cb822322e2027492c8690813b16fc2e086910c62064430b403d8b6618842e085bf0b72018c369819b00720dec016803d0c4e043a01ec19b23ae3ecc9f38929080a065430e402d833600e41bd805900c607e42df85b90b82465c31081d5013a40847388e071e7600b47858167007a1c7c80a90130dea1e1488d9018813b066c01c837b01a6036406b86d30b7e16e42e09197044645c403181f90c4216cc04e861701d20644052846727ce442c14b86c506ba0a32052c5bf285d02760cd81d306320854038821127ce0d4c2a780af1fe2380479a8e6b02ce3fea01cc5bf0b7217048cb806303f218840ea803900960274145802da04239c470394671e7600b48978f0a813b16fc0e286d30d21018e04e9127013a44a40fc85bf0b7217048cb806100ca0c642e080a523ae0894032806700c2018c2dc862104a6170405291d7013a16fc8cb85b30416185c0c891cb0d8a189c11f828f06ae02bc0068239058a18c408d40a5813a00c40fc85bf0b7217048cb80ad02e603b4894806500ce0c6492c91072216029431380c281db027489340ad8b7e16e42e09197011902762df85b90b82465c2d980ad027e1b4401885bf0b72) (ReplayFast.packedGroup 6 0xc1c52680ef04c206fc006801b02fa024c01b8a1301921a8c770833b0ce21bc45bd89cd087e130c3318ef90c32009201bc003060e07dc0df81c30382003400d80930336194c1a7803723fa45dc1298055042608541a980bd00420d8477080c50912179a014c07b000607ec362826103ee003400d809305c2038c014822f1d860bf430c804d00962f82014c07b000607ec3628307149a03bc13081c1001a006c04980f701ea00ac5098641078a105c3e580288057066c06c837b01a600aa071c003060e1b140fb81bf038201ec0cd815d22fa038c05b80f724ba039406c8119053e43fa072ca4d04c2003450984a10c824242071c6c504c2006c00691fd04a64cc416484950941013600681a3045e3b0c026861917c230545cf40db96f609f45c140c3801a1d22060c25f275502fe3b691e881770e9c0af40af8b0e013a056c0e926dd02ae2c285c9060e013a03dc301000501e603c807a815300148ac407f802a0f0a02ad35305261a8c298404780fe17cc2cf879b03f205d40b880e905a20014075804702f2168c129874b00aa003400281d50b8606bc0f58445037a275c4ed89df097a401a03fc5f301fd0156006826116c22dbc4e38b670d9e1b54333866518062dca023c055101200142cf80470b0e19f42e24047808e03ac02a92a5015217cc40481f902ea05c407482d1000a05e40bf829b04a61c54922813080ab02a42f9880903f205d40b880e905a203ac0ea81790b8602ac0bf829b001a094c02a9245035e01fc0f589df13b612f44eb40ab9012170c2f981f902ea05c407482d1000a07540bc859f033a02ac1b580ad0efa06ba056c3e5008502ae2e181d50cb203bc34f81ae815317cc40481f902ea05c407482d101ca05e42cf819d052202ac054850306d502ae07480e5052a1574148817902e205d4168800503aa006c03483e7009e06bc07f8083029613da054c0e901ca0a542ae880903f200142f9859f0152171436780e902f205c405f815d05b6284a054c0e901ca0a542ae817902e202fc0ae817505a200140ea80ff218a06bc16d83e70d92284a03fc07f1cee028c73282a91c8101fe2cd8dda80db158c2ad804e80bb4884148405b856a0a7202bc3210c05014e2c2864c809f172c00285c4809b003430d80a8805717d41d9401f800a00ba00ecb6516e6128c5bc4011800a000e00e86cf0056184400e800d024a2b945a6801f15f6000c25e84c315ee2bd40c7913523ba036406983d71636489a001c01f003a0034026801f001a26ac0928afb030a00ac3088b4d08e210fc2728ae90c7e000c00e82f9251e0044191838f0125000e006801f00561844238812515f626ac21f8185169a007435a80030d922c0498e8f3d05c2004404940038d761adc35a800d003e00ac4d5812515f6015c3e288030f8218445a6801d09d6000c026c6c91601007e092800d005609ec4ed8611169a169c572801f003a271c179818f096e278431f804d0126013c33d88070ffe1f2439c805313920be493580e9078e46aa029c18f001a198c00389cb069a1ddc08a836f05024874166807f02c2055c2768544809f00340268093005609ec09289db0c222d3425e84c313ae2004056404d801a00ac13d84b713c200744e3818f0c222d34179812513b6169c5728181289214342538349097a4e6c05689d723ba031c06c80d302560a7c082879480570074006802b0da62bf2015c01d00560db4017402b803a1b3c006802b009a2f9c0278b8305da12dc5f480530eee024c02d8ae516360c740bb825480b7003436a8be116ea512491384bd17ad014e140800d009a12dc5f4801d0d9e2f9c0278b8305da1b545f08b7502ba18fc8be8bd7249e44149b4404f803a0be4947404d8da60072015c01d0da60074006802b0126006c3678be7171a2fa40178b75000e0be45c1402b803a1b4c015404b8a16057a015c01d0d9e00345728b4d171a2774083818f024a2f84025842b009a00ac25e8bd702be01e48de8b5c809b00344ee88bd117200743678b4d05e6485c25b8be880970074928841d0f9d00ae00e800d13ba22f445c86cf169a2f8425b8be928920a2200ec4b7037600ac8ae800d009a00745d0804b173a113c03a815f01121684271804e8097003400e8ba1009a2e8c261804b0126003460880532891012e006801d17422e8c02689cd030a1414261863d0056105c4e2819b1822014c2729417068e4e9c5bd85fb173249ac1be8396803b0134006804b15fe2c0400689ab0306016c00e805c80b700ac8ae844f00ea02242a885a1009f131474a401d84ce1f343ac801d1821012e025806d009a00ac8ae800d009e017422780750b42024c262834306ba40ca027c04b05ea01b4026800d098648ec608404d801a014c027804d0b6200ac20b915d001a016c57f8b01015602bc04940ab801a2c0405580c115ed02ae074800d247e441c0558af880b7013c074804d0b620034025806d04ee016c4eb923f220e2764055c45b021244f4049405b801a02ec330802b22ba003422780750b42024c0be85a9097e29a2027c00d009a00ac20b915d039202ac027805b009601b413b89d70186017422780750b42024c0be85a9097e304a061c1872851016e027804d015600340e48aff16022bdc071805b0126030603a80bb80ba0fdc608405b8056105c8ae800d0ade4ed402e8755089e))) (q (q (ReplayFast.packedGroup 6 0x134033944f0125019e00d945317d101460288002809b01ac0268bd7097a12ec5f38067176101360268b7480cf019c001406b96ea44e40359394809b15041b39393009a3054067833d00362fa2035d1390036033a030c07900ee2efa02fc0890635017600091d880b301d40068b9c80ab000407f404580020cd201fc515074900d634080be80271b2c02a40018006034406b80d500ea004c18382fb01ea0c0401a805f02860a7c01f805d00024aac991816b001a111c3b5882c807f034406a801301ea017c0a1829f007d000606b8013060e006c32c80d101aa03d402f8143053e04dc956803506020bec03081d50312066c03883a3078601140cf837d0b9a003402c806b060a030474581a700023862038c19b016215c41b1850080bf00d40c4801301ea1a6c0ac811723260c0418380d700ea003400d83050cb203041729056807f00d400980f505f6034406a8189022208642b5811509e20c7201ac03f01a20354009805f053e0c0417d8061006a080201fc19b01a20354009805f053e04d41808061031200fc035837d008a02c201fc14f02964c8c193401380c2034406a803f00260a7c381814f02960d341298207232248c4193401380260184103401381ae00fc36480710cb2018406880d5031205bc90d85590ab6157403e814f026a0d3400985d92672086c6388223011a01cc229880b013a14cc045407da51e00fe01f807180c20e4c2f2403f8312023401f80610d3a006c03e403f807e035c03a81ab18e2107a01fc061031208141d1808d007d01860308c710b86034406b80d50312066c00d8659010e0c04381914b22e217640a7834d04420a4416883b3042a01c419884e90c71021e03085c30036001403ec0750dad0186002807508b201840a780d101ae4ab400d80d5000a01d40c4807d0a5e021c05d830505d64c84034876d00da02b4088408780c2053c381407d800a066c2c2861f25ae4a441c080ab0201018600d8061000a01d422c860300fa052c04c407d80ea11640c481590d3612cc07a80eb00fa4a3c61240618036045408980d50312066c03083bd06020c12030c075000a04cc09a80d7022e04dc81a822708b2029a019c033010e01840cd808909660f3c9a492eb0766036c05486f90ab21b4c0c48795002a02c2010c02103820f5a06dc0a926bd033e19d83390125032635180be817b012c19f4015802a206a05ac0050b59028e0068aa080fb0e8c09e405b80f2277c03e89a680570d5400d8352801f180c9c98003004a006c9918261005606fc02d80dd07661774007405b8036000c9c9802b037e135432f815f04c24c8c0068093016a0c7405e80d3142614442c186ab0dc20c1c3c1402b804a0f5c05b879e801f000c012800f01a61b1c1eb802b038607041a7837b0bf60ab2023c09907b60c9a01fd1d7011500d696080b0804b0364012403180564e4a012c0a3008e00340188035004a277c5d0866501aa024c19d8678806b032402380d502590096064803f00b6011c0068031019e00d44e380d5004a1b1408e80a6804b105c0af800d138e20b417080790b7a2d9c3688025023a0072067c047001a00c44ea80d5012604ec33c40358c8203540648035007e028c02380310d8a196408e816309b2386474592791e9d0326051805b008e4e4c5098a4d0056098432080d504e61b1c32c811d207500fe0238003000a4e4c02d802b0d8e011c00180051426028c52682610c82016c0fd803500621964301810301aa04741ae8e191d163d3c01f8f908147080c02dc05b006a000c0ff8207000a011c0069393142600a40df80a30b86293426180af8d22401a051c003006a07fc0238207000a4e4c0df805b0052284c0068c250982401c3488003006a081c002804700b630940628003006a081c00280471426016c0148c250982003419785a306fe1b0c06185050a861f143b383b680b7000c01a8207000a07fc0239393142606fc02d8003006a081c02381d5001a00c42e181eb0215016e36680350006081c0ff859f015e000c01a8207000a011c0ff9393037e003452682610d221832023c6cf01b2000c3648659001a030406a870306b600d418081ff040e1b540c780310416452c11181010942094c0238e351d663dec18980a300b6271a062c459021d01be2118021082201bc0bd4099874a057a02ac055001a4f7c5b38bb3176a273c03a86d3175e4bcc5c8860f04d60fdc9978ba91756481c5d64055801a4f7c5da8003000a024c3698b910c1e1b445d780550a561c2202acbb5175e15bc5c8404b80060c04015c00300560c1c526402b84c200ac02580c2806f003406d89c8805700a4170800d006e00ac19e875b030e1d5c3e4826714262004049856f009b105c19789bf085500ae014800d139a06145cf843f00060bec5bd84e5098e00ac612404b8006098417d800d00520b8400d8025012605f4612832f098e15243e287cd10061d64a2c8b7b173e16947ad40378cd200a4006863f006e0fdc4eb827d17ad00de4e68185019d00ae01286690dad0096362802502d603bc04c815e8053003413c402582d6000c0df81c1036e003400d807b02fa024c17086c504c20c1c5268025018e03dc07a802b142600a413c8507098615148e091390f8a05945bd873d250100a6049833b0de22dec28384c30a8a0b2c3e24025805218ec03d80030d8a) (ReplayFast.packedGroup 6 0x11694780170986284c904803f863e008c1364037805e03fc11180250002094c1ae835b0422021a017c02f031e06249c981db0df61b1401ac017000603fc103835d036a10ca017c0170006088c8b880ff040e081430b83631f59005e001801728060b4c01b803f0006005c36a800502f2094c8c880ff010600d4017403f802e063c947803702f2094c0278740806f005c0c78100802f088c0018005272609540fc803f0006001437b939304aa03fc0418001038207e438a80370d9a005c042804722fa1b0c2458536802f000c00280370d9a005a01bc003000a4e4c12a80ff0dee1c5400680010126020c0e081f90a1e00dc3488130806f000c0028037149a198c009800d0b4602149c58029065e1a449de403f8006001437b80ff0106143c0068051003e16ec3488044805f038400fc1eb001f019400d802f001e007c02b815f001a04a401f8455088a099201fc089008200fc0178e9100be016c217913b09fd003e001800f003e0104337865100c9003e017800f281a284a007c01f001e012c00180410cde181a025c01f086e003c017804101fe45c4000804b01961ac495c868a809700948f1400f8082000c007831e803f0194017801b0fba15ec22c80810112057c00680131d22001c391940500b500262258008802f031400940098d8a2fc4036804b0da2007c01786cb000a014c17086d30012012412b853707de121c00b4053803e03fa025c01f01fe014c02583c480a700bc36586d1003e1b4c1e2800504ae14dc04483a500c5012e0048048803f00bc025801f0c51012e01786cb1afa03d407b80a5004a01bc02980b7013e1294025862880a702cc0374039882e00e460a404d8116014a008c08900ea000c038808f011a01dc0098011011204e403d809f009a1d1400a808a80f7022403d808d0d9601c420b808f0026057c006801b06460b8400e85350df6028c9db8ba30aea505a047c00300860232008c011011901c6038808d8006022400d830700ea2052043c19b0abd00860cd802080df066c037407f833613ca03ec19b06f5002e005903680ef11440384073876a0fc2038c01100db00bc3144065805e180a029c3c3002500be01786210082081c029825a8027004c61280030da601b436486d50602063c367800d04d22d9c1978baf139e2ed45d9839d00c901b636a90d10d920c040c786cf001a09a45b38baf139e2ed45d982f700cb06145be84fb09c900be020802e80c302845c592c30609013e01280fe808b077c0d74043800a011201fc00305ba1f5c2ed80530c020b743128242806b17fc22c4009806a00242c3868100221dec01f91e123d21964039830126da123c2d7851b0a9647f4073841903e64c3408f403f8d42002201ac00900221a0435080be8013161c34080110ef6066c31d85a3006a01b402780c9017e0b7c9e880650b3a1b1c021806101a603641eb803f08b20022030c681002200d416f80c9017e010c363858700da01949e8877b0c76168c8fe8255007e1164221403f895a00fa01ac03500c245cc00886810b0e000c18086570d8e00c2030c03501b2034c1ff85870d0200443bd806100e201dc8f0917d0d920f5c20d407780e2004405e407380221a048f083010dad01c601a80d901a6161c34080110ef61b541eb873680c300040208515024d00fe030809513e2306c17d81ed13ca19ca01ac5870d0200443bd930b006a0ffc00083030cb20c048be86c7007e0eec22a83a30082494428a80cd00c6052201fc001008200fc0af40358d02161c00880350ac2196a01ac01123fa1a042c385cf0ef64c2c02083010dba1b1c0389251006a093a038c7ef13c61a8c323406b8306061c4ed406784622e82030c12106be34b4649842727e619ea01ac5f708aa00d2026c1c324a10106020816b00990106a038040809b188431282a300271b14009404580fe0f12021c52d0089010605e8002806b0434026400f800a0104007803501fd003e00285c300861b2419b800e806b00140b5869f00690136207815e8097073c05a40198eea40ca005c619001a001e003804b17c21d34001400780962f843638b75009a0064005804b17c2000c1838be9173e0b845c18be70c7e001c03a8b8d02fa024c1ae929b0ea61fc490781a517b9013602586d517c1006600584ed17d20b840258be1000601d4183830113ba05f404982af17ce2e7c5ba835d0c7e1c643438bdd0a36196403080891d15002e5c1804b17c21b545cf807100962f8402686d513ba4e4c049800b179e03fc36380c70126012c5f086d5173e2fa41578513276a1d5c3858061025d002e0258be10daa2e7c0cd86350d8e002c00c8be907664ed410482110ea20c445c6404d809601d45f0404b80ce012c04992090099019e00182e100ce4eca025c54100e601dc5cf9393009601ac5f3805108760cbc5c193a916e901ae0358b9e80ef01cc00186cf17ce0c04803913516ea0b9c5c14073800601cc367830117ce12f48a58bd680e72e7c033807308522f9a026c04d0d9e01345cf807380ce10ec5c1807185c62dd2026cbcf2862000c03882e1009a4eca038cbe700e201cc5cf8bcf098650c40c789dd0d9206145f491670f8a200c5ba808f21c62e0a039c367272501c65e78be7286227740c291670f8a200c261800300e22e7c17b8b830d922fa40478b7480e32f9c035c42900cf)) (q (ReplayFast.packedGroup 5 0x1c368800f0012000419a80410006001431486c505c2047400680930032057c044801080030024007800b0082000c00380050c521b14368830105c2003400085150126047400c815f002310e440b4009801e002c0018007000a1b1436883010012000408e801125a6004a008c537091e0122004c0070d8a1b44008800918da003400582e100060c040208307000e1b4400286c50c52105c2768011023a02440078ee102fa005400b89df13b650544e34017801e000c0058301000e1b1408e80891919005600180050d8a04747068027206e18a404486d10c22075400686310032057c03c8e890af201cc11e8e508013003400582e100060c040208307000e1b4400286c50c52105c2768011023a024400790371dc23834044817d02e203ac00a80170c6200240af801900f200ec7458263046d00664ed80391399005e0068c8d13be50544ed4015801a271c26b8c8c8023003c00580410006001c0028629082e1b1418386d105f60b84006805d01be03ac17f8033007a06dc00a8011138e2d843328b7309ae1f649419280802b000c0028263002a0132008c0070066003c0058003060e1b4400682c9008618c2007c15f0006002c1808041000e0014362835d005604540c48001064618a420b83070da20b84006801d002205542768091001e18fc5d08c1517c5003e00582e10082000c00380050c52105c18386c5060200341ae8001001e273402c8185072e019a007c00300160c040208007000a1b141ae8001005604540c4801102aa13b417083230c52105c18386d1001a007417d806b253630543a98be31702276c3f88663005a1ccc5ed83970a461282003c00300160c1c180804105c200340038a4d006201d400781fb0d8e00340498261023a0d7406190370c7e18640af80891d122804271400f8006002c1808307272609540bc80310136025c03f8a1300ea064407d86c7004a037405c811d06ba196400c400b803e002c361800b0d9e01440098017093a100c00586cf093a1b2c130800d000e014400b806900ea0d1c22c8a42801700bc00b8003001a002c369806d0d8a1b4492084170d22003c5d08be317d615bc02a8092801f002c36286d301fe000401a400b805e005c001800b0d92293400d8021001e00a410281c10046130c07f831f0446284c03e826d0a060182010c6c70015006e00586c700161b2400d8353149a00bc00180290046130c50980ff004a034c1d982110041008e00586c9001a00bc00b8003040a06fc057400b8016098401b928e8017005c01b928f149a002c03a803e801700dc94780c3149a18fc00b8029008a0154061800d0126008c0be800b0481) (ReplayFast.packedGroup 0 0x1800b0602))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27177 : (runProg 6 (evenMask 217) (s27177,get4 s27177 0) p27177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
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
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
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
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h68 h72 h76 h86 h88 h90 h98 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s27177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R (R Z7644 u34 34) u98 98),(R u1 Z3 1)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z4823 u72 72) u90 90),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2001,Z5458,Z2001,Z2001⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6818 u68 68),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z272,(R Z4200 u90 90),(R (R (R Z7754 u34 34) u98 98) u108 108),Z272⟩,⟨Z1235,(R Z5073 u86 86),Z1235,Z1235⟩,⟨Z2148,Z5694,Z2148,Z2148⟩,⟨Z3112,Z6986,Z3112,Z3112⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4452,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u76 Z1437 76),(R Z5207 u86 86),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2358,(R Z5792 u102 102),Z2358,Z2358⟩,⟨Z3417,Z7175,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z762 15),Z4700,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1770,(R Z5348 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2548 49),(R (R (R Z5991 u34 34) u68 68) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3688,Z7289,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7680 u108 108),(R u65 Z34 65)⟩,⟨(R u24 Z1077 24),(R Z4860 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2035,(R Z5514 u90 90),Z2035,Z2035⟩,⟨(R u128 Z2896 128),(R (R (R (R Z6843 u34 34) u68 68) u98 98) u108 108),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4270 u86 86),Z7776,(R Z349 u72 72)⟩,⟨Z1293,(R Z5093 u102 102),Z1293,Z1293⟩,⟨Z2197,Z5727,Z2197,Z2197⟩,⟨(R u128 Z3215 128),Z7003,(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨Z671,Z4532,Z671,Z671⟩,⟨(R (R Z1499 u95 95) u125 125),Z5258,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2380,(R Z5808 u102 102),Z2380,Z2380⟩,⟨Z3496,Z7215,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4762 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,(R Z5371 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2636 113),(R (R Z6539 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3725,Z7411,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z113,(R Z4020 u72 72),Z7699,Z113⟩,⟨Z1093,(R Z4877 u72 72),Z1093,Z1093⟩,⟨Z2051,(R (R Z5555 u90 90) u102 102),Z2051,Z2051⟩,⟨Z2981,Z6905,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z450 65),(R Z4308 u86 86),Z7852,(R u65 Z450 65)⟩,⟨Z1309,(R Z5157 u102 102),Z1309,Z1309⟩,⟨Z2253,(R Z5753 u102 102),Z2253,Z2253⟩,⟨(R (R u63 Z3247 63) u64 64),(R Z7048 u108 108),(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨Z709,Z4584,Z709,Z709⟩,⟨Z1515,Z5297,Z1515,Z1515⟩,⟨Z2454,Z5829,Z2454,Z2454⟩,⟨Z3578,Z7237,Z3578,Z3578⟩⟩,⟨⟨Z949,(R Z4782 u72 72),Z949,Z949⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R Z5388 u86 86) u102 102),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2692,(R Z6719 u68 68),Z2692,Z2692⟩,⟨Z3758,(R (R Z7568 u34 34) u98 98),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4146,(R (R Z7734 u34 34) u98 98),(R u65 Z221 65)⟩,⟨(R u24 Z1188 24),(R Z4893 u72 72),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2105,Z5610,Z2105,Z2105⟩,⟨(R u63 Z3024 63),Z6944,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4366,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1394,Z5187,Z1394,Z1394⟩,⟨Z2339,Z5774,Z2339,Z2339⟩,⟨Z3345,(R (R Z7118 u34 34) u98 98),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z727 15),Z4644,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5327 u86 86) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z5851,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3645,(R (R Z7256 u34 34) u98 98),Z3645,Z3645⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z4798 u72 72) u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1923,(R Z5412 u86 86),Z1923,Z1923⟩,⟨(R (R Z2750 u119 119) u125 125),(R (R Z6759 u68 68) u108 108),(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩,⟨Z3811,Z7617,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R (R Z7648 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z1023,(R Z4835 u72 72),Z1023,Z1023⟩,⟨Z2010,Z5463,Z2010,Z2010⟩,⟨(R u63 Z2814 63),(R Z6826 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4228,(R (R Z7758 u34 34) u98 98),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1259,(R Z5077 u86 86),Z1259,Z1259⟩,⟨Z2168,Z5712,Z2168,Z2168⟩,⟨(R u63 Z3128 63),Z6990,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4470,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1442 u90 90),(R Z5222 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2362,(R Z5796 u102 102),Z2362,Z2362⟩,⟨Z3454,(R Z7183 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4716,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1789,(R (R Z5354 u86 86) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2571 113),(R (R Z6131 u34 34) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3692,Z7296,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u72 72),Z7687,(R u1 Z38 1)⟩,⟨Z1081,(R Z4864 u72 72),Z1081,Z1081⟩,⟨Z2039,(R Z5532 u90 90),Z2039,Z2039⟩,⟨(R (R Z2908 u88 88) u119 119),(R (R (R Z6847 u34 34) u68 68) u98 98),(R (R Z2908 u88 88) u119 119),(R (R Z2908 u88 88) u119 119)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4280 u86 86) u102 102),Z7813,(R u24 Z372 24)⟩,⟨Z1297,(R Z5114 u90 90),Z1297,Z1297⟩,⟨Z2214,Z5734,Z2214,Z2214⟩,⟨(R u128 Z3219 128),(R Z7017 u108 108),(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨Z693,Z4543,Z693,Z693⟩,⟨Z1503,Z5265,Z1503,Z1503⟩,⟨Z2387,(R Z5812 u102 102),Z2387,Z2387⟩,⟨Z3519,Z7221,Z3519,Z3519⟩⟩,⟨⟨Z887,(R Z4767 u72 72),Z887,Z887⟩,⟨Z1826,(R Z5375 u86 86),Z1826,Z1826⟩,⟨Z2667,(R (R (R Z6549 u34 34) u98 98) u108 108),Z2667,Z2667⟩,⟨Z3730,Z7442,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4036 u72 72),Z7715,(R u65 Z129 65)⟩,⟨Z1129,(R Z4881 u72 72),Z1129,Z1129⟩,⟨Z2061,(R Z5566 u90 90),Z2061,Z2061⟩,⟨Z2990,(R Z6912 u108 108),Z2990,Z2990⟩⟩,⟨⟨Z478,(R Z4316 u90 90),Z478,Z478⟩,⟨Z1343,(R Z5161 u102 102),Z1343,Z1343⟩,⟨Z2263,(R Z5757 u102 102),Z2263,Z2263⟩,⟨(R u128 (R u127 Z3294 127) 128),Z7095,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨Z713,(R Z4598 u102 102),Z713,Z713⟩,⟨Z1519,Z5308,Z1519,Z1519⟩,⟨(R Z2479 u64 64),Z5834,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3593,(R Z7243 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z961,(R (R Z4786 u72 72) u86 86),Z961,Z961⟩,⟨Z1892,(R Z5394 u86 86),Z1892,Z1892⟩,⟨Z2696,(R (R Z6726 u68 68) u108 108),Z2696,Z2696⟩,⟨Z3762,Z7576,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4160,(R (R Z7738 u34 34) u98 98),(R u65 Z232 65)⟩,⟨(R u24 Z1192 24),(R Z4898 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2113,Z5636,Z2113,Z2113⟩,⟨Z3071,(R (R Z6961 u34 34) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4388 u90 90) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1399,(R Z5195 u86 86),Z1399,Z1399⟩,⟨(R (R Z2345 u111 111) u125 125),Z5778,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3355,(R (R Z7128 u34 34) u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z734 15),Z4664,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u24 Z1617 24),(R (R (R Z5331 u86 86) u90 90) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2533 113),Z5856,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3656,(R Z7273 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u24 Z982 24),(R Z4803 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1932,(R Z5416 u86 86),Z1932,Z1932⟩,⟨Z2767,(R Z6763 u68 68),Z2767,Z2767⟩,⟨Z3826,Z7629,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,Z7653,(R u65 Z23 65)⟩,⟨Z1063,(R (R Z4850 u72 72) u102 102),Z1063,Z1063⟩,⟨(R (R Z2027 u111 111) u119 119),Z5491,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z2859,(R Z6832 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z4248,(R (R (R Z7762 u34 34) u98 98) u108 108),(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),(R Z5081 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5716,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3184,(R (R Z6994 u34 34) u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z645 79),Z4488,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,(R Z5232 u90 90),Z1471,Z1471⟩,⟨Z2366,(R Z5800 u102 102),Z2366,Z2366⟩,⟨Z3462,Z7191,Z3462,Z3462⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4732,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1798,(R Z5363 u86 86),Z1798,Z1798⟩,⟨(R Z2593 u98 98),(R (R Z6411 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3699,Z7352,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3992 u72 72),(R (R Z7691 u34 34) u98 98),(R u65 Z66 65)⟩,⟨Z1085,(R (R Z4868 u72 72) u102 102),Z1085,Z1085⟩,⟨Z2043,(R Z5540 u90 90),Z2043,Z2043⟩,⟨Z2935,(R Z6870 u68 68),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z426 1),(R Z4296 u86 86),Z7831,(R u1 Z426 1)⟩,⟨Z1301,Z5144,Z1301,Z1301⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),Z5739,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨Z3223,(R Z7029 u108 108),Z3223,Z3223⟩⟩,⟨⟨Z697,Z4552,Z697,Z697⟩,⟨Z1507,Z5271,Z1507,Z1507⟩,⟨(R Z2396 u102 102),Z5818,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3553,Z7225,Z3553,Z3553⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),(R Z4771 u72 72),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1836,(R Z5379 u86 86),Z1836,Z1836⟩,⟨Z2679,(R (R Z6563 u34 34) u98 98),Z2679,Z2679⟩,⟨Z3739,(R (R (R Z7448 u34 34) u98 98) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z164,(R Z4048 u72 72),(R Z7725 u108 108),Z164⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z4885 u72 72),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5577 u90 90),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3003,Z6921,Z3003,Z3003⟩⟩,⟨⟨(R u76 Z486 76),Z4328,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1369,Z5168,Z1369,Z1369⟩,⟨Z2295,Z5764,Z2295,Z2295⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7101,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨Z717,(R Z4612 u102 102),Z717,Z717⟩,⟨Z1536,Z5312,Z1536,Z1536⟩,⟨(R u49 Z2510 49),Z5839,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3614,(R (R Z7248 u34 34) u98 98),Z3614,Z3614⟩⟩,⟨⟨Z967,(R (R (R Z4790 u72 72) u86 86) u102 102),Z967,Z967⟩,⟨Z1911,(R Z5401 u86 86),Z1911,Z1911⟩,⟨Z2700,(R (R (R Z6738 u34 34) u68 68) u98 98),Z2700,Z2700⟩,⟨Z3767,(R Z7583 u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4176,(R (R Z7742 u34 34) u98 98),(R u65 Z239 65)⟩,⟨(R u24 Z1196 24),(R Z4902 u72 72),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2134,Z5656,Z2134,Z2134⟩,⟨Z3091,(R Z6977 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z556 79),(R Z4404 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1407,(R (R Z5199 u86 86) u102 102),Z1407,Z1407⟩,⟨Z2350,Z5783,Z2350,Z2350⟩,⟨Z3373,(R (R Z7135 u34 34) u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z743 79),Z4678,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,(R (R Z5335 u86 86) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2537 113),Z5860,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3666,Z7279,Z3666,Z3666⟩⟩,⟨⟨(R u24 Z987 24),(R Z4809 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1939,(R Z5428 u90 90),Z1939,Z1939⟩,⟨Z2776,(R Z6772 u68 68),Z2776,Z2776⟩,⟨Z3837,Z7635,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R Z7668 u108 108),(R u65 Z28 65)⟩,⟨(R Z1070 u86 86),(R Z4856 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2031,Z5505,Z2031,Z2031⟩,⟨(R u24 Z2872 24),(R Z6838 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4260 u86 86) u90 90),(R (R Z7767 u34 34) u98 98),(R u79 Z341 79)⟩,⟨Z1287,(R Z5085 u86 86),Z1287,Z1287⟩,⟨Z2189,(R Z5721 u102 102),Z2189,Z2189⟩,⟨(R Z3200 u64 64),(R (R Z6998 u34 34) u98 98),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R u79 Z656 79),Z4508,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1494 u95 95),Z5243,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2371,(R Z5804 u102 102),Z2371,Z2371⟩,⟨Z3489,(R Z7197 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4757 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1812,(R Z5367 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2598 49),Z6483,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3716,(R Z7378 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,(R Z4006 u72 72),(R (R Z7695 u34 34) u98 98),Z88⟩,⟨(R u24 Z1089 24),(R (R Z4872 u72 72) u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2047,(R Z5550 u90 90),Z2047,Z2047⟩,⟨(R (R Z2961 u123 123) u125 125),(R Z6881 u68 68),(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4301 u86 86),(R Z7845 u108 108),(R u65 Z441 65)⟩,⟨Z1305,(R Z5148 u102 102),Z1305,Z1305⟩,⟨Z2245,Z5747,Z2245,Z2245⟩,⟨(R u63 Z3239 63),Z7040,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z705,Z4568,Z705,Z705⟩,⟨Z1511,Z5292,Z1511,Z1511⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5823,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3572,Z7231,Z3572,Z3572⟩⟩,⟨⟨Z922,(R (R Z4775 u72 72) u102 102),Z922,Z922⟩,⟨Z1843,(R (R Z5383 u86 86) u102 102),Z1843,Z1843⟩,⟨Z2686,Z6695,Z2686,Z2686⟩,⟨Z3746,Z7472,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z194,Z4132,Z7730,Z194⟩,⟨(R u24 Z1184 24),(R Z4889 u72 72),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5598,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R Z3014 u90 90),(R (R Z6936 u34 34) u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u76 Z500 76),Z4356,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1388 u95 95),Z5178,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2318,Z5770,Z2318,Z2318⟩,⟨Z3317,Z7106,Z3317,Z3317⟩⟩,⟨⟨Z721,Z4628,Z721,Z721⟩,⟨(R Z1550 u86 86),(R (R Z5318 u86 86) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2525 113),Z5847,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3619,(R (R (R Z7252 u34 34) u98 98) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z972,(R (R Z4794 u72 72) u86 86),Z972,Z972⟩,⟨(R Z1918 u102 102),(R Z5406 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6751 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3797,(R (R Z7591 u34 34) u98 98),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z262,(R Z4190 u86 86),(R (R (R Z7749 u34 34) u98 98) u108 108),Z262⟩,⟨(R u24 Z1200 24),(R Z5064 u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2139,(R Z5674 u102 102),Z2139,Z2139⟩,⟨(R Z3096 u64 64),(R (R Z6982 u34 34) u98 98),(R Z3096 u64 64),(R Z3096 u64 64)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4432,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u76 Z1426 76),(R Z5203 u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2354,Z5788,Z2354,Z2354⟩,⟨Z3395,(R Z7165 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),Z4688,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5339 u86 86) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),Z5865,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3680,(R Z7285 u108 108),Z3680,Z3680⟩⟩,⟨⟨Z1000,(R (R Z4815 u72 72) u90 90),Z1000,Z1000⟩,⟨Z1948,Z5450,Z1948,Z1948⟩,⟨Z2781,(R Z6782 u68 68),Z2781,Z2781⟩,⟨Z3847,Z7640,Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R (R Z7645 u34 34) u98 98),(R u1 Z8 1)⟩,⟨(R Z1020 u68 68),(R (R Z4824 u72 72) u90 90),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2002,Z5460,Z2002,Z2002⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R (R Z6819 u34 34) u68 68) u98 98),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4204,(R (R Z7755 u34 34) u98 98),(R (R Z294 u72 72) u86 86)⟩,⟨Z1236,(R (R Z5074 u86 86) u90 90),Z1236,Z1236⟩,⟨Z2149,(R Z5708 u102 102),Z2149,Z2149⟩,⟨(R u128 Z3115 128),(R Z6987 u108 108),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4456,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1438,Z5211,Z1438,Z1438⟩,⟨Z2359,(R Z5793 u102 102),Z2359,Z2359⟩,⟨Z3418,Z7176,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z766 15),Z4704,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1786,(R Z5349 u86 86),Z1786,Z1786⟩,⟨(R u49 Z2550 49),(R Z6019 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3689,Z7290,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R Z7681 u108 108),Z35⟩,⟨(R u24 Z1078 24),(R Z4861 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2036,(R Z5521 u90 90),Z2036,Z2036⟩,⟨Z2897,(R (R (R Z6844 u34 34) u68 68) u98 98),Z2897,Z2897⟩⟩,⟨⟨(R u24 Z365 24),(R Z4272 u86 86),Z7778,(R u24 Z365 24)⟩,⟨Z1294,(R Z5103 u90 90),Z1294,Z1294⟩,⟨Z2198,Z5728,Z2198,Z2198⟩,⟨(R u128 Z3216 128),Z7010,(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨Z679,Z4536,Z679,Z679⟩,⟨Z1500,Z5261,Z1500,Z1500⟩,⟨Z2381,(R Z5809 u102 102),Z2381,Z2381⟩,⟨Z3498,Z7216,Z3498,Z3498⟩⟩,⟨⟨Z864,(R Z4764 u72 72),Z864,Z864⟩,⟨Z1818,(R Z5372 u86 86),Z1818,Z1818⟩,⟨Z2647,(R (R Z6543 u34 34) u98 98),Z2647,Z2647⟩,⟨Z3726,Z7412,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4024 u72 72),(R Z7700 u108 108),(R u65 Z126 65)⟩,⟨Z1094,(R Z4878 u72 72),Z1094,Z1094⟩,⟨Z2052,(R (R Z5558 u90 90) u102 102),Z2052,Z2052⟩,⟨Z2984,Z6906,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z452 65),(R Z4310 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1310,(R Z5158 u102 102),Z1310,Z1310⟩,⟨Z2254,(R Z5754 u102 102),Z2254,Z2254⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7050,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨Z710,Z4588,Z710,Z710⟩,⟨Z1516,Z5299,Z1516,Z1516⟩,⟨(R Z2475 u64 64),Z5831,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3579,(R (R Z7238 u34 34) u98 98),Z3579,Z3579⟩⟩,⟨⟨Z950,(R Z4783 u72 72),Z950,Z950⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R Z5389 u86 86) u102 102),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2693,(R Z6720 u68 68),Z2693,Z2693⟩,⟨Z3759,Z7569,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4148,(R (R Z7735 u34 34) u98 98),(R u65 Z225 65)⟩,⟨(R u24 Z1189 24),(R Z4894 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2109,Z5615,Z2109,Z2109⟩,⟨(R u63 Z3025 63),Z6945,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4372 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1395,Z5189,Z1395,Z1395⟩,⟨(R (R Z2342 u111 111) u125 125),Z5775,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3351,Z7121,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z730 15),Z4652,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5328 u86 86) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z5853,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3647,Z7257,Z3647,Z3647⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z4799 u72 72) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1926,(R Z5413 u86 86),Z1926,Z1926⟩,⟨Z2753,(R Z6760 u68 68),Z2753,Z2753⟩,⟨Z3813,Z7622,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R (R Z7649 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z1025,(R Z4836 u72 72),Z1025,Z1025⟩,⟨Z2016,Z5467,Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z6828 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4232,(R (R (R Z7759 u34 34) u98 98) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1260,(R Z5078 u86 86),Z1260,Z1260⟩,⟨Z2169,Z5713,Z2169,Z2169⟩,⟨(R u63 Z3140 63),Z6991,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4472,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1447,(R Z5224 u90 90),Z1447,Z1447⟩,⟨Z2363,(R Z5797 u102 102),Z2363,Z2363⟩,⟨Z3456,Z7184,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z787 79),Z4720,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1791,(R Z5356 u86 86),Z1791,Z1791⟩,⟨(R u113 Z2572 113),(R (R Z6195 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3694,Z7321,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3986 u72 72) u86 86),(R (R Z7688 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z1082,(R Z4865 u72 72),Z1082,Z1082⟩,⟨Z2040,(R (R Z5533 u90 90) u102 102),Z2040,Z2040⟩,⟨(R u49 Z2920 49),(R Z6854 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z375,(R Z4284 u86 86),(R Z7824 u108 108),Z375⟩,⟨Z1298,Z5127,Z1298,Z1298⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),Z5735,(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨Z3220,Z7020,Z3220,Z3220⟩⟩,⟨⟨Z694,Z4544,Z694,Z694⟩,⟨Z1504,Z5266,Z1504,Z1504⟩,⟨Z2390,(R Z5813 u102 102),Z2390,Z2390⟩,⟨Z3521,(R Z7222 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z888,(R (R Z4768 u72 72) u86 86),Z888,Z888⟩,⟨Z1827,(R Z5376 u86 86),Z1827,Z1827⟩,⟨Z2670,(R (R (R Z6551 u34 34) u98 98) u108 108),Z2670,Z2670⟩,⟨Z3732,Z7443,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4038 u72 72),Z7716,(R u65 Z130 65)⟩,⟨(R u24 Z1130 24),(R Z4882 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2062,(R Z5568 u90 90),Z2062,Z2062⟩,⟨Z2991,Z6914,Z2991,Z2991⟩⟩,⟨⟨(R Z480 u12 12),Z4318,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1363,(R Z5163 u102 102),Z1363,Z1363⟩,⟨(R Z2264 u12 12),(R Z5758 u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7096,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨Z714,(R Z4600 u102 102),Z714,Z714⟩,⟨Z1520,Z5309,Z1520,Z1520⟩,⟨(R u128 Z2494 128),Z5835,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3595,Z7244,Z3595,Z3595⟩⟩,⟨⟨Z964,(R (R Z4787 u72 72) u86 86),Z964,Z964⟩,⟨Z1893,(R Z5397 u86 86),Z1893,Z1893⟩,⟨Z2697,(R Z6729 u68 68),Z2697,Z2697⟩,⟨Z3763,Z7577,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4164,(R (R Z7739 u34 34) u98 98),(R u65 Z233 65)⟩,⟨(R u24 Z1193 24),(R Z4899 u72 72),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2115,Z5638,Z2115,Z2115⟩,⟨Z3085,Z6971,Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4392 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,(R Z5196 u86 86),Z1401,Z1401⟩,⟨(R (R Z2347 u111 111) u125 125),Z5779,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3357,(R (R Z7131 u34 34) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z737 15),Z4668,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1629 u64 64),(R (R Z5332 u86 86) u90 90),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2534 113),Z5857,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3661,Z7275,Z3661,Z3661⟩⟩,⟨⟨(R u24 Z983 24),(R (R Z4804 u72 72) u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1933,(R Z5417 u86 86),Z1933,Z1933⟩,⟨Z2768,(R Z6766 u68 68),Z2768,Z2768⟩,⟨Z3829,Z7631,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R Z7655 u108 108),(R u65 Z24 65)⟩,⟨Z1064,(R Z4852 u72 72),Z1064,Z1064⟩,⟨(R (R Z2028 u111 111) u119 119),Z5496,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z2860,(R (R Z6834 u68 68) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),(R Z4254 u86 86),(R (R Z7763 u34 34) u98 98),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),(R Z5082 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5717 u102 102),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3194,(R (R Z6995 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4492,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1478,(R Z5234 u90 90),Z1478,Z1478⟩,⟨Z2367,(R Z5801 u102 102),Z2367,Z2367⟩,⟨Z3465,(R (R Z7192 u34 34) u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4751 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1799,(R (R Z5364 u86 86) u102 102),Z1799,Z1799⟩,⟨Z2594,Z6435,Z2594,Z2594⟩,⟨Z3701,(R (R Z7356 u34 34) u98 98),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3996 u72 72) u90 90),(R (R (R Z7692 u34 34) u98 98) u108 108),(R u65 Z67 65)⟩,⟨Z1086,(R (R Z4869 u72 72) u102 102),Z1086,Z1086⟩,⟨Z2044,(R Z5541 u90 90),Z2044,Z2044⟩,⟨(R u113 Z2946 113),(R (R Z6876 u68 68) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4298 u86 86),Z7839,(R u65 Z434 65)⟩,⟨Z1302,Z5145,Z1302,Z1302⟩,⟨(R (R Z2241 u111 111) u123 123),Z5740,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R Z3228 u125 125),(R Z7030 u108 108),(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨Z702,(R Z4556 u102 102),Z702,Z702⟩,⟨Z1508,Z5272,Z1508,Z1508⟩,⟨Z2397,Z5819,Z2397,Z2397⟩,⟨Z3563,Z7226,Z3563,Z3563⟩⟩,⟨⟨(R Z914 u90 90),(R Z4772 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1837,(R Z5380 u86 86),Z1837,Z1837⟩,⟨Z2680,(R (R Z6567 u34 34) u98 98),Z2680,Z2680⟩,⟨Z3741,(R (R Z7450 u34 34) u98 98),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4124,(R Z7726 u108 108),(R Z165 u12 12)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z4886 u72 72),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5581 u90 90),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z3008,(R (R Z6922 u34 34) u98 98),Z3008,Z3008⟩⟩,⟨⟨(R u76 Z489 76),(R Z4336 u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1370,Z5169,Z1370,Z1370⟩,⟨Z2300,Z5765,Z2300,Z2300⟩,⟨(R u128 (R u127 Z3299 127) 128),(R Z7102 u108 108),(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨Z718,(R Z4616 u102 102),Z718,Z718⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5313 u86 86) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2515 49),Z5840,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3615,(R (R Z7249 u34 34) u98 98),Z3615,Z3615⟩⟩,⟨⟨Z969,(R (R Z4791 u72 72) u86 86),Z969,Z969⟩,⟨Z1912,(R Z5402 u86 86),Z1912,Z1912⟩,⟨(R u49 Z2701 49),(R Z6747 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3771,Z7584,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z244,Z4180,(R (R (R Z7743 u34 34) u98 98) u108 108),Z244⟩,⟨(R u24 Z1197 24),(R Z4903 u72 72),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2135,Z5662,Z2135,Z2135⟩,⟨(R Z3092 u64 64),Z6979,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4408 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1409,(R Z5200 u86 86),Z1409,Z1409⟩,⟨Z2351,Z5784,Z2351,Z2351⟩,⟨Z3375,(R (R Z7136 u34 34) u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),Z4680,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5336 u86 86) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),Z5861,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3670,Z7281,Z3670,Z3670⟩⟩,⟨⟨(R u24 Z988 24),(R Z4810 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1940,Z5432,Z1940,Z1940⟩,⟨Z2777,(R (R Z6774 u68 68) u108 108),Z2777,Z2777⟩,⟨Z3841,Z7636,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,Z7672,(R u65 Z29 65)⟩,⟨(R Z1071 u86 86),(R Z4857 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2032,Z5506,Z2032,Z2032⟩,⟨(R u24 Z2875 24),(R (R (R Z6839 u34 34) u68 68) u98 98),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4264 u86 86),(R (R Z7768 u34 34) u98 98),(R u79 Z343 79)⟩,⟨Z1289,(R Z5086 u86 86),Z1289,Z1289⟩,⟨Z2191,(R Z5722 u102 102),Z2191,Z2191⟩,⟨(R Z3201 u64 64),(R (R Z6999 u34 34) u98 98),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4520 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5245,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2375,(R Z5805 u102 102),Z2375,Z2375⟩,⟨Z3491,Z7199,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4759 u72 72) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1813,(R Z5368 u86 86),Z1813,Z1813⟩,⟨(R u49 Z2610 49),(R (R Z6495 u34 34) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3718,Z7384,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4008 u72 72),(R (R Z7696 u34 34) u98 98),(R u1 Z91 1)⟩,⟨(R u24 Z1090 24),(R (R Z4873 u72 72) u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2048,(R (R Z5551 u90 90) u102 102),Z2048,Z2048⟩,⟨Z2965,Z6889,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),(R Z4302 u86 86),(R Z7846 u108 108),(R u65 Z446 65)⟩,⟨Z1306,Z5149,Z1306,Z1306⟩,⟨Z2247,Z5748,Z2247,Z2247⟩,⟨(R u63 Z3240 63),Z7041,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z706,Z4572,Z706,Z706⟩,⟨Z1512,Z5294,Z1512,Z1512⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5824,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3574,(R Z7233 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z940,(R Z4778 u72 72),Z940,Z940⟩,⟨Z1850,(R (R Z5384 u86 86) u102 102),Z1850,Z1850⟩,⟨Z2689,Z6703,Z2689,Z2689⟩,⟨Z3747,(R Z7481 u108 108),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4136 u90 90),Z7731,(R u1 Z200 1)⟩,⟨(R u24 Z1185 24),(R Z4890 u72 72),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2083,Z5601,Z2083,Z2083⟩,⟨(R Z3015 u90 90),Z6937,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z503,Z4360,Z503,Z503⟩,⟨(R (R Z1390 u95 95) u123 123),Z5179,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2319,Z5771,Z2319,Z2319⟩,⟨Z3318,Z7107,Z3318,Z3318⟩⟩,⟨⟨Z722,Z4634,Z722,Z722⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5323 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2526 113),Z5848,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3620,(R (R Z7253 u34 34) u98 98),Z3620,Z3620⟩⟩,⟨⟨Z973,(R (R Z4795 u72 72) u86 86),Z973,Z973⟩,⟨(R Z1919 u102 102),(R Z5408 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2732 113),(R Z6752 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3799,(R (R (R Z7592 u34 34) u98 98) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z263,(R Z4192 u86 86),(R (R Z7750 u34 34) u98 98),Z263⟩,⟨(R u24 Z1201 24),Z5066,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2140,(R Z5678 u102 102),Z2140,Z2140⟩,⟨(R Z3097 u64 64),Z6983,(R Z3097 u64 64),(R Z3097 u64 64)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4436 u102 102),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u76 Z1428 76),(R Z5204 u86 86),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2355,(R Z5789 u102 102),Z2355,Z2355⟩,⟨Z3412,(R Z7166 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4692,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5341 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z5866,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3682,(R Z7286 u108 108),Z3682,Z3682⟩⟩,⟨⟨Z1005,(R (R Z4818 u72 72) u90 90),Z1005,Z1005⟩,⟨Z1989,Z5454,Z1989,Z1989⟩,⟨Z2790,(R (R (R Z6783 u34 34) u68 68) u98 98),Z2790,Z2790⟩,⟨Z3848,Z7641,Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R (R Z7646 u34 34) u98 98),(R u1 Z9 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z4825 u72 72) u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2004,Z5461,Z2004,Z2004⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6822 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4210,(R (R Z7756 u34 34) u98 98),(R (R Z295 u72 72) u102 102)⟩,⟨Z1241,(R Z5075 u86 86),Z1241,Z1241⟩,⟨Z2152,Z5710,Z2152,Z2152⟩,⟨(R (R Z3121 u108 108) u123 123),Z6988,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨(R u76 Z1439 76),Z5215,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2360,(R Z5794 u102 102),Z2360,Z2360⟩,⟨Z3420,Z7177,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z767 15),Z4708,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1787,(R Z5350 u86 86),Z1787,Z1787⟩,⟨(R u113 Z2568 113),(R (R Z6063 u34 34) u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3690,Z7291,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3980 u72 72),Z7683,(R u1 Z36 1)⟩,⟨(R u24 Z1079 24),(R Z4862 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2037,(R Z5525 u90 90),Z2037,Z2037⟩,⟨(R u128 Z2899 128),(R (R (R Z6845 u34 34) u68 68) u98 98),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z366,(R Z4274 u86 86),Z7799,Z366⟩,⟨Z1295,(R Z5104 u90 90),Z1295,Z1295⟩,⟨Z2199,Z5729,Z2199,Z2199⟩,⟨(R u128 Z3217 128),Z7012,(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨Z688,Z4539,Z688,Z688⟩,⟨Z1501,Z5262,Z1501,Z1501⟩,⟨Z2384,(R Z5810 u102 102),Z2384,Z2384⟩,⟨Z3500,Z7218,Z3500,Z3500⟩⟩,⟨⟨Z875,(R Z4765 u72 72),Z875,Z875⟩,⟨Z1823,(R (R Z5373 u86 86) u102 102),Z1823,Z1823⟩,⟨Z2664,(R (R Z6545 u34 34) u98 98),Z2664,Z2664⟩,⟨Z3727,(R (R Z7434 u34 34) u98 98),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4028 u72 72),Z7706,(R u65 Z127 65)⟩,⟨Z1095,(R Z4879 u72 72),Z1095,Z1095⟩,⟨Z2053,(R Z5562 u90 90),Z2053,Z2053⟩,⟨Z2986,(R (R Z6907 u34 34) u98 98),Z2986,Z2986⟩⟩,⟨⟨Z455,(R Z4312 u86 86),Z455,Z455⟩,⟨Z1311,(R Z5159 u102 102),Z1311,Z1311⟩,⟨Z2256,(R Z5755 u102 102),Z2256,Z2256⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7051,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨Z711,(R Z4592 u102 102),Z711,Z711⟩,⟨Z1517,Z5301,Z1517,Z1517⟩,⟨(R Z2477 u64 64),Z5832,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3589,Z7240,Z3589,Z3589⟩⟩,⟨⟨Z951,(R (R Z4784 u72 72) u86 86),Z951,Z951⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R Z5392 u86 86),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨Z2694,(R (R (R Z6721 u34 34) u68 68) u98 98),Z2694,Z2694⟩,⟨Z3760,Z7572,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4152,(R (R (R Z7736 u34 34) u98 98) u108 108),(R u65 Z226 65)⟩,⟨(R u24 Z1190 24),(R Z4895 u72 72),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2110,(R Z5618 u102 102),Z2110,Z2110⟩,⟨(R u63 Z3036 63),Z6959,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4376 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1396,(R Z5193 u86 86),Z1396,Z1396⟩,⟨(R Z2343 u111 111),Z5776,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3352,(R Z7123 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),Z4656,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5329 u86 86) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z5854,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3651,Z7263,Z3651,Z3651⟩⟩,⟨⟨Z980,(R Z4800 u72 72),Z980,Z980⟩,⟨Z1927,(R Z5414 u86 86),Z1927,Z1927⟩,⟨Z2756,(R Z6761 u68 68),Z2756,Z2756⟩,⟨Z3814,(R Z7625 u108 108),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R (R Z7650 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z1046,(R Z4847 u72 72),Z1046,Z1046⟩,⟨(R (R Z2024 u111 111) u119 119),Z5470,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u63 Z2824 63),(R (R (R Z6829 u34 34) u68 68) u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z4240,(R (R (R Z7760 u34 34) u98 98) u108 108),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1273,(R (R Z5079 u86 86) u102 102),Z1273,Z1273⟩,⟨Z2172,Z5714,Z2172,Z2172⟩,⟨Z3177,(R (R Z6992 u34 34) u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z632 15),Z4476,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1469,(R Z5225 u90 90),Z1469,Z1469⟩,⟨Z2364,(R Z5798 u102 102),Z2364,Z2364⟩,⟨Z3458,Z7185,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z788 79),Z4724,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1796,(R Z5360 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2574 113),(R (R Z6255 u34 34) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3696,(R (R Z7333 u34 34) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3988 u72 72) u86 86),(R (R Z7689 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1083,(R Z4866 u72 72),Z1083,Z1083⟩,⟨Z2041,(R Z5535 u90 90),Z2041,Z2041⟩,⟨(R u49 Z2921 49),(R (R Z6864 u68 68) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4288 u86 86),(R Z7825 u108 108),(R u1 Z414 1)⟩,⟨Z1299,Z5137,Z1299,Z1299⟩,⟨(R (R Z2237 u108 108) u111 111),Z5736,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3221,(R Z7027 u108 108),Z3221,Z3221⟩⟩,⟨⟨Z695,Z4548,Z695,Z695⟩,⟨Z1505,Z5267,Z1505,Z1505⟩,⟨Z2393,(R Z5814 u102 102),Z2393,Z2393⟩,⟨Z3525,Z7223,Z3525,Z3525⟩⟩,⟨⟨Z889,(R Z4769 u72 72),Z889,Z889⟩,⟨Z1828,(R Z5377 u86 86),Z1828,Z1828⟩,⟨Z2671,(R (R Z6555 u34 34) u98 98),Z2671,Z2671⟩,⟨Z3733,(R (R Z7444 u34 34) u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z160,(R Z4040 u72 72),Z7717,Z160⟩,⟨Z1167,(R Z4883 u72 72),Z1167,Z1167⟩,⟨Z2064,(R Z5569 u90 90),Z2064,Z2064⟩,⟨Z2994,Z6915,Z2994,Z2994⟩⟩,⟨⟨(R Z481 u12 12),Z4322,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1364,(R Z5164 u102 102),Z1364,Z1364⟩,⟨(R Z2265 u12 12),(R Z5760 u102 102),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7098,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨Z715,(R Z4604 u102 102),Z715,Z715⟩,⟨Z1529,Z5310,Z1529,Z1529⟩,⟨Z2495,Z5836,Z2495,Z2495⟩,⟨Z3596,Z7246,Z3596,Z3596⟩⟩,⟨⟨Z965,(R (R Z4788 u72 72) u86 86),Z965,Z965⟩,⟨Z1894,(R Z5399 u86 86),Z1894,Z1894⟩,⟨Z2698,(R Z6731 u68 68),Z2698,Z2698⟩,⟨Z3764,(R (R Z7578 u34 34) u98 98),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4168,(R (R Z7740 u34 34) u98 98),(R u65 Z237 65)⟩,⟨(R u24 Z1194 24),(R Z4900 u72 72),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2131,Z5639,Z2131,Z2131⟩,⟨Z3086,(R (R Z6972 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),(R Z4396 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1403,(R Z5197 u86 86),Z1403,Z1403⟩,⟨Z2348,Z5780,Z2348,Z2348⟩,⟨Z3359,(R (R (R Z7132 u34 34) u98 98) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),Z4672,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u128 Z1645 128),(R (R Z5333 u86 86) u90 90),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2535 113),Z5858,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3663,Z7276,Z3663,Z3663⟩⟩,⟨⟨Z985,(R Z4806 u72 72),Z985,Z985⟩,⟨Z1934,(R Z5420 u90 90),Z1934,Z1934⟩,⟨Z2769,(R Z6767 u68 68),Z2769,Z2769⟩,⟨Z3830,Z7632,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R Z7662 u108 108),(R u65 Z25 65)⟩,⟨Z1065,(R Z4853 u72 72),Z1065,Z1065⟩,⟨(R (R Z2029 u111 111) u119 119),Z5503,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u24 Z2863 24),(R Z6835 u68 68),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4256 u86 86),(R (R Z7764 u34 34) u98 98),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R Z5083 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5718 u102 102),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3195,(R (R (R Z6996 u34 34) u98 98) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),Z4500,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1481,Z5236,Z1481,Z1481⟩,⟨Z2368,(R Z5802 u102 102),Z2368,Z2368⟩,⟨Z3467,Z7193,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4752 u72 72) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1800,(R Z5365 u86 86),Z1800,Z1800⟩,⟨(R u49 Z2595 49),(R (R Z6455 u34 34) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3703,(R (R (R Z7357 u34 34) u98 98) u108 108),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4000 u72 72),(R (R Z7693 u34 34) u98 98),(R u65 Z69 65)⟩,⟨(R u24 Z1087 24),(R (R Z4870 u72 72) u102 102),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2045,(R Z5544 u90 90),Z2045,Z2045⟩,⟨(R u113 Z2947 113),(R (R Z6877 u68 68) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4299 u86 86),Z7841,(R u65 Z437 65)⟩,⟨Z1303,Z5146,Z1303,Z1303⟩,⟨Z2243,Z5741,Z2243,Z2243⟩,⟨(R u63 Z3237 63),Z7034,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z703,Z4560,Z703,Z703⟩,⟨Z1509,Z5273,Z1509,Z1509⟩,⟨(R Z2398 u102 102),Z5820,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3564,Z7227,Z3564,Z3564⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4773 u72 72),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1838,(R Z5381 u86 86),Z1838,Z1838⟩,⟨Z2683,Z6621,Z2683,Z2683⟩,⟨Z3742,(R (R Z7451 u34 34) u98 98),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4126 u86 86),Z7728,(R Z166 u12 12)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z4887 u72 72),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5584 u90 90),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z3012,Z6934,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z496 76),Z4344,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1375,Z5173,Z1375,Z1375⟩,⟨Z2312,Z5768,Z2312,Z2312⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7104,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨Z719,(R Z4620 u102 102),Z719,Z719⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5316 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),Z5841,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3616,(R (R Z7250 u34 34) u98 98),Z3616,Z3616⟩⟩,⟨⟨Z970,(R (R Z4792 u72 72) u86 86),Z970,Z970⟩,⟨Z1913,(R Z5404 u86 86),Z1913,Z1913⟩,⟨(R u49 Z2706 49),(R Z6748 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3793,Z7587,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z247,Z4184,(R (R Z7744 u34 34) u98 98),Z247⟩,⟨(R u24 Z1198 24),(R Z5057 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2136,Z5665,Z2136,Z2136⟩,⟨(R Z3093 u64 64),Z6980,(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4412 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1412,(R Z5201 u86 86),Z1412,Z1412⟩,⟨Z2352,Z5785,Z2352,Z2352⟩,⟨Z3378,Z7137,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z747 79),Z4682,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5337 u86 86) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),Z5863,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3672,(R Z7283 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u24 Z989 24),(R Z4811 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1944,Z5439,Z1944,Z1944⟩,⟨Z2778,(R Z6775 u68 68),Z2778,Z2778⟩,⟨Z3842,(R Z7638 u108 108),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,Z7674,(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),(R Z4858 u72 72),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2033,(R Z5510 u90 90),Z2033,Z2033⟩,⟨(R u24 Z2878 24),(R (R (R Z6841 u34 34) u68 68) u98 98),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4266 u86 86),Z7769,(R u79 Z344 79)⟩,⟨Z1290,(R Z5087 u86 86),Z1290,Z1290⟩,⟨Z2192,(R Z5723 u102 102),Z2192,Z2192⟩,⟨(R Z3203 u64 64),(R (R Z7000 u34 34) u98 98),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R u79 Z660 79),Z4524,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5248,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2377,(R Z5806 u102 102),Z2377,Z2377⟩,⟨Z3493,Z7200,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4760 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1814,(R Z5369 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2623 113),Z6519,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3719,Z7392,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4012 u72 72),Z7697,(R u1 Z92 1)⟩,⟨(R u24 Z1091 24),(R (R Z4875 u72 72) u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2049,(R (R Z5552 u90 90) u102 102),Z2049,Z2049⟩,⟨Z2977,(R (R Z6891 u34 34) u98 98),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z447 65),(R Z4303 u86 86),(R Z7848 u108 108),(R u65 Z447 65)⟩,⟨Z1307,Z5151,Z1307,Z1307⟩,⟨Z2248,Z5750,Z2248,Z2248⟩,⟨(R u63 Z3241 63),Z7042,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z707,Z4576,Z707,Z707⟩,⟨Z1513,Z5295,Z1513,Z1513⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5825,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3575,Z7235,Z3575,Z3575⟩⟩,⟨⟨Z941,(R Z4780 u72 72),Z941,Z941⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5386 u86 86) u102 102),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2690,(R Z6714 u68 68),Z2690,Z2690⟩,⟨Z3749,Z7486,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4140,Z7732,(R u1 Z201 1)⟩,⟨(R u24 Z1186 24),(R Z4891 u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2084,Z5605,Z2084,Z2084⟩,⟨(R Z3016 u90 90),Z6939,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),Z4362,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5183,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2326,Z5772,Z2326,Z2326⟩,⟨Z3320,Z7116,Z3320,Z3320⟩⟩,⟨⟨Z723,Z4636,Z723,Z723⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5324 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),Z5849,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3642,(R (R Z7254 u34 34) u98 98),Z3642,Z3642⟩⟩,⟨⟨Z974,(R (R Z4796 u72 72) u86 86),Z974,Z974⟩,⟨(R Z1920 u102 102),(R Z5409 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2733 113),(R (R (R Z6754 u34 34) u68 68) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3800,(R (R Z7596 u34 34) u98 98),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z267,Z4194,(R (R Z7751 u34 34) u98 98),Z267⟩,⟨(R u24 Z1202 24),Z5070,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2142,Z5683,Z2142,Z2142⟩,⟨(R u128 Z3108 128),Z6984,(R u128 Z3108 128),(R u128 Z3108 128)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4444,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1429,(R Z5205 u86 86),Z1429,Z1429⟩,⟨Z2356,(R Z5790 u102 102),Z2356,Z2356⟩,⟨Z3413,Z7171,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z760 15),Z4693,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5342 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),Z5869,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3684,Z7287,Z3684,Z3684⟩⟩,⟨⟨Z1011,(R (R Z4819 u72 72) u90 90),Z1011,Z1011⟩,⟨Z1990,(R Z5455 u102 102),Z1990,Z1990⟩,⟨(R Z2800 u102 102),(R Z6806 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3854,Z7642,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R (R (R Z7647 u34 34) u98 98) u108 108),(R u1 Z18 1)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4827 u72 72),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2007,Z5462,Z2007,Z2007⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6824 u68 68) u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4220 u102 102),(R (R Z7757 u34 34) u98 98),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1242,(R Z5076 u86 86),Z1242,Z1242⟩,⟨Z2155,Z5711,Z2155,Z2155⟩,⟨(R u63 Z3127 63),Z6989,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4468,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1440 76),Z5219,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2361,(R Z5795 u102 102),Z2361,Z2361⟩,⟨Z3452,Z7181,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z768 15),Z4712,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1788,(R Z5352 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2569 113),Z6065,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3691,Z7292,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3982 u72 72),Z7685,(R u1 Z37 1)⟩,⟨(R u24 Z1080 24),(R Z4863 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2038,(R Z5531 u90 90),Z2038,Z2038⟩,⟨(R u128 Z2902 128),(R (R (R Z6846 u34 34) u68 68) u98 98),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4276 u86 86),Z7806,(R u24 Z369 24)⟩,⟨Z1296,(R (R Z5106 u90 90) u102 102),Z1296,Z1296⟩,⟨Z2212,Z5732,Z2212,Z2212⟩,⟨(R u128 Z3218 128),Z7014,(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨Z689,Z4540,Z689,Z689⟩,⟨Z1502,Z5264,Z1502,Z1502⟩,⟨Z2386,(R Z5811 u102 102),Z2386,Z2386⟩,⟨Z3517,Z7220,Z3517,Z3517⟩⟩,⟨⟨Z886,(R Z4766 u72 72),Z886,Z886⟩,⟨Z1825,(R Z5374 u86 86),Z1825,Z1825⟩,⟨Z2665,(R (R Z6547 u34 34) u98 98),Z2665,Z2665⟩,⟨Z3729,Z7437,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4032 u72 72),(R Z7713 u108 108),(R u65 Z128 65)⟩,⟨Z1096,(R Z4880 u72 72),Z1096,Z1096⟩,⟨Z2055,(R Z5563 u90 90),Z2055,Z2055⟩,⟨Z2989,Z6910,Z2989,Z2989⟩⟩,⟨⟨Z459,(R Z4314 u90 90),Z459,Z459⟩,⟨Z1341,(R Z5160 u102 102),Z1341,Z1341⟩,⟨Z2259,(R Z5756 u102 102),Z2259,Z2259⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7052,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨Z712,(R Z4596 u102 102),Z712,Z712⟩,⟨Z1518,Z5307,Z1518,Z1518⟩,⟨(R Z2478 u64 64),Z5833,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3591,Z7241,Z3591,Z3591⟩⟩,⟨⟨Z960,(R (R (R Z4785 u72 72) u86 86) u90 90),Z960,Z960⟩,⟨Z1873,(R Z5393 u86 86),Z1873,Z1873⟩,⟨Z2695,(R Z6722 u68 68),Z2695,Z2695⟩,⟨Z3761,(R Z7573 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4156 u102 102),(R (R Z7737 u34 34) u98 98),(R u65 Z227 65)⟩,⟨(R u24 Z1191 24),(R Z4897 u72 72),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2112,Z5628,Z2112,Z2112⟩,⟨(R u63 Z3037 63),Z6960,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4384 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1398,(R (R Z5194 u86 86) u90 90),Z1398,Z1398⟩,⟨(R (R Z2344 u111 111) u125 125),Z5777,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3353,Z7127,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z732 15),Z4660,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,(R (R Z5330 u86 86) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2532 113),Z5855,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3654,Z7266,Z3654,Z3654⟩⟩,⟨⟨(R u24 Z981 24),(R Z4802 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1928,(R Z5415 u86 86),Z1928,Z1928⟩,⟨Z2765,(R Z6762 u68 68),Z2765,Z2765⟩,⟨Z3823,(R Z7626 u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R (R Z7651 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z1048,(R Z4849 u72 72),Z1048,Z1048⟩,⟨(R Z2025 u111 111),(R Z5477 u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u63 Z2826 63),(R Z6830 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z4244,(R (R (R Z7761 u34 34) u98 98) u108 108),Z300⟩,⟨Z1274,(R Z5080 u86 86),Z1274,Z1274⟩,⟨Z2181,Z5715,Z2181,Z2181⟩,⟨Z3182,(R (R Z6993 u34 34) u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),(R Z4480 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,(R Z5231 u90 90),Z1470,Z1470⟩,⟨Z2365,(R Z5799 u102 102),Z2365,Z2365⟩,⟨Z3460,Z7190,Z3460,Z3460⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4728,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1797,(R Z5362 u86 86),Z1797,Z1797⟩,⟨(R u113 Z2576 113),(R (R Z6311 u34 34) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3697,(R (R Z7343 u34 34) u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3990 u72 72),(R (R Z7690 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z1084,(R Z4867 u72 72),Z1084,Z1084⟩,⟨Z2042,(R Z5539 u90 90),Z2042,Z2042⟩,⟨(R u49 Z2932 49),(R Z6866 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4292 u86 86),(R Z7826 u108 108),(R u1 Z415 1)⟩,⟨Z1300,(R Z5139 u102 102),Z1300,Z1300⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),Z5738,(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨Z3222,(R Z7028 u108 108),Z3222,Z3222⟩⟩,⟨⟨Z696,Z4550,Z696,Z696⟩,⟨Z1506,Z5270,Z1506,Z1506⟩,⟨(R Z2395 u102 102),(R Z5816 u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3546,Z7224,Z3546,Z3546⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z4770 u72 72) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1835,(R Z5378 u86 86),Z1835,Z1835⟩,⟨Z2673,(R (R Z6559 u34 34) u98 98),Z2673,Z2673⟩,⟨Z3735,(R (R Z7446 u34 34) u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4044 u72 72),(R Z7724 u108 108),(R Z162 u12 12)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4884 u72 72),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2073,(R Z5573 u90 90),Z2073,Z2073⟩,⟨Z2997,Z6916,Z2997,Z2997⟩⟩,⟨⟨(R Z483 u12 12),Z4326,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1366,Z5166,Z1366,Z1366⟩,⟨(R Z2267 u12 12),Z5763,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7100,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨Z716,(R Z4608 u102 102),Z716,Z716⟩,⟨Z1530,Z5311,Z1530,Z1530⟩,⟨(R (R Z2502 u108 108) u111 111),Z5838,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3613,Z7247,Z3613,Z3613⟩⟩,⟨⟨Z966,(R (R Z4789 u72 72) u86 86),Z966,Z966⟩,⟨Z1897,(R Z5400 u86 86),Z1897,Z1897⟩,⟨Z2699,(R Z6735 u68 68),Z2699,Z2699⟩,⟨Z3765,Z7581,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4172,(R (R Z7741 u34 34) u98 98),(R u65 Z238 65)⟩,⟨(R u24 Z1195 24),(R Z4901 u72 72),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2133,Z5653,Z2133,Z2133⟩,⟨Z3087,Z6975,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z555 79),(R Z4400 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1405,(R Z5198 u86 86),Z1405,Z1405⟩,⟨Z2349,Z5781,Z2349,Z2349⟩,⟨Z3372,(R (R Z7133 u34 34) u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z742 79),Z4676,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1653 u88 88) u95 95),(R (R Z5334 u86 86) u90 90),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u113 Z2536 113),Z5859,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3665,Z7277,Z3665,Z3665⟩⟩,⟨⟨Z986,(R Z4807 u72 72),Z986,Z986⟩,⟨Z1938,(R Z5427 u90 90),Z1938,Z1938⟩,⟨Z2773,(R (R (R Z6769 u34 34) u68 68) u98 98),Z2773,Z2773⟩,⟨Z3831,(R (R Z7633 u34 34) u98 98),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,Z7667,(R u65 Z27 65)⟩,⟨Z1069,(R Z4855 u72 72),Z1069,Z1069⟩,⟨Z2030,Z5504,Z2030,Z2030⟩,⟨Z2871,(R Z6837 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4258 u86 86) u90 90),(R (R Z7765 u34 34) u98 98),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),(R Z5084 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5719 u102 102),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R Z3199 u64 64),(R (R Z6997 u34 34) u98 98),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R u79 Z648 79),Z4504,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,Z5237,Z1490,Z1490⟩,⟨Z2369,(R Z5803 u102 102),Z2369,Z2369⟩,⟨Z3488,Z7195,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4753 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,(R Z5366 u86 86),Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R Z6475 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3706,(R (R Z7359 u34 34) u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4004 u72 72),(R (R Z7694 u34 34) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u24 Z1088 24),(R (R Z4871 u72 72) u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2046,(R Z5545 u90 90),Z2046,Z2046⟩,⟨(R u113 Z2958 113),(R Z6878 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4300 u86 86),(R Z7844 u108 108),(R u65 Z440 65)⟩,⟨Z1304,Z5147,Z1304,Z1304⟩,⟨Z2244,Z5743,Z2244,Z2244⟩,⟨(R u63 Z3238 63),Z7036,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z704,Z4564,Z704,Z704⟩,⟨Z1510,Z5275,Z1510,Z1510⟩,⟨(R Z2400 u102 102),Z5822,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3566,(R (R Z7228 u34 34) u98 98),Z3566,Z3566⟩⟩,⟨⟨Z917,(R Z4774 u72 72),Z917,Z917⟩,⟨(R Z1839 u34 34),(R (R Z5382 u86 86) u102 102),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2685,(R Z6679 u108 108),Z2685,Z2685⟩,⟨Z3745,(R Z7469 u108 108),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4128 u86 86),Z7729,(R Z167 u12 12)⟩,⟨(R u24 Z1183 24),(R Z4888 u72 72),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R Z2081 u72 72),(R Z5585 u90 90),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R Z3013 u90 90),Z6935,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z498 76),Z4348,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1381,Z5174,Z1381,Z1381⟩,⟨Z2317,Z5769,Z2317,Z2317⟩,⟨(R u128 Z3316 128),Z7105,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z720,Z4624,Z720,Z720⟩,⟨(R Z1549 u90 90),(R Z5317 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2524 49),Z5843,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,(R (R Z7251 u34 34) u98 98),Z3618,Z3618⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z4793 u72 72) u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1917,(R Z5405 u86 86),Z1917,Z1917⟩,⟨(R u49 Z2707 49),(R Z6749 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3794,(R (R Z7588 u34 34) u98 98),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z261,Z4188,(R (R Z7746 u34 34) u98 98),Z261⟩,⟨(R u24 Z1199 24),Z5062,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2137,(R Z5673 u102 102),Z2137,Z2137⟩,⟨(R Z3094 u64 64),Z6981,(R Z3094 u64 64),(R Z3094 u64 64)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4420 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1425,(R Z5202 u86 86),Z1425,Z1425⟩,⟨Z2353,Z5787,Z2353,Z2353⟩,⟨Z3380,Z7157,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),Z4684,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5338 u86 86) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,Z5864,Z2541,Z2541⟩,⟨Z3675,(R Z7284 u108 108),Z3675,Z3675⟩⟩,⟨⟨Z998,(R (R Z4813 u72 72) u90 90),Z998,Z998⟩,⟨(R Z1946 u34 34),Z5440,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2779,(R Z6776 u68 68),Z2779,Z2779⟩,⟨Z3843,Z7639,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3882,(R Z7679 u108 108),(R u65 Z32 65)⟩,⟨(R Z1074 u86 86),(R (R Z4859 u72 72) u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2034,(R Z5511 u90 90),Z2034,Z2034⟩,⟨(R Z2880 u64 64),(R (R (R Z6842 u34 34) u68 68) u98 98),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4268 u86 86),Z7774,(R u79 Z346 79)⟩,⟨Z1292,Z5091,Z1292,Z1292⟩,⟨Z2193,(R Z5724 u102 102),Z2193,Z2193⟩,⟨(R u128 Z3214 128),Z7001,(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨Z669,Z4528,Z669,Z669⟩,⟨(R (R Z1497 u95 95) u125 125),Z5254,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2378,(R Z5807 u102 102),Z2378,Z2378⟩,⟨Z3495,Z7201,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4761 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1815,(R Z5370 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2624 113),(R (R Z6535 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3722,Z7393,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4016 u72 72) u102 102),Z7698,(R u1 Z104 1)⟩,⟨(R u24 Z1092 24),(R Z4876 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2050,(R (R Z5553 u90 90) u102 102),Z2050,Z2050⟩,⟨Z2978,Z6902,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),(R Z4304 u86 86),Z7851,(R u65 Z449 65)⟩,⟨Z1308,Z5153,Z1308,Z1308⟩,⟨Z2250,Z5752,Z2250,Z2250⟩,⟨(R u63 Z3242 63),Z7046,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z708,Z4580,Z708,Z708⟩,⟨Z1514,Z5296,Z1514,Z1514⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5828,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3577,Z7236,Z3577,Z3577⟩⟩,⟨⟨Z948,(R Z4781 u72 72),Z948,Z948⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R Z5387 u86 86) u102 102),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨Z2691,(R Z6716 u68 68),Z2691,Z2691⟩,⟨Z3756,Z7567,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4144,(R (R Z7733 u34 34) u98 98),(R u1 Z213 1)⟩,⟨(R u24 Z1187 24),(R Z4892 u72 72),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2104,Z5606,Z2104,Z2104⟩,⟨(R Z3017 u90 90),Z6943,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z512,Z4364,Z512,Z512⟩,⟨(R (R Z1393 u95 95) u123 123),Z5186,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2330,Z5773,Z2330,Z2330⟩,⟨Z3324,Z7117,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),Z4640,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5325 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z5850,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3644,(R (R Z7255 u34 34) u98 98),Z3644,Z3644⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z4797 u72 72) u86 86),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1922 u102 102),(R Z5411 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2745 113),(R Z6757 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3810,Z7604,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z270,Z4196,(R (R Z7752 u34 34) u98 98),Z270⟩,⟨(R u24 Z1205 24),Z5072,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2146,Z5693,Z2146,Z2146⟩,⟨(R u128 Z3110 128),Z6985,(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4448,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u76 Z1430 76),(R Z5206 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2357,(R Z5791 u102 102),Z2357,Z2357⟩,⟨Z3415,Z7172,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z761 15),Z4696,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,(R (R Z5343 u86 86) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2546 49),Z5872,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3686,Z7288,Z3686,Z3686⟩⟩,⟨⟨(R (R Z1017 u68 68) u88 88),(R (R Z4822 u72 72) u90 90),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1998,Z5457,Z1998,Z1998⟩,⟨(R Z2801 u86 86),(R Z6817 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3858,(R (R Z7643 u34 34) u98 98),Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27177 ok27177)
