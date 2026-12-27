import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s33834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 93461307244552) (lf 57349)) (node (lf 56628540203047) (lf 981897979403911246) (lf 1099008059235991588) (lf 56628540203047)) (node (lf 5167996997) (lf 9150503880653881835548) (lf 5167996997) (lf 5167996997)) (node (lf 110016382146554406048989228) (lf 981897974504915022) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624369291) (lf 927848735286345744) (lf 76969572335628) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 7084369458605781860368) (lf 990895278289027128) (lf 8929043885775664726162)) (node (lf 50033483997203) (lf 1080977167783411756) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880247) (lf 882810539720867852) (lf 16577880247) (lf 16577880247))) (node (node (lf 46730922074131) (lf 107214463729708) (lf 801722100888141844) (lf 46730922074131)) (node (lf 103916399648923) (lf 113254932512792) (lf 9003074072938827055186) (lf 103916399648923)) (node (lf 66526426767385) (lf 8043699249423435006004) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195139) (lf 115461539381286) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230805) (lf 107214598209590) (lf 7969939277134040809492) (lf 121506572230805)) (node (lf 97926681079912863791333380) (lf 1080983764853276696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 7527172407557188288576) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 945864779774967878) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1204363) (lf 3375473) (lf 1098976173398310920) (lf 1204363)) (node (lf 33538124898341) (lf 1080983770423492698) (lf 1098986069003108390) (lf 33538124898341)) (node (lf 59929625468997) (lf 864786790262095916) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943791) (lf 9150666042126304673878) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 107214597963800) (lf 7231889365801174908940) (lf 86321394720901)) (node (lf 64325524332597) (lf 7527172381168909221904) (lf 1062960569982206008) (lf 64325524332597)) (node (lf 64327403610195) (lf 819750795330633774) (lf 64327403610195) (lf 64327403610195)) (node (lf 2056315) (lf 860280997248581652) (lf 2056315) (lf 2056315))) (node (node (lf 98966516703364) (lf 117658683621420) (lf 6567806583544469602324) (lf 98966516703364)) (node (lf 35738221912093) (lf 963869282075574296) (lf 35738221912093) (lf 35738221912093)) (node (lf 138003542139083) (lf 7527109351664846848054) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326221) (lf 945860936517435434) (lf 3326221) (lf 3326221))) (node (node (lf 270363) (lf 963872585778118714) (lf 93462246801444) (lf 270363)) (node (lf 118211393167559) (lf 7084333436405832597532) (lf 118211393167559) (lf 118211393167559)) (node (lf 6778560549) (lf 8855365002464456196160) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 1062964973599031378) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 1062952873400696840) (lf 4630814725)) (node (lf 11142328850567594852390) (lf 1080943082922508304) (lf 7231970447087142141994) (lf 11142328850567594852390)) (node (lf 1062970472097464460) (lf 963870381587218476) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16846332147) (lf 81370235961352) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 131954482479128) (lf 990868890009927692) (lf 9731956871)) (node (lf 134153036538004) (lf 8855364976076177129488) (lf 7748542341442337062972) (lf 134153036538004)) (node (lf 64327672045589) (lf 963865983540953134) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846135485) (lf 1062954525352886292) (lf 16846135485) (lf 16846135485))) (node (node (lf 31338296188937) (lf 918829992434565166) (lf 9002812830075578630164) (lf 31338296188937)) (node (lf 532543) (lf 900825483422728216) (lf 532543) (lf 532543)) (node (lf 14832853197) (lf 8855355989767643299894) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 107758515421240) (lf 3375389) (lf 3375389))) (node (node (lf 1269903) (lf 1080971125838446656) (lf 107756703383588) (lf 1269903)) (node (lf 48933166964745) (lf 7896026204447548293148) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974503) (lf 9150503904843137646664) (lf 1974503) (lf 1974503)) (node (lf 3260743) (lf 76968229961736) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205143286557491204) (lf 107212047745040) (lf 1062968266563715080) (lf 9740205143286557491204)) (node (lf 131954281660560) (lf 927820693310373904) (lf 909824986230226994) (lf 131954281660560)) (node (lf 5302231113) (lf 1080969471201902636) (lf 5302231113) (lf 5302231113)) (node (lf 16443662517) (lf 118753631862792) (lf 16443662517) (lf 16443662517))) (node (node (lf 3422724115) (lf 918823944650850332) (lf 8707754992490189996044) (lf 3422724115)) (node (lf 35737953558553) (lf 837755296490422296) (lf 9002956971651933814852) (lf 35737953558553)) (node (lf 135804116066455) (lf 9150422829054728552500) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007679) (lf 118760074313764) (lf 1007679) (lf 1007679))) (node (node (lf 14698111115) (lf 918841538447507508) (lf 8707709960891962720276) (lf 14698111115)) (node (lf 106115624304800) (lf 112155823800344) (lf 106115624304800) (lf 106115624304800)) (node (lf 14765719712) (lf 8043645209526441345082) (lf 14765719712) (lf 14765719712)) (node (lf 3309861) (lf 1098981670956818492) (lf 3309861) (lf 3309861))) (node (node (lf 12953329809) (lf 927853684363739212) (lf 972885277557686308) (lf 12953329809)) (node (lf 99740291233316286277107722) (lf 7896071240443822080028) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255266859) (lf 927853679062138956) (lf 8255266859) (lf 8255266859)) (node (lf 3227987) (lf 945837291111350280) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 155655) (lf 3277149) (lf 115454224154632) (lf 155655)) (node (lf 10847144912192639614982) (lf 1117005970372755534) (lf 882798990016725030) (lf 10847144912192639614982)) (node (lf 51132458688581) (lf 8855364982673246896156) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177957) (lf 8855401038958056620110) (lf 16175177957) (lf 16175177957))) (node (node (lf 24740957921293) (lf 963877532305375248) (lf 909804095509135372) (lf 24740957921293)) (node (lf 33538930286643) (lf 9150404794865009737744) (lf 909834881834975288) (lf 33538930286643)) (node (lf 102158438020455122562727954) (lf 131948912214060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 909804096918732812) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801155093) (lf 102265520603180) (lf 891794094777729044) (lf 46732801155093)) (node (lf 9224227824150620029082) (lf 136347495268376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043081) (lf 7896134304032744914996) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293443) (lf 129749620613158) (lf 3293443) (lf 3293443))) (node (node (lf 103914654638221) (lf 1080963977066709046) (lf 8117540251321749930004) (lf 103914654638221)) (node (lf 112713432342661) (lf 819740897712635932) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 8043681241621995257920) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 1098987168514957382) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597587) (lf 3539313) (lf 111055640920072) (lf 1597587)) (node (lf 59927477723179) (lf 1117024662070427760) (lf 6936777505910978658346) (lf 59927477723179)) (node (lf 130305886871749) (lf 837768490630152236) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855513644349823500462) (lf 105013293342740) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7526974222789667537028) (lf 107215269134360) (lf 7969759128750899150860) (lf 7526974222789667537028)) (node (lf 33538661720085) (lf 8043681215233716191248) (lf 1098993765584617528) (lf 33538661720085)) (node (lf 51132995624981) (lf 7600923345159537033262) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056411) (lf 860290892853379092) (lf 2056411) (lf 2056411))) (node (node (lf 5838921751) (lf 131954482479148) (lf 7305676346494193844244) (lf 5838921751)) (node (lf 106115557187765) (lf 864791188308672536) (lf 106115557187765) (lf 106115557187765)) (node (lf 990912328639266970) (lf 7379562420672666271798) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457297) (lf 1098983323848310826) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 900825489529700416) (lf 945849385739436068) (lf 221207)) (node (lf 127008023109831) (lf 6715425576528734748700) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 1080969471202066496) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 990910678095855704) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 945863679390810120) (lf 1006706695)) (node (lf 16040452267) (lf 7084252365015470014480) (lf 7305793452179133595690) (lf 16040452267)) (node (lf 5302214727) (lf 900822184887795756) (lf 5302214727) (lf 5302214727)) (node (lf 16577880243) (lf 105014769303560) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 783715955829489692) (lf 7453331359479384997900) (lf 13892706443)) (node (lf 31339772698647) (lf 1080943082922999824) (lf 8707836083671761879100) (lf 31339772698647)) (node (lf 1761367) (lf 9150666020136072118318) (lf 1761367) (lf 1761367)) (node (lf 15906611389) (lf 12818104356) (lf 15906611389) (lf 15906611389))) (node (node (lf 84628054252200188107210772) (lf 95668451049518) (lf 909808493555810324) (lf 84628054252200188107210772)) (node (lf 1581247) (lf 963875879145439256) (lf 1581247) (lf 1581247)) (node (lf 121510733389981) (lf 963870381587464246) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490077) (lf 120959097602104) (lf 3490077) (lf 3490077))) (node (node (lf 1564815) (lf 918844288233209928) (lf 120952453529636) (lf 1564815)) (node (lf 5973286921) (lf 7379535384781250838556) (lf 5973286921) (lf 5973286921)) (node (lf 1974501) (lf 8855365006862502707272) (lf 1974501) (lf 1974501)) (node (lf 3162443) (lf 76969572139016) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1006739467) (lf 878300893047848976) (lf 6272559594774731063308) (lf 1006739467)) (node (lf 63225878470707) (lf 1116971880478507024) (lf 9002857882564526833714) (lf 63225878470707)) (node (lf 5302198289) (lf 109956800512044) (lf 5302198289) (lf 5302198289)) (node (lf 16443547829) (lf 134153237331976) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570453523) (lf 107212853379100) (lf 8117477196528920117260) (lf 5570453523)) (node (lf 66524816023605) (lf 927827290380009496) (lf 8707854102468317904964) (lf 66524816023605)) (node (lf 1108004270018969750) (lf 864790090139303988) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056439) (lf 129749620613156) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477261) (lf 981891933230809140) (lf 7748515297854340235284) (lf 33537319477261)) (node (lf 614467) (lf 1117004865827602456) (lf 614467) (lf 614467)) (node (lf 876645) (lf 8043681238323460374586) (lf 876645) (lf 876645)) (node (lf 3260711) (lf 909834883244310596) (lf 3260711) (lf 3260711))) (node (node (lf 303139) (lf 963882481382768716) (lf 972886377069330468) (lf 303139)) (node (lf 113813212455051) (lf 7527172387765978988572) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726091) (lf 9150512914241415659596) (lf 15906726091) (lf 15906726091)) (node (lf 3391829) (lf 1098959680723648520) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 846770192460890120) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 131952334995540) (lf 1098976173398310950) (lf 90067113590792198824411146)) (node (lf 51132458688525) (lf 8043744272225569259548) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 981902372551442516) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 1080971122617221136) (lf 1098955282677268492) (lf 42334217805837)) (node (lf 33538661834789) (lf 7379562399781945344016) (lf 1062957271447273528) (lf 33538661834789)) (node (lf 133605361344659) (lf 1080983764853276716) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872496543863466033208) (lf 972854491702034444) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83418980840616371656237060) (lf 109964249595948) (lf 1062930883167944724) (lf 83418980840616371656237060)) (node (lf 35738222026805) (lf 918829986595848216) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398278219) (lf 1080962874132299828) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211529) (lf 801734198536060970) (lf 3211529) (lf 3211529))) (node (node (lf 121508719730837) (lf 900822190994817082) (lf 9003001981259928535060) (lf 121508719730837)) (node (lf 1026930679425286276) (lf 918820090991181852) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 918839882737614912) (lf 1990819) (lf 1990819)) (node (lf 3277113) (lf 990902975072010314) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 129749620293640) (lf 1409359877)) (node (lf 59926403915789) (lf 819734300642705424) (lf 9002812842170206535722) (lf 59926403915789)) (node (lf 130305886871693) (lf 98961684070444) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974511) (lf 107764958093380) (lf 1974511) (lf 1974511))) (node (node (lf 918820095555379332) (lf 112163272884248) (lf 6936777489418304241676) (lf 918820095555379332)) (node (lf 103915996995733) (lf 918813494458548240) (lf 1098999263142838328) (lf 103915996995733)) (node (lf 51133264076869) (lf 7600959373956556062766) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846250203) (lf 891817739512496148) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 878300895061114926) (lf 9002776801278559600660) (lf 14429905047)) (node (lf 12685107381) (lf 100061195714584) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 7896071254737473241142) (lf 1810525) (lf 1810525)) (node (lf 3293461) (lf 882810542271004722) (lf 3293461) (lf 3293461))) (node (node (lf 778263) (lf 927847087293972544) (lf 97860293378084) (lf 778263)) (node (lf 8486466154191170060422) (lf 810733700471226396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 8855419045659984740416) (lf 7986798631) (lf 7986798631)) (node (lf 3195205) (lf 1098997069152944216) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 1098986069003108360) (lf 13355835527)) (node (lf 1433745) (lf 702640712344371216) (lf 9002893906963499352106) (lf 1433745)) (node (lf 131405532717255) (lf 1080966172666970156) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 107764957872136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 819744752848519196) (lf 8707709956493916209164) (lf 1187857)) (node (lf 135801968418967) (lf 9150548910053085855760) (lf 9002902928456405270596) (lf 135801968418967)) (node (lf 103367511432038939215052822) (lf 819754093865517108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 137454792966332) (lf 105015977410596) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 6107144219) (lf 1080971124630487086) (lf 1062930883168108564) (lf 6107144219)) (node (lf 1581121) (lf 918844280247222296) (lf 1581121) (lf 1581121)) (node (lf 1810589) (lf 8855401025763917086774) (lf 1810589) (lf 1810589)) (node (lf 3440927) (lf 882810542942093372) (lf 3440927) (lf 3440927))) (node (node (lf 2214830097) (lf 109964249694280) (lf 891816085010481188) (lf 2214830097)) (node (lf 14564270279) (lf 7896044218846057807900) (lf 14564270279) (lf 14564270279)) (node (lf 2040049) (lf 1080973869248577608) (lf 2040049) (lf 2040049)) (node (lf 3342667) (lf 990868890009567240) (lf 3342667) (lf 3342667)))) (node (node (node (lf 5033517067) (lf 878304191582781456) (lf 7748299120674179547148) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 7379508356586416799760) (lf 7969939293626715226162) (lf 92487031319405306755432466)) (node (lf 7583932433) (lf 1117002666804314156) (lf 7583932433) (lf 7583932433)) (node (lf 8121147447) (lf 105012755988492) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1080953531236483100) (lf 8117513225325939146764) (lf 14161191059)) (node (lf 1531963) (lf 1080949679992307736) (lf 7969903275824812474438) (lf 1531963)) (node (lf 66526426882133) (lf 9150449850652492824628) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023615) (lf 93464864047142) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569869) (lf 1116999922052169780) (lf 9002893894868871446548) (lf 51131384569869)) (node (lf 1663171) (lf 1080977167783411736) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 8855355991966666555450) (lf 942183) (lf 942183)) (node (lf 3244331) (lf 972885278027612228) (lf 3244331) (lf 3244331))) (node (node (lf 1400995) (lf 1080976071694614604) (lf 1098989367538040868) (lf 1400995)) (node (lf 120410416439435) (lf 8043681221830785957916) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 1117004865827668044) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 3758391304) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 846774590507466760) (lf 1138823)) (node (lf 1053944579064422562) (lf 981902377450422358) (lf 129749620293670) (lf 1053944579064422562)) (node (lf 5167947789) (lf 9150566931048665137180) (lf 5167947789) (lf 5167947789)) (node (lf 16175194347) (lf 1117012562409111636) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017453136196747268) (lf 10939105304) (lf 1062926485121449996) (lf 81000834017453136196747268)) (node (lf 64324987412517) (lf 7896071233846752313360) (lf 990900775847247928) (lf 64324987412517)) (node (lf 1089990970752647314) (lf 7527082325669036064814) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554777) (lf 1098983321835044876) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85771907383428) (lf 113260637044780) (lf 882786895388786708) (lf 85771907383428)) (node (lf 33539064504349) (lf 900818886352863256) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584825608357357895706) (lf 9150548929844295155764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 846770194809847850) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 927843788759089210) (lf 103358119854116) (lf 8117414157133615939732)) (node (lf 98531217821735768226848834) (lf 981870486713892892) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 9150503900445091135552) (lf 7315693637) (lf 7315693637)) (node (lf 3473723) (lf 972892981051457618) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 909830483788398600) (lf 2483134469)) (node (lf 11068532865973856010252) (lf 927820693310210064) (lf 972870983906426922) (lf 11068532865973856010252)) (node (lf 130306960629901) (lf 864791188308672556) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679219) (lf 134153237332063) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239499) (lf 13086916632) (lf 882782497342423052) (lf 3154239499)) (node (lf 103366241173652) (lf 9150503874056812068880) (lf 7969876248729490063420) (lf 103366241173652)) (node (lf 48933972254741) (lf 918829987132964910) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846332125) (lf 945837291984273428) (lf 16846332125) (lf 16846332125))) (node (node (lf 31337759301641) (lf 878304193596047406) (lf 7305712375291212873748) (lf 31337759301641)) (node (lf 12953559197) (lf 864793387331960856) (lf 12953559197) (lf 12953559197)) (node (lf 51132995575837) (lf 7527172402059630149686) (lf 51132995575837) (lf 51132995575837)) (node (lf 3424537) (lf 1062954527366152242) (lf 3424537) (lf 3424537))) (node (node (lf 1319063) (lf 963875884313002048) (lf 972875381952888868) (lf 1319063)) (node (lf 48933166964805) (lf 7084369465202851627036) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892551) (lf 918844280784126024) (lf 1892551) (lf 1892551)) (node (lf 3342661) (lf 1098999268176199772) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852209157) (lf 734172510832263184) (lf 972888576092618760) (lf 40133852209157)) (node (lf 1581201) (lf 9150287701274697891856) (lf 9002902914162754109482) (lf 1581201)) (node (lf 113813011087502) (lf 927847081589604396) (lf 113813011087502) (lf 113813011087502)) (node (lf 112434528969722038816768052) (lf 111057050353672) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956877) (lf 864780749122306076) (lf 7969876222341210996748) (lf 9731956877)) (node (lf 135252682399894) (lf 85764859985944) (lf 9002920942854914785348) (lf 135252682399894)) (node (lf 135804250415303) (lf 7084387492795500675124) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056879) (lf 111063492804644) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 878304193998700596) (lf 7453331363877431509012) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 981894675969933336) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778319) (lf 7527136375461634375738) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 972882535489667132) (lf 3178789) (lf 3178789))) (node (node (lf 4362346513) (lf 1080973872671359048) (lf 1098981670956531748) (lf 4362346513)) (node (lf 50033081294923) (lf 7379562406379015110684) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 9150548940839411433544) (lf 1925227) (lf 1925227)) (node (lf 3260753) (lf 81367618715656) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13624254603) (lf 900827137522073616) (lf 9002677717688710758412) (lf 13624254603)) (node (lf 102816619585683) (lf 7896017190651223769104) (lf 9003074055346641010738) (lf 102816619585683)) (node (lf 12396716463577138528272) (lf 981896874993221676) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16712130791) (lf 860285394758287372) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 95668450738220) (lf 8707854071681992327180) (lf 14161240211)) (node (lf 94902964506261946789871642) (lf 102258474057752) (lf 8707836095766389784658) (lf 94902964506261946789871642)) (node (lf 66526426882073) (lf 8043681235024925491252) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658034753) (lf 107764957872166) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 878307492667850806) (lf 7748542319452104507412) (lf 85837127663781805736280076)) (node (lf 55531042054213) (lf 131948912214040) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925349) (lf 1080966172667183162) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 1062957271447494724) (lf 3359023) (lf 3359023))) (node (node (lf 10773348923200854310916) (lf 113260637093966) (lf 990910671452045348) (lf 10773348923200854310916)) (node (lf 8634004080183119200394) (lf 918820091528314908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 8855419052257054507084) (lf 1941613) (lf 1941613)) (node (lf 3211609) (lf 115454224138248) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 3758407688) (lf 90117)) (node (lf 56628540137479) (lf 981897981551394894) (lf 801734195516096550) (lf 56628540137479)) (node (lf 6241755211) (lf 927827290783072284) (lf 6241755211) (lf 6241755211)) (node (lf 13429720636300764741676) (lf 1080977167783460942) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624500363) (lf 89619862028304) (lf 846753699786424332) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 819734302656217104) (lf 1062952873400696888) (lf 8929061900174174208146)) (node (lf 102158438020456222141603906) (lf 1117005965339246636) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 882782499154460684) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190509587) (lf 100066497314860) (lf 81367618846740) (lf 46731190509587)) (node (lf 138001394393267) (lf 5637505048) (lf 9003002018643323879512) (lf 138001394393267)) (node (lf 12691760790363645214744) (lf 8855355988668131672116) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3219847) (lf 118760074313766) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186381) (lf 963877534855512118) (lf 8117513229723985657876) (lf 103914386186381)) (node (lf 97926681115941660810297348) (lf 1117012562409111576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 7600959383852160712768) (lf 1990887) (lf 1990887)) (node (lf 3227955) (lf 990900776048754758) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1335435) (lf 3441009) (lf 103358120001544) (lf 1335435)) (node (lf 24741897609229) (lf 1117012565295038554) (lf 1098993765584617510) (lf 24741897609229)) (node (lf 51132458639373) (lf 95663149137964) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 9150666044325327929434) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787525) (lf 102265520603160) (lf 7305676342096147333132) (lf 112709673787525)) (node (lf 31339638464533) (lf 7600959357463881646096) (lf 972892974139195448) (lf 31339638464533)) (node (lf 48933972369429) (lf 7084387489496965791790) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255135803) (lf 860285395295158292) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 119857706909740) (lf 765693304271880212) (lf 1237015)) (node (lf 33538661785629) (lf 1080962874132037656) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510733373595) (lf 837769591886659638) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375377) (lf 972882534281707562) (lf 3375377) (lf 3375377))) (node (node (lf 270359) (lf 981886984287633466) (lf 846770192460890148) (lf 270359)) (node (lf 127007486189767) (lf 7379481341585722294300) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941733) (lf 9150512907644345892928) (lf 1941733) (lf 1941733)) (node (lf 3408193) (lf 1062964968028889170) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 1098981670956531720) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 1116971880478343184) (lf 7969840210036866383914) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 1080963973643681836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 12818087944) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 136350381572120) (lf 1062926485121597452) (lf 11745239183)) (node (lf 1499191) (lf 9150512881256066826256) (lf 8707773033276978577468) (lf 1499191)) (node (lf 64327135043605) (lf 981880382318870574) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443613405) (lf 1062930883168428052) (lf 16443613405) (lf 16443613405))) (node (node (lf 48932092846089) (lf 918841538044854318) (lf 846758097833099284) (lf 48932092846089)) (node (lf 516155) (lf 918839882200645656) (lf 516155) (lf 516155)) (node (lf 1810651) (lf 9150503894947532996662) (lf 1810651) (lf 1810651)) (node (lf 3391773) (lf 111063492804664) (lf 3391773) (lf 3391773))) (node (node (lf 1564827) (lf 1116998271643877440) (lf 108856349229092) (lf 1564827)) (node (lf 5973286981) (lf 8855256896282189807644) (lf 5973286981) (lf 5973286981)) (node (lf 2040039) (lf 927851480038883400) (lf 2040039) (lf 2040039)) (node (lf 3293511) (lf 76968364179464) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205143287027277830) (lf 783715955024183312) (lf 1098997064119549960) (lf 9740205143287027277830)) (node (lf 1466419) (lf 79170474704912) (lf 972875381952938034) (lf 1466419)) (node (lf 7583948877) (lf 1116998268757737516) (lf 7583948877) (lf 7583948877)) (node (lf 16712114405) (lf 120952655151112) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570207763) (lf 918841536836894748) (lf 9002902897670079692812) (lf 5570207763)) (node (lf 66524816023607) (lf 864776894657298456) (lf 8117540277710028996676) (lf 66524816023607)) (node (lf 1108004270019068102) (lf 7379562419573154644020) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 974943) (lf 120959097602084) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 927840490224205876) (lf 9002857866071852417044) (lf 14698373275)) (node (lf 1597507) (lf 963882476215304216) (lf 1597507) (lf 1597507)) (node (lf 1802400) (lf 8855301948771138011194) (lf 1802400) (lf 1802400)) (node (lf 3326245) (lf 891820491177246788) (lf 3326245) (lf 3326245))) (node (node (lf 1319057) (lf 927853686511222860) (lf 990899676335603748) (lf 1319057)) (node (lf 99740291233317385788735498) (lf 8043645193033766928412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 7896134317226884448332) (lf 7181262891) (lf 7181262891)) (node (lf 3277139) (lf 972858889278226440) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155659) (lf 3293533) (lf 134148203528200) (lf 155659)) (node (lf 1400875) (lf 117658683621460) (lf 891806189405683750) (lf 1400875)) (node (lf 59928551710789) (lf 9150512887853136592924) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177933) (lf 9150548944137946316878) (lf 16175177933) (lf 16175177933))) (node (node (lf 42333143965709) (lf 981874338628845584) (lf 945832893064970252) (lf 42333143965709)) (node (lf 31339638579237) (lf 7379535378184181071888) (lf 945863679390810168) (lf 31339638579237)) (node (lf 102158438020456222074355730) (lf 136347495596076) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 945860934504169484) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 107214866432044) (lf 945837291111481364) (lf 46732801187861)) (node (lf 9224227824150619963546) (lf 810743593928343576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 8855364995867386429492) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 134153237332006) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 1080971125167358006) (lf 8707836061681529323540) (lf 121506840682637)) (node (lf 1026932878649893058) (lf 837755296490553372) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925315) (lf 8855337980866691924032) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 945866978798223434) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 115454224302088) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 702640708586242064) (lf 7231925411090868355114) (lf 59926403964941)) (node (lf 112713566560397) (lf 864790088797028396) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 12818571300) (lf 1974385) (lf 1974385))) (node (node (lf 918813498284261508) (lf 109962102112280) (lf 8707628891700623392780) (lf 918813498284261508)) (node (lf 64325524299813) (lf 8855337954478412857360) (lf 1062968266563715128) (lf 64325524299813)) (node (lf 64327135158341) (lf 864786791604420654) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056379) (lf 846758100181942292) (lf 2056379) (lf 2056379))) (node (node (lf 12282159251) (lf 136350381572140) (lf 7453250299084138692628) (lf 12282159251)) (node (lf 106115557187741) (lf 900819985864507416) (lf 106115557187741) (lf 106115557187741)) (node (lf 1126020867820241050) (lf 7527136373262611120182) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3490065) (lf 1098971775352168490) (lf 3490065) (lf 3490065))) (node (node (lf 221199) (lf 900827140743299136) (lf 972870983906312228) (lf 221199)) (node (lf 8486466157489772093634) (lf 6862999529118679597084) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906676933) (lf 1116998268757901376) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 990910671653404760) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 972885277557686280) (lf 2617319431)) (node (lf 131403384971407) (lf 7379400270195359711248) (lf 7748515309948968140842) (lf 131403384971407)) (node (lf 5302214671) (lf 918836583665713196) (lf 5302214671) (lf 5302214671)) (node (lf 16846315731) (lf 105015306240008) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 878297595318222876) (lf 7748479264659274694668) (lf 11745222791)) (node (lf 30239992635415) (lf 1116971880478834704) (lf 9002983988851651575868) (lf 30239992635415)) (node (lf 48934106587207) (lf 6863008549512073887796) (lf 48934106587207) (lf 48934106587207)) (node (lf 137455329968348) (lf 105014769303588) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 84628054252200188107210760) (lf 107214061338670) (lf 945837291111645204) (lf 84628054252200188107210760)) (node (lf 1564859) (lf 981890277923356696) (lf 1564859) (lf 1564859)) (node (lf 14832853149) (lf 981884780365381686) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 129755190755384) (lf 3522845) (lf 3522845))) (node (node (lf 855771900466610318) (lf 927851485340483656) (lf 129749620293668) (lf 855771900466610318)) (node (lf 12101460469257547055112) (lf 7527109337371195686940) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2040037) (lf 9150512912042392404040) (lf 2040037) (lf 2040037)) (node (lf 3195211) (lf 846753699786227720) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1812045835) (lf 819744752043212816) (lf 666609714423037964) (lf 1812045835)) (node (lf 92484965266054652776169490) (lf 783705505637187600) (lf 9002893911361545863218) (lf 92484965266054652776169490)) (node (lf 7583948817) (lf 963880277192015916) (lf 7583948817) (lf 7583948817)) (node (lf 1117027414004498612) (lf 134148203995144) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 8707773006888699510796) (lf 10134659219)) (node (lf 66524279119897) (lf 85767544340504) (lf 9003002007648207601732) (lf 66524279119897)) (node (lf 1108003719927611542) (lf 7896071253637961613364) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056431) (lf 134153237332004) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 1080962877555081268) (lf 7969876226739257507860) (lf 33537050976269)) (node (lf 680003) (lf 113255335444504) (lf 680003) (lf 680003)) (node (lf 942181) (lf 8855337977568157040698) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 945863686705791044) (lf 3309863) (lf 3309863))) (node (node (lf 319523) (lf 963882483530252364) (lf 1062958370958917668) (lf 319523)) (node (lf 129207314784459) (lf 7600959364060951412764) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726059) (lf 963882476215369804) (lf 15906726059) (lf 15906726059)) (node (lf 3424597) (lf 2550431752) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 882798990016725000) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 131954482479188) (lf 103358120001574) (lf 90068884532266470469812234)) (node (lf 59928551710733) (lf 8855401011470265925660) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211023) (lf 1080981565829988436) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000833945388945089052676) (lf 1116982327450206224) (lf 765688905285812236) (lf 81000833945388945089052676)) (node (lf 33538661834773) (lf 7527136352371890192400) (lf 1098986069003108408) (lf 33538661834773)) (node (lf 1089990970954113218) (lf 1117012562409111596) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259286072) (lf 990868890211549196) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 99516339626131) (lf 112161125400620) (lf 1098959680723779604) (lf 99516339626131)) (node (lf 35738222026797) (lf 95663149137944) (lf 35738222026797) (lf 35738222026797)) (node (lf 67626072694811) (lf 1116991671688134708) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227913) (lf 105014769418282) (lf 3227913) (lf 3227913))) (node (node (lf 121508719730829) (lf 900827140340645946) (lf 9003074038853966594068) (lf 121508719730829)) (node (lf 1026932878448541828) (lf 927827290380140572) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 7896125303430559924288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 1062960575552520266) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3342709) (lf 134148203675656) (lf 2483101701)) (node (lf 59927477723149) (lf 864770297587499024) (lf 846770192461004842) (lf 59927477723149)) (node (lf 130306960629957) (lf 1080962874132037676) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974509) (lf 115461539487826) (lf 1974509) (lf 1974509))) (node (node (lf 1171471) (lf 113260637044760) (lf 8707664920497642422284) (lf 1171471)) (node (lf 134702859460787) (lf 7896125277042280857616) (lf 1099008059235991608) (lf 134702859460787)) (node (lf 64327672078421) (lf 900815588623450158) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846250171) (lf 909832138022010900) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 819750800632234030) (lf 801722101290909716) (lf 963870385950048390)) (node (lf 12685107357) (lf 981884780365135896) (lf 12685107357) (lf 12685107357)) (node (lf 51133398294605) (lf 8043645207327418089526) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326229) (lf 882803389875388466) (lf 3326229) (lf 3326229))) (node (node (lf 778255) (lf 927848738507571264) (lf 846774590507466788) (lf 778255)) (node (lf 8486466157489704943750) (lf 7896017197248293535772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 9150566950839874437184) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 1098997064119607384) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 89619861889040) (lf 945864778902454280) (lf 13355901063)) (node (lf 1974447) (lf 7895909104260166680592) (lf 7748524317148222898218) (lf 1974447)) (node (lf 113813078204559) (lf 1116994970222805036) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 107758515421192) (lf 2007157) (lf 2007157))) (node (node (lf 1140973577) (lf 878301993364799516) (lf 9002857861673805905932) (lf 1140973577)) (node (lf 104465887019158) (lf 8855419019271705673744) (lf 7748542345840383574084) (lf 104465887019158)) (node (lf 119311441748167) (lf 7896026217641687826484) (lf 119311441748167) (lf 119311441748167)) (node (lf 134156258083004) (lf 107764957872164) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 3959644179) (lf 1116988376039227438) (lf 1098959680723943444) (lf 3959644179)) (node (lf 70922862534689) (lf 927851479636181016) (lf 70922862534689) (lf 70922862534689)) (node (lf 14832738461) (lf 9150566945342316298294) (lf 14832738461) (lf 14832738461)) (node (lf 3473695) (lf 882808887433527356) (lf 3473695) (lf 3473695))) (node (node (lf 4362346525) (lf 963880284506996808) (lf 909830483788398628) (lf 4362346525)) (node (lf 14564270277) (lf 8043618171436002656284) (lf 14564270277) (lf 14564270277)) (node (lf 1974473) (lf 1117002666804412488) (lf 1974473) (lf 1974473)) (node (lf 3178833) (lf 1062926485121237000) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9597722763) (lf 864780748316999696) (lf 7969660049559096819724) (lf 9597722763)) (node (lf 102816619602099) (lf 7527082309176361648144) (lf 9002956961756329164850) (lf 102816619602099)) (node (lf 7583899665) (lf 927853678659469356) (lf 7583899665) (lf 7583899665)) (node (lf 7986896951) (lf 76972189581324) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013723795) (lf 1080971123422527516) (lf 9002956940865608237068) (lf 12013723795)) (node (lf 33539064487979) (lf 1116978477548142616) (lf 8707773038774536716358) (lf 33539064487979)) (node (lf 48934106603545) (lf 7527172400960118521908) (lf 48934106603545) (lf 48934106603545)) (node (lf 1958079) (lf 105015306240038) (lf 1958079) (lf 1958079))) (node (node (lf 85835946946058649289785356) (lf 837769597188259894) (lf 7748524305053594992660) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 1117005965339246616) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 9150503897146556252218) (lf 942187) (lf 942187)) (node (lf 3375405) (lf 990899682979577924) (lf 3375405) (lf 3375405))) (node (node (lf 1466531) (lf 1080976073842098252) (lf 972892974139195428) (lf 1466531)) (node (lf 129206509461643) (lf 8855337961075482624028) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 8043744298613848326220) (lf 16846250155) (lf 16846250155)) (node (lf 3490135) (lf 103358119837704) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 882803388063301640) (lf 1204359)) (node (lf 1053937981793255562) (lf 981902379597906006) (lf 882808885621522470) (lf 1053937981793255562)) (node (lf 7315628109) (lf 9150666010240467468316) (lf 7315628109) (lf 7315628109)) (node (lf 16175194343) (lf 1117024657037197396) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000834017453136398098436) (lf 95668450738200) (lf 6567806579146423091212) (lf 81000834017453136398098436)) (node (lf 64324987412501) (lf 8043645186436697161744) (lf 1062958370958917688) (lf 64324987412501)) (node (lf 8929206034056095482002) (lf 810743596075876398) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130777) (lf 1098955282677751820) (lf 16712130777) (lf 16712130777))) (node (node (lf 98966516703378) (lf 113262784528428) (lf 945837291111497748) (lf 98966516703378)) (node (lf 33539064438813) (lf 918833285130780696) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733439179) (lf 9150566944242804670516) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195149) (lf 882810541734133802) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939724) (lf 927848738104918074) (lf 108856349081636) (lf 8117414157133615939724)) (node (lf 98530627489893313900199942) (lf 1080949679992438812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 927847081992372288) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 972892974609006674) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 945859281344233480) (lf 4630618117)) (node (lf 1433647) (lf 79170474541072) (lf 990885382684344362) (lf 1433647)) (node (lf 1062970472097464516) (lf 918834384642424876) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986896947) (lf 105012755791880) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154239495) (lf 117658683621400) (lf 909804095509299212) (lf 3154239495)) (node (lf 134153036538034) (lf 927820693713305616) (lf 8707746011679214305340) (lf 134153036538034)) (node (lf 64327403610133) (lf 8855355985369596788782) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846332093) (lf 972882532805312532) (lf 16846332093) (lf 16846332093))) (node (node (lf 31337759285257) (lf 864786796906020910) (lf 7748434233061047418900) (lf 31337759285257)) (node (lf 12685058205) (lf 918836583665713176) (lf 12685058205) (lf 12685058205)) (node (lf 1567303803656110156) (lf 8043681236124437119030) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3473689) (lf 1098983324385181746) (lf 3473689) (lf 3473689))) (node (node (lf 1319055) (lf 963877535526600768) (lf 1062947375842476068) (lf 1319055)) (node (lf 40136939708425) (lf 7379517370382741323804) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 7896125307828606435400) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 1098999263142862940) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852274697) (lf 702640711203520528) (lf 972892974139195400) (lf 40133852274697)) (node (lf 1974465) (lf 864770297587662864) (lf 8117477213021594533930) (lf 1974465)) (node (lf 130855776895118) (lf 105558753935404) (lf 130855776895118) (lf 130855776895118)) (node (lf 13724904574675183108148) (lf 115461539381256) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10805715085) (lf 878307490923020316) (lf 8117450174931155845132) (lf 10805715085)) (node (lf 35737953558581) (lf 783712100156669976) (lf 7969939303522319876164) (lf 35737953558581)) (node (lf 119311441649815) (lf 7379535397975390371892) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056863) (lf 111057050353700) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 864790095440904244) (lf 7748479269057321205780) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 1080973869248479256) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 14832836769) (lf 7600923351756606799930) (lf 14832836769) (lf 14832836769)) (node (lf 3195173) (lf 990896933999181884) (lf 3195173) (lf 3195173))) (node (node (lf 10805813393) (lf 1080973874818842696) (lf 891820483057057828) (lf 10805813393)) (node (lf 99740291233317385855918146) (lf 7527136358968959959068) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 8855419050058031251528) (lf 7315742795) (lf 7315742795)) (node (lf 3342673) (lf 846758097832804360) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11476787339) (lf 918823943845543952) (lf 76968364376076) (lf 11476787339)) (node (lf 133603213631667) (lf 8043591143241168617488) (lf 882808885621522488) (lf 133603213631667)) (node (lf 1513271052682723344) (lf 1080976068271767596) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16712130775) (lf 105012756152332) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 107214061027372) (lf 9003001976861882023948) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 105557411594264) (lf 9002984000946279481426) (lf 94905178124558541550665754)) (node (lf 66526426865737) (lf 8855337974269622157364) (lf 66526426865737) (lf 66526426865737)) (node (lf 8657969217) (lf 107758515421222) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663780156267462668) (lf 900827140072210486) (lf 7969903248337021779988) (lf 85837127663780156267462668)) (node (lf 46734143692805) (lf 136347495596056) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990885) (lf 8043744288718243676218) (lf 1990885) (lf 1990885)) (node (lf 3408175) (lf 1098986074036666436) (lf 3408175) (lf 3408175))) (node (node (lf 10773348927598900822020) (lf 113262784577614) (lf 1062968266563715108) (lf 10773348927598900822020)) (node (lf 8634058123378647646346) (lf 7896125283639350624284) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722662957) (lf 9150566957436944203852) (lf 62129722662957) (lf 62129722662957)) (node (lf 3277145) (lf 118753161674760) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 107756703236104) (lf 155653)) (node (lf 10846928735012479320070) (lf 1080977173353726030) (lf 93462246801446) (lf 10846928735012479320070)) (node (lf 7315497035) (lf 7896134290838605381660) (lf 7315497035) (lf 7315497035)) (node (lf 16175177963) (lf 1117005965339295822) (lf 16175177963) (lf 16175177963))) (node (node (lf 7453250302387237781643) (lf 107212048072720) (lf 882782497342259212) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 7896026197850478526480) (lf 1098981670956531768) (lf 8929061901273685835922)) (node (lf 102157552558725185994768402) (lf 117653516222508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 891817738975625228) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 100060054863916) (lf 846758097832935444) (lf 29139004497941)) (node (lf 138001394393259) (lf 119852807585816) (lf 9003074076237361938520) (lf 138001394393259)) (node (lf 14564384969) (lf 9150503893848021368884) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 120959097602086) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 981884785264377910) (lf 8707809040083765051412) (lf 121506572230797)) (node (lf 97926681115943859833552900) (lf 1117024657037197336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 900825484228100160) (lf 1892547) (lf 1892547)) (node (lf 3277107) (lf 1062958376529264710) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597579) (lf 3457393) (lf 107756703383560) (lf 1597579)) (node (lf 59926403964965) (lf 1117012567442522202) (lf 1098997064119549990) (lf 59926403964965)) (node (lf 59928551661581) (lf 1080959575597105196) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 12818571272) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479126669) (lf 107214866432024) (lf 7453250294686092181516) (lf 112710479126669)) (node (lf 64325255864357) (lf 900799095949033488) (lf 990907372917112888) (lf 64325255864357)) (node (lf 51132995625029) (lf 7379562416274619760686) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056435) (lf 81368088772628) (lf 2056435) (lf 2056435))) (node (node (lf 3691192343) (lf 119859854393388) (lf 6936741465019331723284) (lf 3691192343)) (node (lf 11658630518499585720364) (lf 1116991671687872536) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 138003407855819) (lf 8855274924974350483510) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408145) (lf 990896932791222314) (lf 3408145) (lf 3408145))) (node (node (lf 270351) (lf 1080971125435793466) (lf 882798990016725028) (lf 270351)) (node (lf 113812943986823) (lf 7527055294175667142684) (lf 113812943986823) (lf 113812943986823)) (node (lf 2007269) (lf 963875879145603136) (lf 2007269) (lf 2007269)) (node (lf 3440961) (lf 1098993770618060882) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 891820483057057800) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 702640709660016656) (lf 8707709972986590625834) (lf 11142328850567594819598)) (node (lf 1062970472097415308) (lf 1116992771199516716) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443662515) (lf 6375637000) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 136352529055768) (lf 1098955282677432332) (lf 13892722831)) (node (lf 31339772796967) (lf 963849490866536464) (lf 7969939299124273365052) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 1080959575597416494) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443613373) (lf 1098983322371915796) (lf 16443613373) (lf 16443613373))) (node (node (lf 84626873552489231146975240) (lf 927837191689322542) (lf 882786895388934164) (lf 84626873552489231146975240)) (node (lf 516151) (lf 927847081589604376) (lf 516151) (lf 516151)) (node (lf 14832853149) (lf 8043708257722201391158) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 115461539381304) (lf 3440925) (lf 3440925))) (node (node (lf 1237135) (lf 1116999922857476160) (lf 111055640920100) (lf 1237135)) (node (lf 4899512329) (lf 9150404801462079504412) (lf 4899512329) (lf 4899512329)) (node (lf 1892553) (lf 7896134315027861192776) (lf 1892553) (lf 1892553)) (node (lf 3342663) (lf 765688905285599240) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205143287027277828) (lf 878297594512916496) (lf 1098999263142838280) (lf 9740205143287027277828)) (node (lf 32439284441139) (lf 981863889644126224) (lf 1062947375842525234) (lf 32439284441139)) (node (lf 5302231057) (lf 918844280247222316) (lf 5302231057) (lf 5302231057)) (node (lf 16712114357) (lf 129755190755336) (lf 16712114357) (lf 16712114357))) (node (node (lf 3422740499) (lf 927831143905607708) (lf 7748542315054057996300) (lf 3422740499)) (node (lf 66524279136281) (lf 900805692213133336) (lf 8707836088069808390212) (lf 66524279136281)) (node (lf 972895731106496662) (lf 7527136372163099492404) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 909407) (lf 120952655151140) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 927848737702264884) (lf 7305793440084505690132) (lf 8043618171440365453450)) (node (lf 565315) (lf 981896874993221656) (lf 565315) (lf 565315)) (node (lf 1769632) (lf 9150449853951027707962) (lf 1769632) (lf 1769632)) (node (lf 3162407) (lf 891820484734795844) (lf 3162407) (lf 3162407))) (node (node (lf 1581217) (lf 112161125466188) (lf 1062957271447273508) (lf 1581217)) (node (lf 120410416455883) (lf 8855301932278463594524) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960235) (lf 8043708269816829296716) (lf 16040960235) (lf 16040960235)) (node (lf 3293523) (lf 990873288056143880) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342685) (lf 801734195516096520) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 117660831105108) (lf 1062942977795899430) (lf 32438747504683)) (node (lf 42336231399437) (lf 1080949679992766492) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 9150566958536455831630) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217707533) (lf 981891930814890000) (lf 972854491231846412) (lf 42334217707533)) (node (lf 31339638579221) (lf 7527109330774125920272) (lf 972885277557686328) (lf 31339638579221)) (node (lf 133605361377491) (lf 981902372551442476) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515480) (lf 945832893937762316) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 83418980840614172431630340) (lf 105564055535660) (lf 972858889278357524) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 864786790262095896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354006221000) (lf 9150512901047276126260) (lf 136354006221000) (lf 136354006221000)) (node (lf 3350935) (lf 134148203995174) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 1116999922186387510) (lf 9002983966861419020308) (lf 103914386137229)) (node (lf 918844288368394372) (lf 864776894657429532) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925283) (lf 9150485886046581620800) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 972888583004946506) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3228021) (lf 118753161838600) (lf 1089541)) (node (lf 33538124849165) (lf 79167790186512) (lf 7305712387385840779306) (lf 33538124849165)) (node (lf 130306960629963) (lf 900818886352863276) (lf 130306960629963) (lf 130306960629963)) (node (lf 1657395039200723052) (lf 105015306608690) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 918820095555379338) (lf 109964249595928) (lf 9002776796880513089548) (lf 918820095555379338)) (node (lf 64325524299797) (lf 9150485859658302554128) (lf 1098997064119550008) (lf 64325524299797)) (node (lf 46734814781461) (lf 8043645202929371578414) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315739) (lf 882810540257738772) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 136352529055788) (lf 7748398204264028389396) (lf 14429642899)) (node (lf 12953559227) (lf 918834384642424856) (lf 12953559227) (lf 12953559227)) (node (lf 1126020867820175514) (lf 7600923349557583544374) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3178773) (lf 105015306289202) (lf 3178773) (lf 3178773))) (node (node (lf 778267) (lf 918839888039215168) (lf 1062942977795899428) (lf 778267)) (node (lf 7896134315035445444742) (lf 7084360458003596869660) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547845) (lf 8043744292016778559552) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 1062968272133914712) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 990899676335603720) (lf 4764803079)) (node (lf 1071961176664260750) (lf 7526974222785304559632) (lf 7969876238833885413418) (lf 1071961176664260750)) (node (lf 7449731143) (lf 927843783054671916) (lf 7449731143) (lf 7449731143)) (node (lf 16846315699) (lf 12818251784) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 810737553593761820) (lf 7969840193544191967244) (lf 13892706439)) (node (lf 65424633258023) (lf 8043744265628499492880) (lf 7748524331441874059332) (lf 65424633258023)) (node (lf 103366625961301253300994070) (lf 7084369478396991160372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 137455329968316) (lf 105015306240036) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 1269787) (lf 963865988708352046) (lf 972858889278521364) (lf 1269787)) (node (lf 1564855) (lf 1080969471201902616) (lf 1564855) (lf 1564855)) (node (lf 1810637) (lf 1080963973643927606) (lf 1810637) (lf 1810637)) (node (lf 3359007) (lf 134153237332024) (lf 3359007) (lf 3359007))) (node (node (lf 1318945) (lf 927851487487967304) (lf 134148203675684) (lf 1318945)) (node (lf 119310502125765) (lf 7600896313666168111132) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876169) (lf 963880277192114248) (lf 1876169) (lf 1876169)) (node (lf 3244363) (lf 882782497342062600) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2885787659) (lf 878301992559493136) (lf 6936642381429482881036) (lf 2885787659)) (node (lf 92487031319406406334308386) (lf 8043564121643404345360) (lf 9002902918560800620594) (lf 92487031319406406334308386)) (node (lf 7583932489) (lf 981894675969933356) (lf 7583932489) (lf 7583932489)) (node (lf 2023543) (lf 860268902083624972) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 981874339434151964) (lf 9002920912068589207564) (lf 10403094675)) (node (lf 66524816023577) (lf 963856087935844376) (lf 9003074065242245660740) (lf 66524816023577)) (node (lf 1777753) (lf 8043645206227906461748) (lf 1777753) (lf 1777753)) (node (lf 2056383) (lf 134148203995172) (lf 2056383) (lf 2056383))) (node (node (lf 51129237020685) (lf 1080971125033140276) (lf 8117450179329202356244) (lf 51129237020685)) (node (lf 1614019) (lf 963883575726948376) (lf 1614019) (lf 1614019)) (node (lf 827459) (lf 918836584202731578) (lf 827459) (lf 827459)) (node (lf 3326247) (lf 945863680263340100) (lf 3326247) (lf 3326247))) (node (node (lf 352291) (lf 981896879892283468) (lf 1098987168514752548) (lf 352291)) (node (lf 120410282221707) (lf 900805693018800156) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 981896874993287244) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 93461307228168) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1062942977795899400) (lf 1335429)) (node (lf 129204361715851) (lf 136350381572180) (lf 107756703383590) (lf 129204361715851)) (node (lf 6241755205) (lf 9150548916650155622428) (lf 6241755205) (lf 6241755205)) (node (lf 7584210991) (lf 1117010363385823316) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017446539126980612) (lf 1116999919636250640) (lf 846753699786440716) (lf 81000834017446539126980612)) (node (lf 64325524299827) (lf 7600923328666862616592) (lf 945864778902454328) (lf 64325524299827)) (node (lf 981902380672499858) (lf 1117024657037197356) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710125068344) (lf 1062954524816015372) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 99516339626117) (lf 112155286855724) (lf 81367618863124) (lf 99516339626117)) (node (lf 35738222026781) (lf 819754091852234776) (lf 35738222026781) (lf 35738222026781)) (node (lf 104575551798932480008470554) (lf 8043744285419708792884) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3293449) (lf 93464864161834) (lf 3293449) (lf 3293449))) (node (node (lf 6936696433977169445004) (lf 918836589504331834) (lf 93461307244580) (lf 6936696433977169445004)) (node (lf 1630279) (lf 85767544471580) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 8043699256020504772672) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 1062960569982378058) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 882808885621522440) (lf 4630585349)) (node (lf 11068532865973856059428) (lf 900799095143333904) (lf 882798990016839722) (lf 11068532865973856059428)) (node (lf 121509793800333) (lf 1116991671687872556) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 118760074371160) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 113262784528408) (lf 9002812825677532119052) (lf 3154255887)) (node (lf 134702322573461) (lf 8043699229632225706000) (lf 7305793462074738245692) (lf 134702322573461)) (node (lf 51133264076821) (lf 8855337970971087274030) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846119099) (lf 909808494965243924) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 878301994572759086) (lf 6936777493816350752788) (lf 13745439023113)) (node (lf 106115557138589) (lf 1080963973643681816) (lf 106115557138589) (lf 106115557138589)) (node (lf 51133398294557) (lf 8855301946572114755638) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375385) (lf 972882534818578482) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614215221262) (lf 105564055699520) (lf 882803388063301668) (lf 86441664369572614215221262)) (node (lf 1646665) (lf 8855247889082935050268) (lf 1646665) (lf 1646665)) (node (lf 1958119) (lf 9150666030031676768320) (lf 1958119) (lf 1958119)) (node (lf 3260741) (lf 1062970471157170268) (lf 3260741) (lf 3260741)))) (node (node (node (lf 108861718642823) (lf 89619861536784) (lf 972886377069330440) (lf 108861718642823)) (node (lf 16174817455) (lf 8043483056850111528976) (lf 8117459198623085019178) (lf 16174817455)) (node (lf 131405532684431) (lf 900825483422728236) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528305913909) (lf 108858027065352) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140957193) (lf 837759151358033948) (lf 7453367388276404027404) (lf 1140957193)) (node (lf 135252682399922) (lf 9150566924451595370512) (lf 8117477227315245695044) (lf 135252682399922)) (node (lf 135804250415315) (lf 8855256909476329340980) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056891) (lf 107758515421220) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 819754099167117364) (lf 7231970434992514236436) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 109956800512024) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778331) (lf 9150666024534118629430) (lf 778331) (lf 778331)) (node (lf 3490079) (lf 909832140706365500) (lf 3490079) (lf 3490079))) (node (node (lf 2214797329) (lf 981894680869027912) (lf 972880879511109668) (lf 2214797329)) (node (lf 118760746303684) (lf 8855274910680699322396) (lf 118760746303684) (lf 118760746303684)) (node (lf 2040009) (lf 8043744296414825070664) (lf 2040009) (lf 2040009)) (node (lf 3211601) (lf 81366276538376) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10403029131) (lf 878307490117713936) (lf 8117234002149041668108) (lf 10403029131)) (node (lf 100617462112403) (lf 7600869285471334072336) (lf 9002983983354093436978) (lf 100617462112403)) (node (lf 1513271052682756168) (lf 112155823800364) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 7986667575) (lf 105012756004876) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1116982328255512604) (lf 8707836057283482812428) (lf 14161207443)) (node (lf 32439015923739) (lf 98959536521240) (lf 8117513259410799607882) (lf 32439015923739)) (node (lf 66526426882121) (lf 7600959377255090946100) (lf 66526426882121) (lf 66526426882121)) (node (lf 137455464202430) (lf 12818251814) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 85837127537679366701088780) (lf 878304194132918326) (lf 7969885233938512265236) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 117653516222488) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 8855364999165921312826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 990899676537126980) (lf 3391789) (lf 3391789))) (node (node (lf 10773132750418740527108) (lf 1117004868713644108) (lf 990907372917112868) (lf 10773132750418740527108)) (node (lf 8634058124478226456770) (lf 9150485866255372320796) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15772246187) (lf 8855401037858544992332) (lf 15772246187) (lf 15772246187)) (node (lf 3539287) (lf 107756703219720) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 891810587452260360) (lf 1335431)) (node (lf 1053944578863022218) (lf 1080981571400237142) (lf 945863679390810150) (lf 1053944578863022218)) (node (lf 6241755149) (lf 810743593928343596) (lf 6241755149) (lf 6241755149)) (node (lf 16175194319) (lf 8855419057754612645974) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 107214463729688) (lf 765688906225369100) (lf 86321394720907)) (node (lf 33538930286629) (lf 8855301925681393827856) (lf 1098987168514752568) (lf 33538930286629)) (node (lf 51133264076883) (lf 7084369475098456277038) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712114393) (lf 105013292859412) (lf 16712114393) (lf 16712114393))) (node (node (lf 98966046916740) (lf 10939433004) (lf 972858889278373908) (lf 98966046916740)) (node (lf 35738221977645) (lf 927840484519739416) (lf 35738221977645) (lf 35738221977645)) (node (lf 138003542139091) (lf 9150666023434607001652) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244301) (lf 882798991828877354) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 102265520816186) (lf 129749620146212) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 1116978477548273692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 7896134310629814681664) (lf 7852564549) (lf 7852564549)) (node (lf 3277117) (lf 990907379560972370) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 972880879511109640) (lf 2483200005)) (node (lf 25841409253391) (lf 963849490866044944) (lf 1062942977796014122) (lf 25841409253391)) (node (lf 990904631520952460) (lf 927841584031383596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7718199347) (lf 76972189384712) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 117660831105048) (lf 945832893065134092) (lf 5301985295)) (node (lf 134152566751380) (lf 7896134284241535614992) (lf 9002893916859104002108) (lf 134152566751380)) (node (lf 64327672045637) (lf 9150503890549486485550) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846266589) (lf 990896931314827284) (lf 16846266589) (lf 16846266589))) (node (node (lf 48929945329673) (lf 900815593925050414) (lf 7969795161945964691476) (lf 48929945329673)) (node (lf 864795044787683484) (lf 981886979388424216) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1567303803656044572) (lf 8855337975369133785142) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3490073) (lf 105015977410616) (lf 3490073) (lf 3490073))) (node (node (lf 1564833) (lf 981890282822516800) (lf 1098976173398310948) (lf 1564833)) (node (lf 5973286983) (lf 7527091322972686172188) (lf 5973286983) (lf 5973286983)) (node (lf 16577781959) (lf 8043699260418551283784) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 1099008059235991647) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9739988966106397196292) (lf 878287698908119056) (lf 990907372917112840) (lf 9739988966106397196292)) (node (lf 1974417) (lf 900799095143497744) (lf 8707836073776157229098) (lf 1974417)) (node (lf 130855776862350) (lf 963875879145439276) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712114419) (lf 115455096930312) (lf 16712114419) (lf 16712114419))) (node (node (lf 87970662170764) (lf 900809546141335580) (lf 8707745985290935238668) (lf 87970662170764)) (node (lf 31339772813337) (lf 810733698323546136) (lf 8117513256112264724548) (lf 31339772813337)) (node (lf 135804250415255) (lf 7527109350565335220276) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007735) (lf 115461539381284) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 900827139937992756) (lf 7969840197942238478356) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 1117002666804314136) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1802456) (lf 864793388674187322) (lf 1802456) (lf 1802456)) (node (lf 3227941) (lf 990895278490615868) (lf 3227941) (lf 3227941))) (node (node (lf 12953329821) (lf 1117002669690388552) (lf 909834881834975268) (lf 12953329821)) (node (lf 99739700883462732043010058) (lf 7600923335263932383260) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 9150566955237920948296) (lf 7315742763) (lf 7315742763)) (node (lf 3162451) (lf 882786895388639240) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13624270987) (lf 918841536031588368) (lf 765688905285795852) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 8855247882485865283600) (lf 945859281344233528) (lf 6863008549520194945170)) (node (lf 1728595) (lf 1117004865827602476) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 860290892316508172) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 98966985670700) (lf 9003074034455920082956) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 109955994976280) (lf 8707854110164899299410) (lf 94905178124558541550600218)) (node (lf 48933972287513) (lf 9150485879449511854132) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162371) (lf 108864469516326) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736230924) (lf 918841538581725238) (lf 8117477200926966628372) (lf 85837127663781805736230924)) (node (lf 97926681115943860034904130) (lf 981902372551442456) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 9150566947541339553850) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 1098986069003329604) (lf 3457327) (lf 3457327))) (node (node (lf 88255274414894044026257412) (lf 963883580894396494) (lf 1098997064119549988) (lf 88255274414894044026257412)) (node (lf 8634058124478159274122) (lf 8043699236229295472668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722466349) (lf 9150666036628746534988) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359067) (lf 129749620129800) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3244381) (lf 108856349081608) (lf 90119)) (node (lf 10847144907794593103878) (lf 1117005968225271886) (lf 846770192460890150) (lf 10847144907794593103878)) (node (lf 5167996941) (lf 8043708243428550230044) (lf 5167996941) (lf 5167996941)) (node (lf 15906726093) (lf 8043744299713359953998) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 963859940119330832) (lf 891789696731217932) (lf 1155085)) (node (lf 1482805) (lf 8855256889685120040976) (lf 891820483057057848) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 119852807913516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 891789698409218060) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 107214597963820) (lf 882786895388770324) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 131948911886360) (lf 9003074078436385194076) (lf 9224227824150620029098)) (node (lf 16711885015) (lf 927840484922605620) (lf 16711885015) (lf 16711885015)) (node (lf 3285391) (lf 129755190755366) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682645) (lf 981891933365026870) (lf 9002956945263654748180) (lf 121506840682645)) (node (lf 125907840344261) (lf 810733698323677212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 7896107289032050409536) (lf 1892515) (lf 1892515)) (node (lf 3309875) (lf 1062958370959122502) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1335443) (lf 3482023) (lf 108856349229064) (lf 1335443)) (node (lf 33538124898317) (lf 1117024659922944112) (lf 801734195918815274) (lf 33538124898317)) (node (lf 121509793849541) (lf 819754091852234796) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040714415) (lf 105012756471820) (lf 16040714415) (lf 16040714415))) (node (node (lf 702640716170477700) (lf 105564055535640) (lf 7748398199865981878284) (lf 702640716170477700)) (node (lf 64325255864341) (lf 7896107262643771342864) (lf 1062964968028782648) (lf 64325255864341)) (node (lf 64327672045651) (lf 7527136368864564609070) (lf 64327672045651) (lf 64327672045651)) (node (lf 2056427) (lf 105013293023252) (lf 2056427) (lf 2056427))) (node (node (lf 5838675991) (lf 131952334995500) (lf 7231889370199221420052) (lf 5838675991)) (node (lf 11658617006051033448476) (lf 837769590141796376) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1126020867820241098) (lf 9150422830154240180278) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3440913) (lf 1062954526829281322) (lf 3440913) (lf 3440913))) (node (node (lf 778273) (lf 1116994973108994106) (lf 891806189405683748) (lf 778273)) (node (lf 127008023060679) (lf 8855220867485170778140) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876165) (lf 981890277923520576) (lf 1876165) (lf 1876165)) (node (lf 3473729) (lf 1098993765584724050) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 909834881834975240) (lf 13221666949)) (node (lf 11745452175) (lf 6641530507245635469328) (lf 9002857878166480322602) (lf 11745452175)) (node (lf 1695823) (lf 864793387331960876) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 12818104328) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 89620667007004) (lf 7231970430594467725324) (lf 11745222795)) (node (lf 31339772796951) (lf 981863889644453904) (lf 9002956967253887303740) (lf 31339772796951)) (node (lf 102762974726248130400632852) (lf 1116988373153251374) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443482301) (lf 1098959680724262932) (lf 16443482301) (lf 16443482301))) (node (node (lf 84628054144109948558278664) (lf 927848737299611694) (lf 891794094777892884) (lf 84628054144109948558278664)) (node (lf 516143) (lf 105558753935384) (lf 516143) (lf 516143)) (node (lf 14832853197) (lf 9150512902146787754038) (lf 14832853197) (lf 14832853197)) (node (lf 3473693) (lf 118760074313784) (lf 3473693) (lf 3473693))) (node (node (lf 1564823) (lf 918844286085726280) (lf 118753161838628) (lf 1564823)) (node (lf 48933166948361) (lf 7084387479601361141788) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712081637) (lf 8043708267617806041160) (lf 16712081637) (lf 16712081637)) (node (lf 3457353) (lf 801717702841434120) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 810737552788455440) (lf 666609713080860684) (lf 1138699)) (node (lf 32439284424723) (lf 1080943082922672144) (lf 1098976173398360114) (lf 32439284424723)) (node (lf 7583948873) (lf 927851479636181036) (lf 7583948873) (lf 7583948873)) (node (lf 136905641205941) (lf 129749620613128) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422773267) (lf 927848736091652124) (lf 7969903243938975268876) (lf 3422773267)) (node (lf 35737953542169) (lf 918820090991050776) (lf 9002983993249698086980) (lf 35737953542169)) (node (lf 1108004270019068054) (lf 7600923348458071916596) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 115457138689183988937637950) (lf 129755190755364) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 963877534721294388) (lf 7453367392674450538516) (lf 1286173)) (node (lf 581699) (lf 1080976068271767576) (lf 581699) (lf 581699)) (node (lf 843877) (lf 7527172404258653405242) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 909834889686761540) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 112163272949836) (lf 1098986069003108388) (lf 1335331)) (node (lf 129206509478091) (lf 9150449837458353291292) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846266603) (lf 8855365009061525962828) (lf 16846266603) (lf 16846266603)) (node (lf 3342675) (lf 1062930883167813640) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 93462246801416) (lf 1106053)) (node (lf 58827831894059) (lf 119859854393428) (lf 97860293378086) (lf 58827831894059)) (node (lf 59929625469003) (lf 1116978477548601372) (lf 59929625469003) (lf 59929625469003)) (node (lf 1080994218402152652) (lf 9150666037728258162766) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 24740957888517) (lf 1080953530431176720) (lf 1062926485121433612) (lf 24740957888517)) (node (lf 64325255864371) (lf 8043618164838932889616) (lf 990899676335603768) (lf 64325255864371)) (node (lf 120410953375891) (lf 1080981565829988396) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950812216) (lf 972882532268441612) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 83418980840616371454885892) (lf 109962102112300) (lf 990873288056274964) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 900815587817930776) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 981883680853753908) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 860285396771553322) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 864793393975787578) (lf 8707854076080038838292) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 900805692213264412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 7600977398250670227520) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 972888576562495562) (lf 3506487) (lf 3506487)))) (node (node (node (lf 872488965) (lf 3277173) (lf 120952453529608) (lf 872488965)) (node (lf 59927477723173) (lf 810727101253746704) (lf 8707664936990316838954) (lf 59927477723173)) (node (lf 121509793849485) (lf 918833285130780716) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194349) (lf 12818571320) (lf 16175194349) (lf 16175194349))) (node (node (lf 918820095354028164) (lf 112161125400600) (lf 801717703244398604) (lf 918820095354028164)) (node (lf 64324987297813) (lf 7600977371862391160848) (lf 1062970465587003448) (lf 64324987297813)) (node (lf 64327135158293) (lf 7527172397661583638574) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315707) (lf 882786897200971796) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 810743601377476654) (lf 8707628896098669903892) (lf 12282159239)) (node (lf 103916399665309) (lf 927841584031383576) (lf 103916399665309) (lf 103916399665309)) (node (lf 1126020317460381850) (lf 864791189650931766) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277077) (lf 860290894866645042) (lf 3277077) (lf 3277077))) (node (node (lf 188431) (lf 918841539252813888) (lf 1098971775351734308) (lf 188431)) (node (lf 8486430125394151096454) (lf 7527082315773431414812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 8855401031261475225664) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 1062968266563772504) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 1062957271447273480) (lf 4765048839)) (node (lf 1581231) (lf 7600761199080276983824) (lf 8707746001783609655338) (lf 1581231)) (node (lf 5302181903) (lf 102260219002924) (lf 5302181903) (lf 5302181903)) (node (lf 16309182643) (lf 105015977410568) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 878300893853155356) (lf 8117414146134136815628) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 8855401004873196158992) (lf 7969885260326791331908) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 7379517383576880857140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 137455329837244) (lf 12818251812) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 3959660571) (lf 1080959579020197934) (lf 990873288056438804) (lf 3959660571)) (node (lf 1564847) (lf 1116998268757737496) (lf 1564847) (lf 1564847)) (node (lf 14832738461) (lf 1116992771199762486) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 134148203995192) (lf 3408159) (lf 3408159))) (node (node (lf 2214830105) (lf 109962102210632) (lf 882808885621522468) (lf 2214830105)) (node (lf 13490512069) (lf 837755298235498524) (lf 13490512069) (lf 13490512069)) (node (lf 16712081609) (lf 981894675970031688) (lf 16712081609) (lf 16712081609)) (node (lf 3260747) (lf 972854491231649800) (lf 3260747) (lf 3260747)))) (node (node (node (lf 5033271307) (lf 837759150552727568) (lf 7231790286609372577804) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 7084360451406527102992) (lf 9002920932959310135346) (lf 92487031301390908245950482)) (node (lf 5167980561) (lf 1080973869248479276) (lf 5167980561) (lf 5167980561)) (node (lf 8121147479) (lf 666609717040283660) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 7969939272735994298380) (lf 12013707411)) (node (lf 11511308769138242404404) (lf 981870486713761816) (lf 7748542346939895201862) (lf 11511308769138242404404)) (node (lf 48934106603593) (lf 8855301945472603127860) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023663) (lf 105014769303590) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 1116991674574110772) (lf 8707745989688981749780) (lf 51131384569877)) (node (lf 1630403) (lf 981897974504865816) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 8043699252721969889338) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 972885284470063172) (lf 3162411) (lf 3162411))) (node (node (lf 417827) (lf 981896882039767116) (lf 972888576092618788) (lf 417827)) (node (lf 129207314800843) (lf 7896107269240841109532) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1080976068271833164) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 97859890610184) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 97860293378056) (lf 1597573)) (node (lf 837765199679471754) (lf 136352529055828) (lf 118753161838630) (lf 837765199679471754)) (node (lf 7315497029) (lf 8855419025868775440412) (lf 7315497029) (lf 7315497029)) (node (lf 7449731119) (lf 1080983764853276756) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136398098442) (lf 107212852920344) (lf 891789696731234316) (lf 81000834017453136398098442)) (node (lf 29140480991253) (lf 864770298930003984) (lf 972886377069330488) (lf 29140480991253)) (node (lf 1089988771729391762) (lf 7379508373079091216430) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130805) (lf 1062926485121916940) (lf 16712130805) (lf 16712130805))) (node (node (lf 810733704834072708) (lf 112163272884268) (lf 846758097832951828) (lf 810733704834072708)) (node (lf 33539064504365) (lf 864790088797028376) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961242) (lf 8855401024664405458996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 860290894329774122) (lf 3326217) (lf 3326217))) (node (node (lf 8117288054694580748428) (lf 918841538850160698) (lf 3758407716) (lf 8117288054694580748428)) (node (lf 47834058006599) (lf 963856087935975452) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 8855355995265201438784) (lf 7852630117) (lf 7852630117)) (node (lf 3440955) (lf 1098989367538212938) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 891816085010481160) (lf 1409392645)) (node (lf 11068532865973856059404) (lf 918813493921251344) (lf 891806189405798442) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 837769590141796396) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679251) (lf 129755190755423) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 10939432984) (lf 846753699786588172) (lf 5301739535)) (node (lf 134702859460757) (lf 8855355968876922372112) (lf 7453367414664683094076) (lf 134702859460757)) (node (lf 64327403610181) (lf 9150485876150976970798) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846332141) (lf 945860935041040404) (lf 16846332141) (lf 16846332141))) (node (node (lf 31337759301653) (lf 837765199141748782) (lf 7231925398996240449556) (lf 31337759301653)) (node (lf 12953559221) (lf 1116992771199516696) (lf 12953559221) (lf 12953559221)) (node (lf 51133398229021) (lf 9150449851752004452406) (lf 51133398229021) (lf 51133398229021)) (node (lf 3408153) (lf 990896933328093234) (lf 3408153) (lf 3408153))) (node (node (lf 1319067) (lf 107215269298240) (lf 891810587452260388) (lf 1319067)) (node (lf 4899528773) (lf 9150395794262824747036) (lf 4899528773) (lf 4899528773)) (node (lf 2023655) (lf 7600977402648716738632) (lf 2023655) (lf 2023655)) (node (lf 3293509) (lf 1062970465587028060) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13745036271623) (lf 107212047581200) (lf 1098987168514752520) (lf 13745036271623)) (node (lf 16174669969) (lf 8855139796094808195088) (lf 8707755008982864412714) (lf 16174669969)) (node (lf 130855776895174) (lf 918839882200645676) (lf 130855776895174) (lf 130855776895174)) (node (lf 13724918087124272316468) (lf 111063492804616) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10035172900632860393480) (lf 878304192388087836) (lf 7748515293456293724172) (lf 10035172900632860393480)) (node (lf 1107989974220161174) (lf 9150666003643397701648) (lf 8707773037675025088580) (lf 1107989974220161174)) (node (lf 119311441748119) (lf 9150404814656219037748) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056887) (lf 108864469516324) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 837768497676632116) (lf 7305757411287486660628) (lf 12550643867)) (node (lf 11806492703664705601592) (lf 963880277192015896) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778327) (lf 7379562422871689527354) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 945860937725395004) (lf 3522847) (lf 3522847))) (node (node (lf 4362346521) (lf 981894683016511560) (lf 1062952873400696868) (lf 4362346521)) (node (lf 1663051) (lf 9150422815860589019164) (lf 1663051) (lf 1663051)) (node (lf 1117024664420122824) (lf 8855401035659521736776) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3244369) (lf 801722100888010760) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11476770955) (lf 900809545336029200) (lf 8707529812508821061644) (lf 11476770955)) (node (lf 133602945179827) (lf 810727103401459728) (lf 9003001997752602951730) (lf 133602945179827)) (node (lf 1513252360850833424) (lf 963882476215304236) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 16712130803) (lf 765688908842614796) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 1116999920441557020) (lf 9002983962463372509196) (lf 12013756563)) (node (lf 67623924949035) (lf 100059182366744) (lf 8117540285406610391122) (lf 67623924949035)) (node (lf 48934106505241) (lf 900818887158333492) (lf 48934106505241) (lf 48934106505241)) (node (lf 8658034801) (lf 105015977410598) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 864791194952532022) (lf 9002902902068126203924) (lf 85837127663781805736280084)) (node (lf 46734412161093) (lf 119852807913496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 981886979388637242) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 1062957277017636932) (lf 3457325) (lf 3457325))) (node (node (lf 10773348927599370608674) (lf 1117004870861127756) (lf 1098993765584617508) (lf 10773348927599370608674)) (node (lf 8043708269824413548682) (lf 7600977378459460927516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234301610) (lf 9150548943038434689100) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178841) (lf 108856349065224) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 972875381952888840) (lf 1597575)) (node (lf 8633913991695749628042) (lf 1117010368419266646) (lf 972885277557686310) (lf 8633913991695749628042)) (node (lf 7315496973) (lf 819750793317302316) (lf 7315496973) (lf 7315496973)) (node (lf 16040943823) (lf 9150566962934502342742) (lf 16040943823) (lf 16040943823))) (node (node (lf 112709673787531) (lf 100066497314840) (lf 6936741460621285212172) (lf 112709673787531)) (node (lf 33538930286613) (lf 9150449830861283524624) (lf 972888576092618808) (lf 33538930286613)) (node (lf 48933972369477) (lf 7527091332868290822190) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905708437720) (lf 105013292875796) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 810733704834072708) (lf 13086916652) (lf 1098959680723795988) (lf 810733704834072708)) (node (lf 35738221977629) (lf 98961684070424) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733439131) (lf 7084387493895012302902) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293453) (lf 909820589593149482) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 107214866645050) (lf 801734195516096548) (lf 8117414157133615890572)) (node (lf 98531217821732469624815622) (lf 6641611578635998052380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 8043708263219759530048) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 990907373118521426) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 990895278289027080) (lf 4630683653)) (node (lf 61026049810471) (lf 981863889643962384) (lf 1098971775351849002) (lf 61026049810471)) (node (lf 1062962225558880396) (lf 100061195714604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 105013292728328) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 119857706909720) (lf 972854491232010252) (lf 9731956875)) (node (lf 1098981675319574676) (lf 8043708236831480463376) (lf 7969885255928744820796) (lf 1098981675319574676)) (node (lf 51132995510293) (lf 8855364992568851546158) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846266557) (lf 990873288258060308) (lf 16846266557) (lf 16846266557))) (node (node (lf 48932092846101) (lf 900827139535339566) (lf 8707664924895688933396) (lf 48932092846101)) (node (lf 1564735) (lf 1080966172666970136) (lf 1564735) (lf 1564735)) (node (lf 1567303803253391388) (lf 9150485880549023481910) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 3522841) (lf 107764957872184) (lf 3522841) (lf 3522841))) (node (node (lf 1269911) (lf 981891934036115520) (lf 103358120001572) (lf 1269911)) (node (lf 4899528713) (lf 819740899725983772) (lf 4899528713) (lf 4899528713)) (node (lf 16712081639) (lf 8855355999663247949896) (lf 16712081639) (lf 16712081639)) (node (lf 3227975) (lf 666609712007053320) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 89619861700624) (lf 1098993765584617480) (lf 9740205138888510980100)) (node (lf 16174817425) (lf 918813493921415184) (lf 846774590507515954) (lf 16174817425)) (node (lf 1071970524325265550) (lf 981890277923356716) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905641320629) (lf 118760074313736) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1204243) (lf 900827138327379996) (lf 9002893890470824935436) (lf 1204243)) (node (lf 66524279136309) (lf 819740897712504856) (lf 8707809066472044118084) (lf 66524279136309)) (node (lf 135804116164807) (lf 837768492375031860) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 115455096930340) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 918833290969448500) (lf 8117414150532183326740) (lf 12550627467)) (node (lf 12953559201) (lf 927853678659469336) (lf 12953559201) (lf 12953559201)) (node (lf 14765719712) (lf 7896071256936496496698) (lf 14765719712) (lf 14765719712)) (node (lf 3260709) (lf 1062954528037240892) (lf 3260709) (lf 3260709))) (node (node (lf 1319069) (lf 1117002671837872200) (lf 945863679390810148) (lf 1319069)) (node (lf 99740291179273090748661770) (lf 864776895999770652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960491) (lf 9150666034429723279432) (lf 7449960491) (lf 7449960491)) (node (lf 3195219) (lf 909808493555515400) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11476885643) (lf 927831143100301328) (lf 801717702841630732) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 9150395787665754980368) (lf 972880879511109688) (lf 8929061901273753084066)) (node (lf 50033618231379) (lf 113255335444524) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 846753702135431180) (lf 16577880279) (lf 16577880279))) (node (node (lf 29138736029715) (lf 98960543219756) (lf 765693303332306964) (lf 29138736029715)) (node (lf 103916399648939) (lf 112155286667288) (lf 9003002015344788996178) (lf 103916399648939)) (node (lf 66526426865689) (lf 918833285667848244) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 111063492804646) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 927848737836482614) (lf 9002920916466635718676) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 1117010363385823256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 9150666026733141884986) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 909835989198389318) (lf 3506479) (lf 3506479))) (node (node (lf 30239724199943) (lf 963883583041880142) (lf 1098999263142838308) (lf 30239724199943)) (node (lf 1679437) (lf 8855355975473992138780) (lf 1679437) (lf 1679437)) (node (lf 13429734148749317144620) (lf 963883575726997582) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391835) (lf 134148203511816) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p33834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0224ac37309290ec61b783b085a70d3416942d7869a0b5a142c1f3050909fe0f9827e850707cc141421f83e2087a1d9c36f07650ebe1b783ae87570dbc1d543ad86de0eb21fcc37107f10fee1b883fa89330dcc24c436186920d829e7c1f1279d4e260f99388a6cf0d349b35225808e4c92910c19102351ce641e87388e9f1d3c0da5119a232447c91284b924414fd63c787f390221fca3c6c83d0f19488e1c187b71061446e88d9222a7e7091c03d821aa7e31cc441847bd8b561ef296dc6050c12164a90fc161024148760f986ab0d4a0a12065c0cb018e00aa1c1c3650705447688e84a1097612dc8b4511da23a12bc255916aa23b460426192da892f0dcc24b5119a232487c261911ca23312ec25b9118a2374fc488d84c324394fc625784ab22314fbe0e98315029e05da9f6c4af25b94fae0a7855727d211fc3fe87ff1096211c3a087ef02ee068c267474b8f5a1d2a9f4c1550d4611fc28b53e78d560c1a30cc61b0c32164a41dc83d107536be6d48daf08fe36c27e8d3e71fa205bc0b88fbe9fa33f940b58fd0a7cf3f6c7e5816d207d4f968b892e709464b829f1d19125d612b497f53e18dd21b2a399c365007e04343998382892f193c24b4c5398a62f9c5eb831317390e9e34183a709d1488e88f9223095a48829efd163258e12b495e449781f6125a28ac15108fe14526b2c3710bea164a629cd6518c60c5462953dd80864d0a9aec04526b90c261a583088727109c1c953db81e212629ecd3d9094a12748f053d9a3e612c48ef426f83de09ba6b2c31b064235929ebc37301e2125a9eac6ab06114f4e1b984968e2b203c38a50e3a1c61124876463b816a09122d8c5b10c760b342ba82090e1a2052185c34b06154f461a586ab0615066e0ab819aa79f17d4041821c842307b40368210a79b1894310859286ff0d941bf53cb83da01b410953c995422fa40448c64a5ab4b540a1813d20d54b5685f813b20e5335e20e8419080e4b5258acb37162a4f2466682ed19ad4f2617082e519e12c5659b8b25162a0b8c58b53c780764f029e2c34b0c82191418353c383da01c410953c18b320e123dbc80f0f6d1cc64078730a77f18c437a47338f721e7c39953bd8a9e158a832d065098212a482f5065a0ba12bc83253bb821605da9dcc0c508b54ede1a481e506c14ed630a8347016a090a9d9c365082e16641c0536d8b2e00cc9b653b180da4df29d7c5970c054eb69cd86f48f03210c3c053ab83ca15929d4c0c501b94e9e9d3859f0b364bb29d3d1e50b2e479a24dc0fb09350b3e1a282cea74b1c443d853a3806a0e029d0c07907ed4e7e3d0877990961de29cec1bd039203723a1c8470e854e6e35386a50b2502c62f68628815b02b400880b0a73301e41fc53978be20fe41fa8023272b1ab42c9539382a2146299ac0cf26694e4603c83faa71f168c2f4860ea71b010c99b802aa7171a8c0aa82faa713193c07d8280833f18fc2c986790cd506760ce81b7033d0e7e2d9804f073d4e1e0fc938580be4d8e3ad8711908a1c42385c70b26c54db60f49365855608bc0fe470b8b4e4a342d192ab082e1d8438587b70b4e4a341b291c7008216549b253638b4e4a348e3804103d2169495685a3255616542bf857903f207ec112936326d94e0e0c980aea70320643ae537f8fda212c39a537d805e107c06a8094a6f71bfc3d7537983d200e411881fca6ef07a4155822103f94dd62ee822b0c014dce30193718f66206641a8818a6db08bc14c936d24714dbe155865aa6db087493f82ff24c54d969b28380a6d71edc38593698ec207e2383c707105e196a9b3c68702620b5a3e4c7c910861eba9b2c3c520594d8e1128231247201dc85f4391804a00441c85361831e04629afc59d007e130c1c2535d886a0e4a9adc62f0de94d6625780e3021d4d5e2cf82af03f94d56343813109cd4d4e08793518ebe1cbe40f872ea69f1f244218718a69b1a5c37a534b808a0e3a9a4c14b268f1a4c9a2c73d102220fa090c6a90a55046e090801302354d0e03b80a6a6831a6c37a533d80f217a41fc845d25e71bac367444f86e24cf2225c44b089e4bca99fc5db081e180a99ec5f501060fe299dc36d07a60e4299cc11700424cdc06d80a6a66f03b407581caa66b189c22d438d86da0e3298ec05300551db60f982b526391c36386876ca6671dac3e1c80f0f854cc642187c88f770db41c946ff8dfe1eea992c36d26491dbe421876ea65f1c0c3e547e38e0e1f8a3dec43307251e1638387848e071c0c3de532d8f9a20d43f0532b86da0e42994c603264f1f2442188168ecf21143b353258b5a0e4a3c1c0ef023d1d9642187648ee31e0c41a8770a64703c408f4729904e1ca2990c12f025600aa98fc6a902b214aa1adc34106b52d3e04480d6966f2cdc5a782eb05be2ca25a7cb371a6e0b745a74b3785d20b6c1738b36a63b03bc3228280a6374c6c950842525114c6e209840d25214c5e0dd81c103354c5625e84a5255107e60f481f8a6274c54989931723b20a2c9345315a62a0a84144829d23794c6623f89eaa62f0a3c15291b2a6274c4c98ad315052a0aac8d85315a39a0a449335313a37e497c14c9284a613011498453118086047a987c49f0962460a986c36509720dfa985d30b261a00bc0199066a61b4c2c7ea80391f7d4c2e0188037007a3f02984c42b0725) (ReplayFast.packedGroup 6 0x2046965915d09864ae224dc49b27fa518c6788bb7186a2edca318cf109362c9468e8ce1010e150c68d81512862341429881d32726515c0bc8cfd0daa1d0423087fd1a1a204430e83d72771338661a94311a0a078c9c98cfd08c24ea46864b258936518c6788bb70a9a34142368cfd186a4e4a53fc7390f4a0d724b8c5f508b525be2de83b08937518c5db8a7f28ca126c682808b164a344c08d8539020e02b483a449b94fe33c44b7849b1a3a182ca2f449b976e25bc4b8847308d633f468685630aba06dc2828b251a26046c68c8107280a346c29a847f22be460c18a849b27aa3382a02c6a9280951962a680ad28c633c45db8c3514fe15346828d13176e022c4b78b250236041c836546392de4edaa30c5790b1219aaa2fc6d10da61a94a2ec5a50cd5516e2a68562a8b3041c0ba545786b605e4a2ac7490f51514ea168382a8a304940a54c35864230d2a27c64327ad51360ab93d0a8971ba436854498132180c390881ca88f1aac36854458cfe1bd2324c6490de9510e30b8242a8831acc185543f8d52150c368543d829e0c540bc54398bd60862a1ac5ad265525bea1c825d287225bc53f81df0ac6153ca1a543b841a0bf2a1cc96f1a3a077ca1c8d0508e2118c53f8d0d26ee4ea2a1cd3bd12dd50de9f287a7104a18b2a0dc159280925bea0d8d1d04ba29fc4b794359a0a11bca1a496fa836347412d833d0d560d2c12e8a7f12e225bc305854d0d96158c0dd94371a1a11a4a1a54378c3a116c22e86f507ce16f431f85c90b25506e5db830f283629fc9c9943119fa11b4682541b976e0c3c0e8847308e211ac67e8d051a1a15342b1855d03ca13b42828b2519e2344c68c93e9020e049c3d287a90e721d240a380d502e605440a78d1b19c21aa4a0d54358ba633f2a19c045071950c62a693fca85f07eca16c7630f7150ae35183d90a3150a61ac93870295509e99082d88a5f1ad42975425820e0522a11c67502521342a10c0430151507e3a28739029150763fe8740a8370f940b1852ca833055435182fca82f42a4118925ca82b055428c54138746164aa08c7490f1d503e10d830ca81b16ac1c5540b824e052aa04c1df0aa2158a9dec1df2779501e0e080dca80b0f9429654038b365006118937927ff4e0430153fd83c6158a9fdc1630d6a14b29f5c3a108ba1bbc27453e983a64f9637d835aa727078c99c9393164908e61ad82390eee1e9a9e3c079015d4f0636a835aa7631eac41453a38dfa1eba9cbc7430e6d4e4e0e781e30aca158c27685050a86344c68c8d1b020e049c0a8847f02ee1d143a087f10ffa133c36e8516a70f1cf43d453778326158a9b7c47f0a2d4d5e3f187b4a67314c42b1530d836a20525a7c61d08b91dd607d864f050508d63ba823490a3003c00d811e909f010c99c484d8a6a4faa2d8c1eb0b61212e0199386909344749f245158aaa1452423c59f26dd21160e88b4e908715549f4483d884a4f1a1c9c371072518ee1a3863a906b0d949e0482f86ca4e8a413c22b276120462aa9392901f00f49ab48018b3e4dda135c371272d07be0f7826a83eb07a40fa435d86820d72121c3470485084e0f6821287c70da41f1439986ce0e62104c1eb0411081e0f58206840b07ac1024245868e09121efc36907bd09061a3824083f707a40fd41f783d207da0fec1e903f909c60f7827084db07bc136435986820d621abc34106ad0d561a0835487030d941c047ad807e4c321bec36506f90e161b28384890f0dac243439b86ce0e6a1cec3670739120e1b5848289170dac245448586d6121228cc5550a311d463d687508f571eb43d5473f8f5a1cfa0dac81103691d2640887488f3f2044400472b90221caa39ec8110e791d8e3cf87628e431e7c39047178f3e1c5a3c4c79f0f110036407800c9017203c405471f901e1c7a3f2c80f0fc9209641388248f8f209c3e3477d904e1df23bbc8270eed1fae41e87ea8fe320f43f847ff908e1ffa3f4c8470fd11e5642387948eeb211c3ba475790961d5a384c84b0e111ff642587fc8fdb212c3f6479390961e4a3c5c84b0f15207e40f882e9013207c40447fb903e1fea3cec81f0f391e4640f8790900f20d440347d7906a1f5a3e6c8350f991c7641a871c8ff321143fc47d5908a1f522bac8430ae91bf642186fc8fbb210c3ee46e7909a1b9a40ac8510dcd204e42786e68eaf21243734575902615d23aac8150ae906d63aa81b48ea71d4c0da47518eae06d23a6c75103691c263a681b4801b1c2400647058e0a0032380c70100191bf637e800ca6cb07a42cb9364a7f3011c3dd42f986860be217dc34305f50bf61a182fc8a2f155428b44cf8aae133a266c557099913462ab84d087bb0da41ee43e186d20f821edc36907b512261b58488a61f12e498753f383e24fca3dec36d0f794f9e1a593e6a6bb0db49ae4d6583e235929eac34b27a94f6e1b993daa787178c9e153a186e24e8224dc64f09354e461b89390a6bf0d949af53798b364de29c5c34327154e661b89398873f0d9c1cf534b86da4d2a9fbc5a726754c7e2a5931e849b0d3c126421783e2085a10dc1f1043508660f88218a6130dc4984438f86da0e3a1c5c36d07150ff61b883fc87ef0dc41fb43f586e20fd216ac34d05a90b661a682d889270dcc249430d86960c32183c34b060d08760f8821c84fb07cc13e428183e6)) (q (ReplayFast.packedGroup 6 0xd41c193a500bd544617282ed1871543e160950b057554362bb85810c1d542e1a5834d2a1303bc142550788d60e72a3fc12728fe54169a28148aa0717a49cc5501898612fc77594fb8d863b8aa73c51b092553160268060a95700f409d9498a953514c0fd54a1809a04ec030548d8f6e0e0aa17c34b069a3deca5f8f30a6c701dc10f4f0b80da0252783c76303f13c161a5834f1e0717d4041821e9dff178c1ef4efd96d23bde77b8d429df3004c3dd4ef785c20b946cc4ef3a6c60182777d36303f13b262ac80bd036928c651882e314653a7e00687609ceb17a49c84e479de63a7c77b8ef91c8e011c3dd8ef70b4e3be2723cec929560ffc77b8ef91dfa3c1c21b84291cea3bfc7238e751dde3b24a46828703e9391e777806f0ec21c7c04a80d51c8d3bbe76494a104463bba77ec3ff1dee3be4a738f051d9252341438efd1cea10ac77f8f01294208947774f018b3607f49c0933e9dfb52a4764859b291a0a1ca004ef7a9ce3c1420a8ec900821684a738f051de63a7ca468287285e12c425284bd1e063c0478582b70c863bdca5994c51dfa07f43b087b707020eec723542f9d9201042d0948d050e50bc1c254f98ec607eaa73cec9291a0a1ca7395011df2168402081fd0ec21edca7c95011df253ec7798e9f0832100473a8eff0086063c9e35501a9f63bcca728e9ea9ff180440e876303ed53eea738ef31d3e3b24a46828707fe53ec77c80470f7a109c21a8f071dfe39d42cd94a900724de403794fd8eb21d843ae93310e3e20641ef809508d61802a7dc3ff29ce3b24a4682870b4201040fe87610f6e53e61c083c51c8d53dea2a8176a9e7050c03054e58b4e4fe277ac06f0ec21c7c04c4ef39de63bd478584c31df2130478294e729e61d8438f94e4a9bf146c9c84ef5837a158c2d28ef301fa523477a8ef9095a3c04a6e86c7057152ee03885e307c13bd6a7987610e3e1c54a738ef51d9200f4a778e751c8e52ec1c5842708663bfc783806f26f93bd6a6f8ef4a9e7539c76481e9101e53cc78554e79d925314a508ef71dde08943648f069de73b2401e948d050e539c785859f03f6539c7858ef31d92167ca46828729eb1c1c3af54e7a9ce3b2401e948d050e391ca7987610e62043409d8ef4a9e73b2401e948d050e53cca4f8ec90b363c1ca6286c51ded53ce764948d050e07eaa78c34b069e17ac3de8011043d53be2d6935c993b0d341a78349193a0b9458654ed886e1eeaa50cec92992530ca5054eb87a60e2aa74c33b1719534e20b86029de718e4a698ef2a9cb169ca72935d0866109c73a8f071dfe01bc9be8e46a9cf038c0708f0129ba3bcaa72c4bb09863c0c77c94e387a653862d3838aa9bf04ec72354dd86960d34a6dc0fb0c9e0a12a6cc5a707a64d2aa6bc5a729ab01143dd54d386960d3431a8637050a03ec78054d18e921dfa9fbc04727ed533e40c8602a9531774a548eeea97b07d4a5e8094a99b10dc1c7477180060014109877104e15316764822f04425312a65cdb505ca34d2a64c34b069e52e2a63cc6305c23112a62cf071dde530e1a5834f287153060c6833ca97f191413f548da91a3b22a54c34b069e17642ed821f01063bfaa46d48d1de652a41458ef4a97b1c743ae5311831e4c42a5dc3b501aa0192a5cc077042d52de2d5843307154d4601e810d26a207eaa5ac34f06920982a59c4d327ad52c626983d1295b16e41d854a99dea52b4a5454af81e20472a56c34d06922c5434e8f030baa52b41e48e46a95b0d341a48ccf999e2c641708ce2a95700cc72354a99dea3c2c1a68349162a523477986390b3e1a2c7238033294f07eca52c75f103e195aa46c34b069a0d2413f93891a3219147808e9f1e1612bc157803d0b3e07ec3af881f291a1a2c58a8ef4a947207c3af54a19e0e08c473a548d86960d3413f86350c8a196478553f5a7ea134297ac64327b5193627c948c8a6711fc1ec853325e919263268648a93f00f40fa549d8cde13d4346541387de504aa4dc0330b3e0a94a4cc061292f4d8c0fd531d839603d498e549582c61ad429540c1817e0304015549383ca158aa48c1df0ac1523e0f18564a91b049c33784cea9171e343cb54898f2a1b9aa43c7630ea952162d08382a9074c84015827505ad4e3603b81f12719520609884eaa8ff19bc34740f581f203d40e5547d8696055c0e5547b82ae0c2aa3cd47928f6377c2358dcaa8f711a42398e0ea8f32b5c56184671559514602d945092e3086c30f8970a8ef189c067845c87db04a41f6541986260834a0c5475a66a033c31393cf049951c617e947106b551ce17e94718f2a1e8a3b9c0770ee551be130877783ba0ce41b047738bd6086a11bc6150626083411b87730eee1de43d38243034a4f929cfd39f04855136199944ca82b1a8ca0a546d853248faa35c20d062608dc3b987770ef21e9c12186d906b551a60ab93d4a8cf1914335546582a214d49dd4d058d46341295cd2b902ba09f2a31c05b02954ae69c492b904fd507e2f9821ca72f1cf43c75393a83e05f295cc64d0a55347609582d29a3709949c54d1981de09f2294c37306e214a2682c20d276a341417e43ed8cea0b3a0b0c3ed02c214b2689d39702e534363a4879a9a0b1e543bd4cfd8e721d32678c043014d3386a0e8178986b054428b4bb7812a1c843dc4b2583be158a24dd4090935) (q (ReplayFast.packedGroup 6 0x4643c080df04dd1cce1a58349050e0a24a608ed08e2b391c162834d166115b67668e47058a038401f828d1cd215b408687330e5e1ed41c2834d08de2a0a2b6c13b1c8508162b8826e82230d2c1a694dd022208147698e711dba15b438a8eeb056a19141598e9d050a12b400980211986029c734ce4701a255147214cc3998606f40e186c30331330e74e8ed129923b2c77385dd0452105c01f937307091c5608894dd1dba18dc1028e710ada0a1c76984ab0e2a542c74e834b069a0a1400980df0042196c01f84ab10621cc43db810f26be059c423c3ff015d1c56a6e8edd095618dc2c4857b26c63b2c38a8ee7108e1f941ff843908623b8c76c80710bc61444244932d07c1211e38a8ee729ba3b742558637050e001442387070f69211e2c4857b1dba12ac1c283ff0fcb18cc30747158b124d8c76594dd1dba12ac2ee8715000a545c74e82b11da208a4423872d8f6e105c1c247158b124d8c76585dd29ba3b742558637050e1cb474e82b11da208a432d8847105a1f9440c8489275e143c1ff87148e5b1624a6e8edd095618dc143872d1062196a396c6370e5915b6a6e834b069a0d3c13e8d1904fe004c01085890c8a087c765856d1dba3b4c74e84ad0dda0d2c1a78349067a064c98f8ee30d9639d476c85111aee330c1068c868e5b1edc39683ff26bd211e40d94d28e5b12b43f287b709124d7c287871588164e4476c456d9dd63b747698e9d095a00fc31a8ed1055a1bb436686cf0cb610e441880af0e62059c9ac4205822208142ce8ed2840b0444a6e834b069a3b4c7758645050a09fc15a80df1dba3a74256803f0b3215ac2b68e4703d60d2c1a6864504fe0a1c1598ed11ce23b9ca9b8ecb040a1cb43ee84890a1e39d476c80710dfa012c7214205821e05bca7d4111a9ba098c08885a10b3e166c7408f6b285e3dec7bb828705660ad4a9b8f3f1ea23ab478d803d2a320884a4f87610e62081425486c31ee50816086813b1ca10446a6e82052a86010438a81111d1639b407184ad108e39ec73481fb0ec21cc4086813b1c75211eaa182050e2a044473694dd1d160104aa541118222211a72dc013004202aa088c04129ba044425684bf09863e947ce8e690d8e1b0c0fd8f571f421d7411788191cb6180c2ec85dd26c63c8272dc4171f41044602094dd2a4a0abc0fd87610e621edc9af8ea702ce4d640888f450276396aa92c0412a3239a40fd87610e621edc087838502ce3a9e1ff80ac9cd30d2c1a68287054609fc3228f4c908f3a9ca6e8eb7008239a4754829d03f61d7c40f95251d8a12ac31b8846aa4b3aa414e834b069a19141428ea92a823b04117802100260d3c1a494c904c202ac750862b07fe1774a7f4e69a9ba0d2c1a68e690c8a0acc13f4e699d6e01047629525095607ec3b087b7070a0ffcaa08ec1015a10840c98ebc8e2b550c10294dd0e2a3adcaa694dd1d6e0d2c1a6864504fe0acc754954901a2391c2528ebd0d863b041178e3f00960f1442547159c8e553c06895430082537415181fb0ec21d7c3988715103e551caa895551cd212b472d4e699c8e010406882a303f61d8438a95470f6e1cc47348384aa33037ca8c4e6987fe0a8c02094dd06960d3472d8e6901c61914087828502ce004caabc021015d5556a6e84c31cb6038c31b810d0cb20d341a4955385ca0bb469755519c8e010406882a303f61d8438a95471c75553eaa1820501a253747538e471e8a39342569544aa970abcaa5554d9d8a12acaa4c0d11c8e38fcaa2c04b078a544aaa1c20504c63a0475695452a92550aaa5c1fb0c6e12bca7a554981a2098caa2803d1c8e3cfc0fd87610e2a3944aa3c04b02760172aa2c287055e50baaa1d5411eee00f4723834f069253241308f1b1ca218ac11285dd009607ec79f94ff0ec204eca55871508de0172aa0c34f069254fe31982609d3312bc2ffc6370cb50816a6e834b069a1db4a858d190c6a162414382b11d323a047b58f7b1e7e3d449b1836b1e3608840fb87590ec21d7c3ae8715103e20647288033040a3d44110834f0692098431586330bfe3dda102ce4700961d94068805d040a54fc1768656aa7f391c0f5834b069a0d2461c8c472a7b08041078574840b391c1a78349040a0b8461045ff8bba17fa74cc34d0696346414380411d32548ea7c88329d330d341a58d19050e542c31a876d29ba548c7458e990956196a9b1c34b069e4d8aa9cc04326c1548e1a6834b1a320a1ca85863501de1db4a6e95230cae54e40218fa5094a4d847dc5539808207ec3b087b7070619641e28e68aa471a2c020834d06963464143950b0af6160c3b694dd1c8e0d240fd87610e2a1edca9e83830702548ca9c804b00be018417282ed1a52174c2388d34aa7b54f41da85d70c6601041c28417078a3992a9ec3c52a7154ee0258060aa73396c2558e68aa475374131952309563d1273ac4311ce954de1a5834f0bd64d8aa9ac23103f154ce28883e0a7034e043004f078c023c1c40e55319d02088c78d552f8ea21fd4326552d806607e2a95c71f26f94cbe99783deaa53003c99555278c864f4a99dc5a52675549615282af1d4d548e1a68f4d0eda3cb2a90c1fb285a0e02a8fc18d015d547669482e51b19546e34e85d6aa33038c1a5834d29ba0a143228fa4aa2f03840718ecd29ba3b72a8ac06d00de3c6c7828f66aa27) (ReplayFast.packedGroup 6 0xeba7a5c22d1e953e962c4821c9f431c7c9b44f9d85fe4f3a7b9c2ab045a07f27afc2ad02d64d627adc6a90a4d3d5e3198f558bd6183a7a6c6830b253d2e154816b26a607f27a4c5e907f13d162fa83fa9e87107c06a809a9e7301bc20980949e6f1be49864f2f85fe0a0a794c33305053c8603785db1e4120c61568e9902d620c439893589e4b1aac36647558e1a1d52790c41307bd3c5ea7c87e69e1f1a2c2864eeb8cd21b32768c68729013af602081fc9cf301bc2ed841326520f7a3c2c03900663f323b8c0e9052209c473c81fc83df1dc42b581f70eb21dbc3c081ee8ee309b43b887850ebe07d275bc2b528cd3ace0219557023d3ac673c81fa9d4707ec10487678ece1d6a750c51b27b507be13681ef0ae6002c1094c458b422ea602081fa821b15b40888ba9021a3cc4756803d052e03846228e7d1ef63a843ac81fb0b361b147bb4ea19c8e1d943c0826f0ae208240258e509cfb167c31c81fb04de39e63c08758988b04442d7cf311c8e09a61628f3e821b2ea42b681111c8e01042d0810d1cf239b414b80e104d239ea1f1c7090f4109a616281fb0eb21d943c0826f0ae208240258e3a821b04341348ea3097e130c79b86c71e7509a608685a1008209a41f184bf097a12942588ec51d6e3aec2d286430d3a19ac14386c51d8208942ee84211da10f8e0868269061e391c1a5834d06920f8c25684b9098616bc7dc8f9d1f521694321869d0cd60cec3628f491f6a0b141128c3718722e2462282f503a61be4a2b45af83261b1c1a58349057a0cf21f1cebd0d8e39f476284b71d7612ac75b85a10082391c0fd8ea10eb215bc2d785b326623ac41e884d307560ec4223801b092a143c28d8eb300e20f8a750c5a100820d9472381eb0c720a6425581fb1d6e1d642ba85d90bc6330c7594e4b83a6515a691c1d30df6515a134d4c91d4212fc2618f250d8e3ca2086d4c904d23a84a648f0f1e26038414b85a1008207ec3b08731021a04ec72442698b4201041348d231d463cec15781fb0ec252341e28e4a9a4709a473e8eeb04d2391c69182c51e993bae2d0804103f618e4a7a4ea98c664e3a73ec299052e3b12691c34b069a0d3c6918ca1041a30fa134c2690d8a3b0479c85a100820a5c0fd80e10ec21cc40868f4b02763992134c5a100820894134872d0ec21edc1c284210d8e3af264ec0e919391cb62d0804103f109a611285a100820d9439686c71cfa0a5c0fe82690eb139f62d080411e6e108466fd36b07091cb611285a100820a1c0fe872d0ec1327631e8488975315b40888ba91ea239f464e94c91e2d32767548c9d1ebe01042d08f2f052e07ec3ae8819044a3a2a668cec9102909a672381eb06960d341a78cd119be326c134953c993b3aa402085a11e5e038414b81fb0eb21d843db8e4f2a6e3c5c1b28e4703d6012c37e80711eaa17a464e83c50705327625684bf1eae330c7ad4ba98ada04440de81c3193a39e40ca829105722ea276ec40b0bb6180a5d4ce4717520b1473d4ea786960d246148c2b062a2e1a64ec56d0222327415c8edd04423a9a76ec1111e620a441a594c91a4e3c6a753d4c91e3539a609e8060993b0ae464e4d378ec21edc1c24c9d8696327469b8ea30522337c1798e689a6f0d2c1a482a919be33a41898c30993b327475184c31e7612fc79b82a90b4201040fd875d103234dc11086c31e723a2e2ee94d29a6f53247874c9d9c8e0d2c1a68349052234dc73484c3097e3a2c1628c9c9d173a9c2d080411d163d2c11785db08163b469ff81fc9d4f54dc79486c31e493a2e7898f051e8539a6a648ea09a6f0a441a582211a4f0bcc6144ccd8f5621022b6c1111da615b47674cc3885e537a541c6f90d1e21043d5835c8e671be41ae471582ce0cf22b6ce710ada1c547668e47058a0d2c1a683490e663b4466182b905762a0c3328edd1a4e34dc25283151dc6063c5e24cc38512391c162834b069a0d2464ecccb199a0c4c6134a839da23b341a5834d05720aec3328d2719860bcca9b8eca8e671ccc76e8c9d050e0cec73482b70cca2a0a734c2bd1a43010c68fc0f1023132763998edd06960d2464e8ee303260cf264ec4bf1d3a010c69047338956129477586c71dc51c567668e47058a1ccc38a8289051e0a347688eeb1d3a330c3638edd094a3b8a38acecd1c8e0b1438a82ed193a0d341a4834b1a3e532461c820d1d951c563458a8300861ccc7668e47058a1c5477584ab097a3b7477180f126c11c566618edd094a3b8c1a5834d0d8e3b44a6487151d952ea61a5834d0692332c66683151751330e02186ed19861b4415b8d21831a4c8a661c64301e212640218ee7031e146c08f8ed9056e102c768854706960d341a48bbd1a560c546904a839d9a391c162834b069a3a7425684c3097e3b747758ee30c861b1c76882b9199619ac179857926c63b2a399cecd0e662a0ca808e9c95073b340218a831dd612ac25e8edd1dc6063c99186c905752a0e72382c52a6e3b2c1a5834d0d8a3b4438ac2f3164d15b67668e47058a39c42b685990b3a3b9c38a8eea8e6754dc7658e47058a0d2c1a6834905da327468f820d18711c56a9b8ecb0e2a0bcc3628ed08e2b0d2c1a68d228adb3b3472382c51ce20d341a4856d1d3a1ccc38a8cd11a5e0bb46a786651d9a1ccc1a68e47058a33440218eeb057618e432c818d1056)))) (q (q (ReplayFast.packedGroup 6 0x4d1445e5627ac4e1b32b1ed63d18e22c2427e8c8aac7b58f428084ff18d158f657e84fb160555560eb9554ac77042432a9622aaab041418f9554ac73010c08c563784ee0b52271c37306de138aa63d511298d58d60f983730c9e164a496c92b125a164ab19c27705ad026e171809aa3730a6c8dc47ed8fda20dc34955b3ab662bd4581810b15b11a56321866a8d231a5436b8690ac630244a1e512b841a44aab08c4e92c22138ab17c07b043558b66328c4918ce50ac6364b9f8212041c5cf4ca99952329c2308ca48e9f1e543a7562bac560bb41748af4ac572bec1758c2aac53316462b846118a9589e39c830f0f4a0d62b12c10702f5588ea82868eac430bfc10c561f81162e3ab0ec27326cd586e0f2945aac3304a426755ed8d92524a5dad6192bda2ed2b0cc105020e3442af6c109181956ceaf695b3170d57b6082810718615766af695d8ac2f04140a455c7ab8e4c7ab0ac47f099d584eb098ddf09fa386ab09c50109fe37426aac2ed05c23552639c46708da31cab08c12d09314cb6139932cac1f09cc99681bf05ad1c06092958e8a4f017c388870082bb14b4293815d27a5583618786ceac1704146895609a70e22f2b03c66f09a144e60928148a21344e48844d13839e344c0a456058a8614b2a4bd49700b90e16020838499fb33f40a4560381ee072aafec0c52bf958063388125269157fe17382e1184d57f603a80792b06574c22c531ba636430c85c840b217557ee0a593450d1d57e609882d89a1729f42348d0aabdf0104af7531f8b664c7aafbc1b909d157d60dc8564abe711cc2338a60aba303dcae855f18ffe1e8aaf7d36b2b313e8601c8fa11e15025e01c8fa1012d05160828144abdb3f5c7f48297204157ae17f82bc82f705ec0d0817c9dd71bac77555e9835205daaf3c2af098653f2af2cb511b020bb46e055e39b1634f41708b5aa8532d341758db4a3db47041e28ff089eb13d427d8b74a36f075ca145109a3da442414d91b6ab5356a48f28419211d57862a386caabbf577c1e483c31fe9577e7fd83c523c157760b1830ca68f19c49a39450abb7012cad855d99fae3ffa9afd35f06b1575e09381251aa157569e9852aaba7014c26d83b0aba30c0414155cf8e1e017aae6c6eb0a9a1b2aa6fc00f29bd570e8e095c31fe1572e17f9570ab93102c41755b7808656daae3c76b0f860e7a0c1c075030602baae2cc7105da3152ae1c3bb2385570664582ed18b556fe1718af6ab7b05240d48172ab77064c05655b98a863242adbc18d022e56d601080a6a727073c9c955b382122e5204dc6710d25025e04d8003012d56c601a805f2b5f4e9441755ad885e4e62ad5c83b104556a620b841f2109569e03b80aa9d67063c75955a581e60a02ad1c63901c209c2087c10f00160262ad0c0e12ad5567e03f821aab0f00ccac354ff8b3653fa3b8c63d0ee13ee62028fb8a8ff13e4a3f554f80da553a9b1c4f526c53a661568e989cfb0a6473e4f4b80723d2a418c59710613d0e0178f42a9570a8ca55545183aa51429bbc1df26ed562e2da958aa9fb1684a7e5535807254d2ab3c03d2acd103601d840ca61b07a49864f5f806e3d7aa46c03b29193b762cc8edca9d30cdca744ec9868e3b22a15c1552855145629a8514ab331684acc559d825e0b62a0dc32127d11e160208784a80b151ca0245498a92506a41ec3651079203e0f4880eab3703145a7559980820e02acbc04508564f1aacac5a1097e53f29acc4af26b1564e28d83faab2316d42db86f4ab1f19c4167558d8a8a2c92967c2a3054e3ffa82ad055078a0efc9675055a0aa0edc825558b8bca168c2c9558980a2072a89cd13905320a5c8bb5139a2720abc93655879dde0172ac2c6490505560e06281ca917b075c0a448bb917622f42c9558183a607640eb8a2aaaff201c3f0557baaf655f46748105168d55f60858107162d55ee5718bad02122f7aabcc47f0a6a460aabbc61f0b2555d62a083e50ac606dc0dd852d0dd6116aab9c1e50ac153f602094fcaae301dc10e556f8dd61b2aab6c6ab04e60cc418481bf05a507760ee8360a87b074ca1e4ef9892a15ec77c5359807a0abc9ac556b8c7209baab4c18d27b9559e15181faa94300c4a505565831a33c2a03c03d280d558e1da932aaac312bc32c555f831a046aaaec0ef00860472a54c0412951556e03b821aa93300cc0259498a99b16ac02294ccaab30114995555785ce55560a4938706b1554601080110231553e113817101315536025884aaa9711249f855498f0209b2aa3c63d058a09baaa2c5eb0439550e01c81f8aa6f191407782b505053af62d08ebca7e3013c2d9839ca6b318dc9f89358a9db01142d594ec8e0b1c143e68f20aa67102c2ed87e10fc61f343da83e1000620d2a92c4332a0316ac9fc440d881a0e12a7ec385285a3af2a7dc0830bea0ff2a7cc6450505537e00c80a6a9a70bfc19e4cdf8082337aa46c42307095206077811ca7e34fc432d5443817a510aa33c5030ff21ec29cfc0bd0c2e4e7aa2bc0f10929501e15781faa6e717a41fa53698aa252429b1c66f0df24d86176835d26bf1e9441d8692a6a71ad40b1830aa65b0cc49ea532981ea4f4a991c1b7280d4c7e0278206882301bc2089532a61b08c44075015844640527ebcfd705320a6c7ea4fd79fae0abc7f74fb980de176ca7e4fb58b72) (ReplayFast.packedGroup 6 0x2b7e37c83410fda2b7c57481d705da46dca1b8ae1237e484c577c59b2a992ba65748aef15ce5a845764ae186b650dc3d485fd0f3e2fe45fe884317f52b7e6048c1718265a845ff4837834620dc19083151896118c62648378df20d043f6831317222e4c5cc96a1172d1fb637c8ae117a22f4c5e782ed0fd9068eb728b9b06262f520bac6eb0d9a194cb26808709da1844377960f27a24f9c0a682630346302c0ba878d0df650dc7258c010bfa2e723c6cb851aaa5aca0bac1750f1a2bca0d1c6f9178630f47258bc12de220dc0d181d70f162b7c593958e987b30f40eb81d315d2118c5734c3dade20c84b7988410f564fd4171897908c630f2b79c6f901361a343378c40ade32f0442087ab27ea35461768b2697831be404d868d0cde2f025e1c6f91aa21a3441b88410f161eacb77835d03a62f0ab77c2e305da2cd2b76c015004602baae2d5c51bb15ab610694429bb3078c06e4b5796ae5ab46e984f31bb159863759660ab8b094406d825d16525aaca0485630a86523c37586cd06620594b4c498dab8a2bf20b2c6f30c3e188c9c895fd08b202bcae9801302c92286450898c9a4b460c255916c967f34941708b3ead472d34b518be4ac931684aed53f58df60d72614c5a12bdd25e617182ed1659228645082ed12f1306e0839648969303bc08c4b29a862306a3c7c5e5178913466968d9b020e30a21f6c8d92aee2f72094c4d116522d24338812927ea0fb2268c4d10346073c5dc8be10ce24fd438044d18f1e2ee46978d3128b219bc09384d10fe21d123c7c671024a1c043c787f30e7a13440a48da5020e2f82ad5d5ab0c59504669a8be51b521c040e7941128b15bae09e9142add31bec31656e78cca1a7aa1bc6fb286d5b96190831518a15b8e16c964f2dc2027e04f80a326413e861118fa082bf4f9c0af93d4adc306e40e280dc9837179412e8bc58b46183a3c6c321298e2c220bacc0b18361bec1ae87a50f521e343a48bc5064205d4584810719152f165e283ed1829306e60d832119292f0e578870117855afe1b7836d07a92bce5e282e115e53066b5f82849817075c0e98af297af1e7c3a496e118162f5c600942b18315b866be8178931b26344624d0d86324e2c6869464adbf15342224ccd999a1a42b6ec50128a15b6e0278208adb3022c29b90ceaaab13e4aaa56d7874e164a0bec10502f95b560eb81cf1491497e8a1925f052e46fab69c11905715b06b608b40ada303ec24c56cf8a861b2ab66d03307764a4a521d6cd14862a7c1758a3294870b9c1748a42ad9b126c53782ed145d57de6ca847f1b252a26afb8564950319c4171935e94632a2451882ed05ca2a02544ca9f14860b8454456cb88d22f72b64c1b70ac556f60e781052b791fb623f87ecad8f074cb634eef9dde0182542c66f15095b1e18f935ead8b005401180a8ad870e9402a56c185d6338a59cc2770ca12c9e57182e315bd271659c82e3164d22864bc82e3114126364e282e113195afe379960381e6580a314c5870b1a18a2b5ec6f906b15ae61b796b8ad7716ec1d956b986e25964b5bc0c508b12c365868b49168a2ce45a596b5868e5a82b59cb851bfa5acc60d47ed8cde1fb4326535f8df24d7ab59ce1b2bae4e4aa65cb3505c62d326aacd5529955ac66c58ddf05da2d6a6a8c66f0ce23542a41d59d29055abe0b68096ad5b13fc27c8dcc96af2d545ab84f116b913d627a84f70a0213f470a44f589ea2dec2778b7ead571694b235429a85233bab54c5bb07555a9e0f18560ad2f15dcb4b56a5803a0064007932100a95a8e0838da8ab07049c764416582ca560ab50c66f2c4d5a7e50489df08c227dab4ec9ab136611844d75687ad0e2d02aaac1272aa92c6617682e91631599637c86fb1bbd05f618f966528aa05f2b4dc5a32c8d5a6637986eb2b22591cb4bc5790c5135f60a8814f1af9334e3378cd2ad2b35646ad84611aad5a4e2cc95b0ad23074c18f966528aa05cab2cc5852cb15a3e2f683f8ad1b0114053568b8bde086a03fc07f03955a260bf80ae909b19bc4265687968a11845a15685801e00640575683808602bc0108118ad032f6c5ee846117b159fe6cd8d9108c23612b3bc4ff0df20bb4b3b567d85da59cab31d6630e6959ee00c83aeacf311fcb2455e98bde08626a0c2ed0df2041cb3b95e91a8159de19081070a72567ab3ac7f30f5159ce19081070a6a567a9c9c1070a724e4ab1dc1270cde13fc175963aaa0b54143494bbf820a04245df567189fe58eab37c2e505da34d2b36c48d0a8e14aa4bcc8a905ca25e2b35c31f28c959a61968c50accf00741d7566583a60c7c1ac566382a21c22b30c55106761b42b2fc5830b1218a2b13c55928561a8c373559f839e567c1ac55e983ae1be43758125185222f43299626ab3f1e943d487390e9257a2614c1250ce2588a5c5c2e709350c461888b87062a30a2188c31f06222e2a183c3072b3e0c220afc15f043559760938cfc99a304943388cd0acb7182c36556598b1618a2b2bc14f06324eeab2ac50b291d594e0df830caca3041cb11564f83e60b52b26c5ef2ab557a6af48148ac971bac19d86ccac9313fc32684c70fd21fba373c7ff0dcd04563798181022a03040e556478b6a175ab22c5e50c1d55de3119576ac87461424f916eac83005c01280aea2eb45ac8ba83bb1fc558fe99b8118a68b)) (q (ReplayFast.packedGroup 6 0x47fa656cebd0b420104a294ca9893e47da651c04b009a466a64fd14522a612ac8a54c9d9d7a50b4acc4c5f85822d2415d4c5d98ba130c25692a898bb4a4c257928a98a7314c7ee8fe109563fa2629cc53098612b482f4c53a0a212bc8244c51895a47da61ed5331939309631c865a9837105cb494c198f5e4cc41f04c17a3be441c25791e697fb012cac34be38cd2198430c4129862a04a25ebc61f27225ada5eacfc5044a3f02597c2e3165d2f467e990151ff92f260258ba097870894a0b4bbb8096166c5d04ba3a21a04ec8e34ba180664e140fd40b188a202c25abcb5725ca4bb425092de96af2d5c24f84b726012d5e98284ab25f12cfe2ed9400967b01340259096822750c40894b2984624ffa586c64f2da12bee036822329792ba62cd81fa95cb0ae436382bc95c316649d3484da01e08947f8478da46a08948e0474f9b722d4427f8dc08c530894a7f416582ca2f6462a831b1aad13d627a8b56822b1bac3668eeb02290fb6a638afa822b1984abb411396520454b2586650225045612e825104b22ca408985cb0b6a175437586650d9a0cc4af486cb0a620c3c377869f0c22078c2838543022a0e2c1d5965f0162124c1f680dd2dc202cc16c862919525a04b3f96872c525a5408381cf029e08340bb94d1048518a63a7862927d21ea43cf878d18e658b23c6d3e90f421de43d4874903a650dc2fe878d045608c412191a71fda0efc657478d82f603f43c64629909a18a46218c7b160e0b8498d46298c5203f49f7817b012235c2426c1d306821d043a187930f460d6c1aa86d50db62cfc0a7870905f60b1caeb8b348e9f1d3c268931b15ca0b845dd43edacbe124caf485310c22021cb4182bd04c60fb465496812cfe5a1cb149695020e08348969127095644c21f6c3ed03a61e3459e8c7318ce118c632478d83a618a437d94371c9617f40a8814f1add18a65e886291b9237446ed8b5b1ad632d408383d9225518a62308d751c062dc465f820d06ee041c89343ed87da1346268846d15c113465ff846118110fb65f48ba317e62e3c11b8bc882cb05941908315189105965c78313179104a60a78e4a8227097412896b90225045606281e30a86059406e411384ba094409481c10376071406280d90c520fb419d9317032a044c08a43ed825207040dd81c5017e031406c8ba10dd60944b458ba704ba5a5cb2f968f01660964594948f0a0a158cb0284ed0a621e3426883ed15d2364462b8b431ab236546c9810706362132574c53107a6184437782d926362ba437b8463161a2f061728d2c95d359bc5a643ed97ca1bdc1f6478d8a6213b430886ef07a60b643c68bc10e9e1bec0e9844b06b61ea43d0879f0f262ba46258c7918ee210c63a4ae995d225e45e1478da63620fc0e98bd3064202443c685fd286d1e36b77878c97a7531cadf8b0897a337bc6fc8d7116ce32ec6fa8107041a11fc8964b27a186101c950474f86822fdc5e58bfd15ce2fec593855902aa075c093874e967b2cf46408c51191e2c1c612879b029e560a5e1c1d30e922f0c0a793ef17a237b40838b6497a30d042aa9419036a2c440928c9e978735b46b7967316752c9e5938b90978337bc63d8bff16ce35046fe4ba786620c2a5d0c25104ba5a6259ecc9127163142593cbcb17fa50645d24af382a2053c6b44ae99bfa37ec5b48df11a861bec170967295c3119c5fb483f9aa22bca41bc7990efa510a28ad0d1248a088c8eb444b862a0c8462541758df233341ae4129ab8a097412882591652034430881e3291e1414b3080dd0ac613b4b4180872c9a14c42a18ae102ea04a418783310d8e2c9cb2f96972742134415e826308961bdc1f685151b222d0c6ac8d951b26041c42645158dee2c340e7883f02a205e43a087470f2620949c5862d0bfa311a225cd971b4236c46d796a307b245e2094cae12dda14c4b2680872d065a1437586110dde1b3477586530cc255dc9d096bb0572098c268812918320b6409185150dee0fb42258ae9168636540e7883695d31bdc58681cf106e20fe6d38cad18be3584083820d0bfa44ba41bc15102f21d143a0883b0f261a349c5866f1abd112e2258c570fdb0c6c6ac444b8fda1bdc58681cf08951fb662f831b1ac1112e37b844b1842311c62e96b518b1112e0a88555063617f46518d5b089618b41a388250ea50fb630883ed17422f1c5f18bdb2d6a2f8228acc611b2e2f946d08db11ac636bc1ec831b258104a626886eb0d9a19843298eeb0dde583c9e8814d025113466cc8da308c636d2094c7ed106e04a45a18463168904a609482e51a6634bc698847f183504a60e786f709a204a43488463089220fc6c88d951b261e7c28a4837969a3554a0847ed87da2f942318bda82eb14c4043968309da18443778175061e0cc43638b272cbe0af460c82d902461fb46058bd70f361ea49f28e23192a35fca0c8cc88fdb1be457487ed106d2c9e30f939107a21162570c6f315bf03d424a47ed8df21fb456f8ad9172e075c176866f26bd2b7e57081d715ce2b6c11bc5fd046d20de37c8341182e2e9c5cd8c1317aa155435194190cde52220bad6ed0a62021cb4184ed076a1bac30886ef0d9a3bac330957702ea0ae41318c1905b2048c41b8c0b18a62f5c3cd87a927ca388c9c58d7e906f1be441b8adf15d3392c0a8814f1ade35dc59e82ed2725) (q (ReplayFast.packedGroup 6 0x39ac1df83c900623e247d985a70b724cac007804507623a6c77684d301aa3e9c2088847095253847dd8433084e3ef47cb87cd84623ce2208c7031d8e169c9958eed008a3a6c3f387e10ec61f349c98f4f29c23ef4ab38433085215a47dd84111f2d211e2aa855701c61212381cf2b1efa011c2d395631e563df442396e51f2e5bc43e9855908ee1c0c7de8f2b1efa53b473580d51d351c0e7958f7d0b4e5b947cb8847008e15642aa85570bb60f6c3e587032dde5b5499556ef9e563df42d396eeade710dc05656f18ab2155499883db07ba176c0378fbd29da3a6ab77c0472ac55b967958f7d008e5bbca9284271f7a0e34b728eed0eb64e4c7b08e9aadaf169c3dd438786da0e1cb6b56ef8aba3cac9fb8f7cadcb0ed47958f7d0ab2155c38196d5879e39ac7c496cd809a0e6ab5cc0470b5610a43dd4847ad72211c7cb56b99e563df420284032d71211eb6688471d355b367958f7d083e1074b5ccfbd2a4a3eea423c3ff1e563df403c8847031e3eec20d95011f79211e7958f7d008e211a795ceed1cd65ae42d096cd2bde5aec06880d51e563a6a6d7c18d1b5d5b460218f60ad771564b5d56cd88023e5c20c8415082e3a6c7dd8fbd0086063c6d756bbab321f5c23b549f8ab2527a7b0c18f23493caeb5c8f6124260a1c7954f6187fe1054b5d80ac9e57168401a855507021ed440495b71ec20c8c1108f2b0a7a4f74b5dc18f1f755ae61e283c91efa4fdc7d9463d8c7a09bab5ac4a529f90f862ed83e0ad6700bc02f554988524e3a0f7c2c503ea07bc3ac85732a915a8e2a19492a68f0d3433e86f49e8b14049a345c781063d122dfc5c70b7e164ab50d3fd15615a6e30e8563037611728dac015004602aa89bd1b5055e0a6489b561f811a587aa7ad4f503f5507e34184e8860b0c14a0f51b5a20e0a6c8da5699886653aab4bc64b0c8e1bd2b4ac4a723bd47d625591f4a93f56643eb847481ff017407f949ead0f073c0e88a368faf1f5c3d956818c8218fc37a567f8d560c32b37c1d906260d6a7a3cf470395599e2d185d6a6ff041c279814926fe133a33cc7430f460d5233bc6790cee164aa28c1d905c229fca28566194fe0522b26c5eb2ae1592e95192ad09564a32b1bc66f09f21a4a79ccf39269e3c82b19c1270cde1be41ae87a50e721fc441d88bd0c9a12bc3475607824e13e4b035475a8ea098219ac33503b9518e0ea94629d934e1c9fa45138c2e0d1c2aa87a50f521e843f88ec90eae144c267547b80460fea032c67b09d1018e032800100c50cbe197947aac5b142c2ae5629808a58162d3932aabaf17a41fe55c58b7a1bd2adfd5910bad32c630986151961563e220843d2b0f16ac9954d0bad9a4a7253acd0b2b0e29c42338a74ab0f11cc2358cf49a17342c67d43ad80a20eb2ac1d49304c154d60ec835aaa6707640ba552183b24d7aa63c5870afe175aa38c64309253a8e2a79490951f161cb33490f921e24440154a7b8762014422d4a6d85ce0b84751438d808e0e32532c5f107e929563548a5515aa222c446947094ab1aa4a638a9b14f61aa4a638a9b2a420a1c3548a3f14da1aac54786a7276e0ce4532821914aa0834082811b224554863548a3f0d52531c54d82eb14f729eca68c337276d51c62e585c3273506962e385bf27350686189820d0df618540d08243034a06aca3841a18ef61de43ca87a105fa06849f254c78d520d44445888d04c252f62e085c927353aa62148ea8a913344453b846b1a0d51fe0f4804b1d3f3a7c0fa54698b6a546a96bc36f25ad4d662cf93589d33165c74c4831806e20c2690c18f1a412b862fc8ae0974f1aac5d3545383aa5b52a0bc6a92c095046317969aa78f1a04b1953b18d0258da380c2e50e014e4e2cd9534a70b1a1cafc5363866651a299ec37126794c761b7931ca6370ae436282bca62f1b2436182c0a5ff107c20290baa5af16ec2c950eba1d6105c20f840521a94b069608417083e42e2960d2910832430a92ec2312341487e202928895f700e457d45159b6214528d2c42f278d4286850823104564692850d0a1044a4212510ca1d144211fc5094db1a43e36c2921c5ed07e9112e62b844b172143ae875840708324b5a875d0dd080243aa90fc233045208bc83e4db19b62420c112909e9b6308c46d8512b9092447425c849f230d429e9e7843ca117052c6afd38706a91346268912a999b357c8538ccd044e422c2559090a14f08b411090a7095642b2909c5a1008254828ebc4af21ad42262009088a36f36441908bf8a35341ec11391949abf357c110822d214131468d48c51222546a625584c3221536be03c8431015d2f0e5e18dae9fdb3fb4711519b82ba3d2401093d3243d44b637b947ea2572fac5f9846317d1443e0f193a8a12f041c82fc3d908fe45e26bbcd7727e9405613993e69fdb468411590809dff31a458184f719093bae083959e9c47472c8618223247936c6115823323452f566d88bd497872f0c8d5822b211936c611582311fd936be92e90f5044647ea6bfc119057935de9d896e88187030c06e4d7583ae4d8a6b8c0711dfd35be25184b525fd35a625d84b30942460a6b0c1a318c1357e8d282272109313e62d8b95062a313a6a8c22d0442424a6a0d0cd23aa088c9214d2f84423f12666d1af234a12ac8d44cc9a43e3d2265fc2271fd932ee8fa910f095e) (ReplayFast.packedGroup 6 0x1f443c487bf1ea6064c3e782251e3a55c49ee82f105fe3abc79991372b451f3e7a082a503ed1f2e068853d1056205c2b48f690bb656ec7a987bf845e4eba2b4c0d10af2330c7b687f7015914f62bc93310fba1fec7b48cc30e063db2281c2071d06081c7bc803f00c615ec2ac850308ee1f6c39087631daa08c401c9379261a3c2c9b2828705323abc78e8f531e6603bc7974503840e1efa23ac207007e15547ba85a31ef23b5420d85031d0611d440d881d10161d8c29e9379261a059c143811b1d5d11d676a85a31ef208c4031841b0ad23db42ca85590aae180c2b787bf08ee1f4c3ec86ff10120e6471c8f65096611d47b847bf81aa394a281c207007e018c2d18f791eea106c2ac85550a063da421d87fb0f9e1f2c40487d50a7a11dc0b380d10159140e1038e53040e00fc7ba85a31ef2106c2b48f6d1daa018c2bc85570066140c36987bf044a3c749e7955b05fe08ec77d8f330532571c5748f650ec211d44058f71096638e23dfc0791ef215e43df83fd0a4a1b2a3dfc5550aae0f943df8c6d074232323ebc5dd27fd140e03c803f040e3dd42bc93990b463de420d85691eda3b5403185590aae1efc23a8f71096638e440287d50ff211dc28180d1027a02ac0218eae88eb0f4423a47bf8af216542ac85571eca51dc026955b07363c743df85dd044a533a3d8c0431b5d1eb61ee85051b711b9603c80430155121603c80aa87bb155c6f5437d9a423ad2103c03f00c615ec2bc85a31cc61ebc3dc837d26621d8c1038e671c8a105c3fd80410822396472e851b19864f6c71e930d1c81081e29887b10faa1ebc99887650af216542ac8035108e081c20b87fb08ee03541ee8e731dbe330c76d43dd81a21ebc99887fb0b2a00d4423857b0af257bc9098225055e0f7474684851cdd0f761ee8eb519863ae21eec3dd00f201dc78f44859d423a221eec18f19e10f6e31c829904d9081e2bc86e50ab215540d986db090a1f5cb5d949f01aa1eb431683dd07b6208400380710ade1de412182071e11398e2ca8e63006a20bc42393b30fad398e7338e4500824eca1bec7b510120df47338e63082e12f471c437d8f5e1bfc2bd85950ab2155c01a884706fa12dc25e84c31f563e7c75f94b32d9a3e0a1bec595006a211c3da88090aaa3a641be87d70a763eda1bec0350f6a20243dc87630f5e4cc420b87fb1c720df47728ebf1f22034406a93651d263d7403c95649d331ed44048e9b082e38e474c8ee49d37165401a8847090a1f5c74cc2af242539ae25b84bd1f563e6c7508f8e9c73155429d47d7882a1f5a423c4ab108d1f5e20c84010fad211e1c1935709051f5e2bc85a30f5b3edc74b8f9519863e8a241c5550aae18dc24144858b463ba21bec55908ee1f5c1be40638af2168c0318f79090a107c20d84051d063dd47b48cc31eda1c0c3ee882b0f5a1fde0c781931d5e3a647a947ad8af2330c7b687030fce1d8c2d18f791daa469401680431d5e0abc57447038c6e15542ab848b01be038ca9c8eae890b018c2428f65077e394a2b4c5550aae18dc25385692afe120a2b4c555094e14ea242c0631daa16542428f6d0ad23abc25782af108e00f478b456980c612147b685a31ef23b542bc85951ca600cc2b48e830e061d649b681f903f63d4c11282991e3a572c7994703808618dc2aa855726621f743fd84831ed2129c7b08f748ad300cc31b85550aae035411893930eb21d843ee871f0916002c04a448580c60ed423a8f710792394a23ac57b0aee1212031c5a3076a0f141e183b700c611d4730857b0aee391472a804108223974242c4d30762006c9e944118aaa155c2558637082220d223ac5a31ccd10469ab848280c7105c733403f8822018c3818ec70aaa155c23a8f7d007e106420a841708023a6c7dd8fbd1f2e17a46618fa701c612b424287e30f6a0e0c2d08eec88eb018c1ff87031d8e169c73594d71d36107c20e84751f7a3eec7d396991f66155c09e84a30a06211c3ee87f688eb018c1ff841f080e10747de8f971f7617a4ac980110f75018e7358f4f0f5a3df420887031d8e15642aa803100c611d423b862b01aa3a6c77682a31c721f4478687110eb6559c57485691f7a0f6caa48f969e1b04ec018806100963c32031c7db0e2e1f4c9988f4f0e063b1c09d80310f5a3df420885590aaa528403180611f12035400383cf1d360f74a19842b1f2d38e63b1871700620a8c57494a11f7a3e241e794cc80e701cc03c845a8ff715642aa85db07b51f8602f87170fb51eb67a787031d8e10443d687e11f651eb62ab84b90f5a04fca3347e18fc210442ac855707a23e24735804d07361bfc3d795991dd91f863818ec7007e10443fd8fb30fc216541c087b90ec63bb4ab38f4e8ff710443818ec70aae12e43d687b50ff6140c09f8f4e8fc31c0c76384110fc23e9c01f8e391f7612fc1bf87af0dfe155cb6a8f8909a6373271cc7031d8e10443f08fa71c7215642aa85571e561ebc3d886ff0faa11d431595632daa3e2426985411ba95b562ab839f1e19558e2aa85571b7a36ec28e8f398a0e56fa795c7031d8e10443f08fa7007e38e42ac855527660e047de85691e5610b421c8f971d360f6c3e587d508ee03547354f2b8aaa155c6de8dbb0a3a141c26a935b2b7d1f8601f84ad06fe4d5c423441188223df41e28e6a88230ed43818ec70ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x223c3e5473b8a0a0e2c2b185590a0e14146e585551bba0fbc4ee81bd03be1b945fa873b0f8d15a6031838b007e1f642b387db06e215642aa8b6516be22bc1f786a90ac61b2c0de85688fb7524c1b880630ab215540d381b10db61f6c6fd8de91b3227d41f7847b2cc20b84afc8d428fb7153c17282ed270a34aa3ecd4931b7237c45b08d9105da201402d96a08e7712ac25e8f9e8e07167c25382ab0bfd16fe7418e9707a650321f8c3cb00020fc41ee87030aae4ff422943f18e061cec1e5800106e2018c01f85550aae0e2c2b38f0f07e227a46f98df71b760fbc34d856327fa06f455984731bea18742df86ad0de90fc62aa85570ac64ff40ef87d91baa2a9c5f783f1011614e474994211d7d1f662ab846f06ee294c3e3c5391ee91c0e0009493079613b401f85570a161c0c6c983dd1bee2d8c17687c70a9d1c0e2858001292613b437181a70db6155c3818e151b4a4d845ba470380024ff4285873b079613b4031803f0aae1f1c3818ad108e2174c71047038ac6077c0dc93fd292615542ab86550fb22df451e8aed07de022c35486cb0a721c0c74947d986e215542ab854f05ca0bb44dc8ceb1b5a34c41f793c705b21a142c947c787a6159a39dc3cb000213b437185590aaa069c2ab8de31c0e524c6ce83e51c162db4176935f0d5258321f2c5570ab2142c9fe8dc508de2af21e5c3cb07ca155c39d85590002524c6ce84ed007e1f1c70587d907a637fc5b685670f811f6639d83cb07ca00043e3806308ed1f1e2ab85590a164ff46e28abd08e6174470447c185da153a39dc3cb0002018c282850708ed1b961b88525091a1f622b3c4c309823dd223bd45b0d5206f4b2d95be879700041b884ed00c615642aa81a701020f2c2829493090611dc45f8b6f17062d2c5ac83e708f650c4afc8a3f166611cc5408b81061e182c3694477a926155423b8ddd1b1250241768bf1020e153a23bd49306e2018c2ac855508ee288c70683e708f6159ca4985551b661b6c9fe945115a9159eafc8d5288ef155423b880505ca0bb49c28d3288ef00fc1b88555077e016c23b854f05ca0bb46998a9b0d0e5b8a2a7c6e3034e06c436d950488ef130425784771f05120e27686e30aaa069c36d8e1916ee4d846d34411818a11721e5c0010a0e02021ccc04726550206276803f0ab215540d381b10aae381ca498dad010238749fe8b252d3618745668c11072a158c0de8b7d0732387c2858dd51c22016c08381470e761f1c1e584ab097a3e7c1cdd69709250e6627683990f9d02062ab8555292636b427680811c3e38441ccc5550aae1b8c0d886db28122df4608810705da4d1434940818aaa155c28593fd1baa11cc56640018a9a10442e9841100c6020428d94eb07a20ed42ac855700023db472e8f81006a01341cd86ff0f5e4ecc9c78fa2800300fc20883d100c653ac1da85550aae18dc1cc80010f8a1f0438b87e30906122c25584af000a00247298eaf00be034406a86e51d050e667b2854f1ca900062ac855707320e6c2b38001009a211c729454f806a167442340818822020401f85590aaa155c6f98e070f9e142c70f86551a2a153c70e8471159a031408983d108b9153e2e98411810215642aa85570822150c6f98e071baa11b42378e1d2b362b32291cf7909563e8a229cdcd08de2b12208c0810aaa155c20884531be5104620884538a46146c0408063007e156c1c583ab08a616e4ae981cb1c621f6c01a8e24875716e41d54411810215542ab8dd508da11bc70e825d1599020603184110a86153c040854d07ea0fec008807d0a0a0e3c7188b0508ba156c3fc4b058dd6187479c40818a9e150c2088063038202041fd83fd084e10b42828b051ef2141c129825b04364e143e84b058a0e591c2eb85b908b9153e2a184110ab6153c040854d07f5206e1db8e54900b1b8c0d381b10db64d222a7c543082200fc2ac8555100a135c40d83fd07ea3804008807d0a9e130c68f8e290395206e40284d310360724379845c9037201426b8411039601f42a69592900b150c208803f0aaa15349c883f5100a12ac6f685050832373c71383b70ff23a1a402c5551c663a343fc84191f020edc2828dbc8ff71874b2347f989b61fde22981ca8fbf15642aa8e008fb716747198e25078a211a3ecd5910b251f5600a802702311f4e06a8ba08823150c2f685e90be21534208806329d63de471b803f0aaa141437a84d509b23e8c7c38e6709560eec6e744118b02104431580630a0a141c2eb44118bda17d42f8858100c600fc28285070bae096c9c284110fa2109c1c544118b2e10447228e2b006a0f1437a884709aa3b7a208c4170082527c20883b7078a39742698e548fa3155478e8f411daa0894649951116091f3e2aa85571c211f2eabb845708ba01e4066802a86fb3a247c8837d1f151c0e2ac85550aae183ca0480ad291e4ff428285431c0e39d42cac61d277115a6307861d0d521bd423dc67f1e99018e2d3806288ef3e7c2698faa88eb006c08c4207808e1e0a031c579007e1564031820708ea11dc1ff85a31ef2107c2028e831ed2330c7b687030fce1f7c3ee87630faa20ac3fb8ed50ad211ec2fe880f1d5e010c8d244778b4611da29ec1910a070ac408d447788ea081c01f80630af216542ac8f790a0614f43ac87d3102e11dc0688ed50f9610bc7b487fb0bb6) (ReplayFast.packedGroup 6 0x194c3718555034e06c436d87c109b637745ac87c70ad315a417682eb1b1233e40f282b306c11f1eb11810728122fc21d4c6230752117226dc3a70f821e2422e83a909b51e263c4800089b70e9c22e84d909b60b641d3845d09b219fc3e084ed0002155436d87d11c621f1a3e8c3a708ba136433f87c109da00042aa86db078a38943e3c6f50be20dc42d285d70b2606b4b0d82532862295445f898528a226f23e0c69d000119fe1d380010a0a1a74000867f2d021e2630e96aa8cff190c32286350aaa155c1a4834d1c8e38cc71680e909161f9c7178789166e551a2b4c2e526ce34ea1d3c00109be0e9c37785690c8657d427345698dde138c30f80012c220e842b485ad2656005496b4569800219fc216c5a52aed0e9e26f800108b611742b483a10752159c33f85a50002159c21683710aaa35942c983e70aba523c9b486c7074e31b40568db08cff15541d389d48acf0dc42d6932b071600542b3442d86e200042ae867f0b5217a421681ac8cff3de47d784b9093e3b0c9ed8fa28b2b1b0c2ae4569ad02190c31f81c709cd12362d2800087e30fc47ca84011ef100fe4428883007e153c3779577091a139a2a7c6b10dea116c33f83ef0b25148e1e7838a87e3101420b8f68807f160c2c383a907e1000601f800109bf150c2ae44c587d6151c303843a87e355dc22b845d07de0714a0f8592874f0e9c7b883c51cc10e9e1e483c31ca50df61728f44836751541ac41ada8f6164a032cdfb08de2b52031c2ed0a02153a01fc001275606cc031803f0aaa1b6ca04855d291e1594298854d037206ec0d6935500ca139c1b786ef0cfe19ec341837d0742116c2ca838b07ae171c3e383a71b4e352c5638b771c320b847a243a787e21f5496d85230fa212ac735437d8ab215546cf8e01180e2dbc6a28e0d020e0b8427f854e835b06ec0db81b3000200fc2ac8555035a069c36d85571c0e36b47088c11159a37cc5be846f08e2022c6ea8e1d28b22d3c30e874308b61e8c2e3837d02362e9c646966f1af50df61e7911c836700042aa855703665024708849518221574a478013004203c42a68acd16fa02a46f98107011639ba0d9c5550ab215a401f806300020e9c03283a11c0228049d58d9f09be11f41b981ad034e06cc36d94092736301c2ae948f0aca14c42a68abf037a379437a8b6f0116490c083945906fa1d143a387430fd61ca43d184c501ae050c1ae4065a75615642aa8565037206ec0ef84e900ca1bbc22e8e011b3e38345b78c07020e13fc3e043a78aca15642aa8557037206ec1d38e0707470e8c311845c8f9f022c72545698aaa1fec000948f0b2a15940de936927560dcc2ac85570ad237546e389d50f8e19ec30e81a50de915a62aa87fb007e00043e7948f0b2a15940de8063100a15a4563846f1bd920162ac85551bca11bc55f456986e6155430e969708ba124c2b484df075227b49d647c78aaa155c6ea8dcf1bba2fc45ac84ff020e1f1a2cac8051bb616546de4805900a2b4c2368ab4900b11bc2398df88ff700043fcc54d0ab91f8e33d869e8f9f00043e5c1bb0ac916562388aa88ad30ddc9ed838b1ee212ec757456787ce164a1f8c3f11eda130c75c43f189560fc2297c45708b21bbc0e284ea87e312bc75743cb9f724de2040c1630a5d000600085bf0ace142c1e580010aaa155c6ea83f11be615340404567879613b401f85550aae159c70f87cf16fa195468a94091822041c2a782ed29a236b22b3c0010b7d11de20084031ee90fc62ab85550ab2381c236846f1c3a165456643cb800213b403185050a0e0f2c2a6943128b6524c0dd847707e21fec22d43f18ab215546e38abf1c1a2dbc6cf805b05da20121e5c3cb0a0e14140008063071650241f885670ad216fe2a196c9282d15a62ac855513de37944f6845708b613641d481c92759159e2ac85552c8e504430e956f0a8637921f8c001007e0df47b483f1282210147bc437d882a12ac20c840109860df21f8c00100c638c47b48405080e100c7bc8e831eea1af4ac886f52b7e5bb4b20867f25b50f2e2838505000213b403185590aaa0f2c6e18dcf139e27442df834907e2115c26c83a90f950f2e1e585550ace15a42a0825904b62b1c2398e168ad3159c2b487db84b2096c55887d988e637ba2b4c5670002141c2b480630a0a0d2423783f10aaa115c9dc836f09b20ea456388830f971bd4358c6ad0d62164a2b4c5591bc211bc12c8aba8acf0f2c283854309050fc603187fa8797141c282800109da1564a4984830b7e0fc47029575079637c21f8c4ed0a0a141ca4985bf090615641f895751b362dac176880500b650c455d43f189da141428394930b7e00043ec83cb8ab211b423787cb0ac64ff40dd8ac90c3a116a000c4ed00c600041e583f10a0a524c28385690ace120c3ed85bf8b7e374a3edc55908da11bc39d87cba7fa2aea39dc37107de158c9fe81b7037a220c56486e50b824e5429545bf8dc6069c36d8b5526c236122b3c4ed00020f2c1f885050a0e15a4a49806307160dc401f85590aaa159c2df873b0f8e2d645a988ab07de1aa4365847b0ac650440de86f48f8f153c17282ed270a34a22dfc03f0002018c1e583f10a0a0e2c2b384ed0a0e15a41b8846d08de0ddc7ba8eaf094e106c20e8f6d1ef216fc26980f10bd239d43d88043267a4e6424680c52d36)) (q (ReplayFast.packedGroup 6 0x4e4a36dc34b279e53247b384131d011b5e1708b068cff0d445e9463f8832105487c461b8c36462c97284ad25f1186eb2184b909464b7a2b3c5dd0c0507b60f6806d0df9156606a8fa08a9f2edc41744d18b3e548c2ff442d8d861b1486743f18e164ab495184ab095e4a349fc914c87cb0f948a084ab22750f9626184ad24e50ea62d083c72bdd066e9b18157033655740cc43a78a6a30d20d8c53528ca507442141a78dae1b5423f84cf0a2e04563ff87ee80c7598c0a4403f869e189437a40018aae1b6c0d881a70aaa156437180010ca600fc1d480631c0e1f7c2838b6f1c1a5024603842d05da22ac6cf4063875200fc00086530dc615640d381b10db6155c08a85412926018c282850b1bfe36747058b6d05da10b4ac68c0480c704542a09493075200fc00086530dc615640d381b10db60e9c2838063168a368c6cd940917ba10b408382eb05ca339c69693672c3a0acc15a8d5b1d560c6c62c4063a812018a1eec2b326cd018e1d483a70a0e045400086a928b606dcb36945d07520e9c08a945b036e123426a87c70b7e0dc4a18803f000215641ee83e500c62fac4728a4f17c611cc60443e5807e00042ac89f91b862aec5f184731c050f7601f80010ab22d4c4598a3917c611cc5b8406387520e9c28380010cd200fc32986e30ab2069c0d886db020e018c1ee8dca80c70ea408a945b036e12340de85bf07d6141c01f85590dca018c50343a78f820ea208ad4090a860f94a4983a9007e000432986e30ab2069c0d886db0d5216fc2b193fd06e206dc295864307e2153c31f85670b521b148cd8f490bd2141426a802300f2164c1d387c7022a186c26885391d7e05ac749463f8c8616b43dd838b002614149e9454f8236554415b8f490da10fc65fb8b5f1bc2363c1ee8de887cb0ea401f85590aae141c1f28de287bb0bb421643a7875213b401f85591b860e9c55d43a989be00041ee803f0ab215542ae94ef0a9a379491286c307522dba1eec4df0aba00fc00085590aaa15343618de507e24e841ee448d8a8604821eec3dd0cfe3de2241c54702c111de9958453801e3ed2216c10709fe588a1eec41f082e3a0a1d4c7e70752107c71e813d1d210ea67d7813d1ccd04567ae8f53097e3aaa032c06505da0b8c599406596960b94699403f807e045403285550aae150c708403f822a153401f83a908de045403285550a8637b21d4c3a90a0a0f721d4c565037206ec9f583a907bb045403285550a86373a1d4c56503760ea40de803f00ca0004237847307ba55d44f389e51bde18742d2854e87bb045401f846f00ca15542a68dec807f0194000855507ba1594a4781b9037606f456385a5007d0f76032855507ba2b1c12c850709050f762a1811580ca000432986e30aaa069c0d886db0aba4ff4a4984ed022a141428383dd158e28ec5658aa5152e55d4176838b156257ec2b3847708da0f142d4873b1ed10f762b181bb022a0ea42ae85070a0a06f40db84ed2926019400086530dc615540d381b10db60f74aba852907160e9c3d689cf08e2159c6e885a90c3a153a1d3c0010ca61b8c0d381b10db611bc5b08d91074e37c21eecda716ee373c70c83a780b610b208ac0650aaa155c70893fd00ca55d41d3811507b910b617695fa874f155c56241158ac606dc294806527fa06f40dd80010aae11c45058e1308a61874b4d85a52d02504c22d4065800215542ab8065074e502408a8c11100a150cb5193fd17c2294c576847105da304c30e85a50c7d045603283a710360004329848d0dd604542b19493036e1fac294852b0c864f4c013842c8fd71b8c2aa81a703621b6c2ab88bf2ca22df208ac48d2812019400085550aae150c2a686c30d8e286c50c8df3022a1fac68a448d874e0194000848d130a150c36393b7117d261603283a70d1615742b181bb08ba0f4428648bf8aaa155c6d682ed16f9123624680010c7e22aea4988478d8e4eda31fc065000215542ab88471b5a26ec4dc85430b7e1f1c1f785630c7e164c0dd85bd08b9211e37183a70db60004329806510361a3c42087ab034e0d7240dc5550aae13b427f855d0a862df2402c5550aae3044aba8bfa8ff71eec87547eb8216046c3f3c0011d86107c20b8e6f29de3aba3e8c7ab06b50e9e03280010aaa069c36d8557074e1f449d5855d26d2523c29887e70a862df46d68c11159a15343328df31a2a022c0bec2e702f91f9e2a18e1e8fa315542ab850b1c3e2dfcaba958d1bee305429c81070a86158c75f81b7289e04821d3c06500021f441d347c18f8214323e8c4df0d3a14323e3c6a90a861bd42b4c1bd0ac50e9e03285550aae387c6ea87c1291e2b3423985d11c3901962aa83a7037603143e385690aca141428385631bba15340324569874e06ec00085650a0a158c2b4854d071515a63e883a70376159427685050f8e03142b487e71036394a3f3c3c5077e3d922b4c0010ca61b8c2aa81a703621b6c5ac8aa90ad259c4b118cf9020e54cc5f883351b111f461d381bb0aca158c0e4800108aa136435c86f48f8f0e9c0dd87898a86158a33fc4191d2d159e33f8f75082e3eda26dc25914990e9e26d83a70a0a141c2a18563036e048426985668cff105420d8f788acf1e2422e438b8b5a0e2a26dc3a709b6116c22c861d0742000428396aa89b70e9c28280010cfe0ea42b383a709da) (q (ReplayFast.packedGroup 6 0x1dcc79182f3044207bc7a341699f523b841018f350522039c02085a10dda070c116842303fa5ad4aca87611f323aec38f92f52a9e14b47828f2281cf3b841018f35008216840ff8fad1c6a391c19f8fb1053218e420687211eb208b44ee87590ebe1dbc3c0881f0f3a195c3d8863905e609b49e5821104e20c9c19282cb059a177c2f0823d01ce05a479b47b1a9863c8a390c2031e6a3ec414c80410b4207fc7d694c31e46088c0fe87610f6e110c2bac6c91f51110e25e948c881b3b841018f35053201042d081ff1f5a0dd4747810d081a3d6436487b11f523e3462284bd081234da206c1ff1f5a0d3c3b98f2304063cd431c829900821684110880105e61d643af876f103e4f0c7c68e751416196a101c20306ea04440ff8fad038e07240de81c3069a1bc41a494c31e463d1c34f822307d9080ea6e8f9906ea04442d0834b069a194ca9b86451d7609fca8c84ad05663d2c7ac41ff86ea0d2c1a682031f6207fc79a94dd022254dc3228ee11f32109475d827f046212b414394fc83ff3b840ff8f23044a1664020840d03fa1d7440c8e8a881b07fc79182250082080c7d8859905223d643638fa903f210843eb41ff83fe3d641a7834b1e063e34205859929923a3c77083658bb60a44a0041ff869e0d2c7818f8d0816080c7d885990bf20dd41b28e4703d60d34a648e8f007601bc2ba8ebb01c21c8436384431f5205b425f8ba5177a10340ff93a28e430d3c1a58f031f1a532474781670e4208c4770472180de00ec20580990e42207476e45759f1a080c7d886ed03861b1c2968fa925ea3e6428884a51879080e1a5834f040612ac7cc94dd1e6a15d4770883d1e463c0ca648a199f1a0bdc747483d9dc2010410184c31d7612f47d484ab1f32537479a85750b32177411281fd0eba20646908e8f084a180a2ffc2c51e8d15d614c8ee0840716641b2834b069a0d3c51e8f231e063e34a648e8f007620f403787af0f721ed440f8a191d76080c143829b055a3cd47ac827f0b125882101c5db1c8e080c79a94dd0bfe3e62101c78103d618e407085750dfa080cab54a198ec63b841a5834d26f20a1c14c8a18947b105c770834b069a0894a7e8287055e0a6475d8a199a323cd2505c4ab097a3e6428d8fa89403192414249ed8a72595a4f4c0911c950be60a782f886030c0414249dd8b3e3dca4e7c1e300f24ee437986232bfa523a4d6cd55170926160df8308920b0c549f4814f28e523fe28593aa917f096451d81e528b62d84238825b16f122c610b807f80f601fa136c63905e609b228ec51d0925206e8a884ad25210bde2cd82f69027317464f47c18f8243f420b90de900b26bc4d6802a8fff22c4457802a8fdf4d9c28647eb8fd62e2c5b447eb85d20bb458d47e783ae29fa3efc41d0836437231ec0e90c791f1e203841923b91f0620c841f25d91eb62f483fa8e77170c2e585928dcb1b9485c840121751b9620c840725111b6e8478221215519fe21e95d7088918fe20b863e8b6308cc84045af961a4bd415d43ed8cfe0fb21edd13724d60a5c8b843cb893e12dc879436ba51a4a8c256914c86a7107c20b90d885ef00e411883ca85eb0bd417b8df709e62da217bc4f109fe2d8a17acb611bd613e46f842b58b0215e42eb427583e20932134c67d05ad08fe13a82d283eb1be409393452c6d054e850924f23ca088c86e40099da609a40a9800903ea545401c82f51d5a08fc798942f055e1f1a11fce47069a0a5c11f82b5184d0bd676981f5007254540a9800904d2391c1a5834d1a323cc411f82b50e76309a15ac1eb04ce09940ff88ff1d3d08fe1a6834f183a099460f41f582a60024134834b06923a04088810d29923cc478d82f329823d420a9ced3037a1b943d68f511d02532478d82251eee1b242b14009850e09a47698e311c8e0cfc1a6834f06920ad4798836b183e30e40048e81021a532407e8f1b05e60bd411e8f51056e06347bd8b890b3e18e40e981f702e61d643a087810e1203941374009850e3b4c01c81f5069e0ad4798828704d23b4c1a587590eca0f6c004815301ca03840748ead047e3c6ca6182191eee176436d9402847f3dac1a4834d06d630e4482834f183e0ad479882691da638c4723833f05e60bdc11f823d041e3d4415b8f3f1ef6167c10485b10b663d8c2d784ed09a6310426787f50fe21d441a988128b5f394479f834d1ede050c57b43db9da600e4a8a834d06d6241414383db1c8d0dae2d782b5850e09a47698e4703d60d2c1a6834f0692536c0888f6b00720dac3e08ead2a160ad479f86350b123dec10c859f03ea3c6c3ac875f103e1f7c3f3953d18411f9e17186568fbf0a1c1a683490cae544457b47c1869a0d2ca6d8f6b06d63b4c08880392a2a0a1c3e08e468f8f0d341a594db1ed60dac7698e47022200e4a8a87c181c60f6ea3f8e5084d30f6c1a582690692311c79f82e115f109a672387ad022209a479843db86960d3461b87ad022204341ed8f308f5b3b4c04382312a62530c7bb43db87b60d341a58c370dca3d4476987ad056e3dec73e80331ca11eb61a6834b1da6332c39dc28b1e7d0f6e1a6834b186e1b947a8873b1e620f6c79f473b81be0d2c1a694db04fa0ac47b580e31d590f6e769800506960d34070828b1d5a332c15b8f7b0b3e3ac41ed46e59da608bc1108f7729863c6a371c59b2702) (ReplayFast.packedGroup 6 0x16141b78373024604dc27588ba9153096c2a9487586de0dc4b5b45538aa600a400b836f06e20dcca188ad3135e26fc43a89ab291e14144db96b7281222a408c89bb1366425c46d48758aa650c41b78371076a5adcb4e455381c60984014801f004a0db400b837110ea2014305843f003e005c014802510ea201459f8553014d2cfe00f80170052009443a88050c162cfa5a3c4ed225521d61ff891510ea26ca59fc36d06e210ea59ad64121d524561b7837112292b4e2a18ad28a8b0c8c9dd40e384a2151206fc0e301bd2cce30790ea964b0dc41b989930102275a582ced112f92be64368ed111111516127854495ef234c76888ea95e33f2c6978fc095a70dc41b98f5a94ab23a452a88de90eb21d423289ae8a8b094c2a249c1a77a00941b6801706e2029c21e454590ea2b1c4d9846b138105662a2815895a3142c3fc44e38cf6141c2714ac78c4e0dbc1b880cf08bd2afe0dd824c94ff0dbc1b8861d08bd295644b836d14aa217251eca0b00520db400b93fd164a217451e88df112e046452ac05b14aa299482684ad1fc9299625484a51fb929561b683731fc2417425f9048947b4ff442e8897292615740ea88db09da142c28288f711d6286617696328a531a74a2e415982b214a2505d40911d1245630e8456907b19f4b07426984e609a2418c9811da2283240ec253043520463258492900357ac16047d7a3ce4a4c1519170852b0a5415580de852b1f5c889829522011f5e14982ad2379149637a852503dd1ec635e86f48f3b151c1fe426da26e09b23b8c5e50bce1bd232bc5a10cad1dbe8c6910d053244f2397cbb515e2042c5914603831e52422efc5df0c060b8416e8cee8e4347848f984ad22191c56321849885e7032417946ed8cba198c2c9465780824dac1c1460396460b6c5a645ff902217fc8aa84b722c517fe25c84bb2579178694584a12525177e66a8b3505ce34d22bad171096645b2296c52d231612dc8c9452d8972130c9824521879643bc25590f689cf106401d83808847488c32d440d8cf6139a1f9c4312a050f6e037809486cb105c955433f818a02fc1fc4327880210648734325917e2d1a179c3f308b50b362d094a884e3141ca47426d87b6479a11ec51b1619084e0a194c48423012ca794203ac3e29720ffc0830bea086a0f7d697093106562c1857b0bad05a62908a6481cf146c24c40e385320aac157913481bf037c14b82a924d1037e8b18291228102660738fa902d23eb477080df1eb2026474794c91e4608942cd819501c60d2c1a4833d031a3aec01e81f90eba206420d860281cf026474780df1eb2064c073409982d23eb477081ef007208c40ff8f2300da080c3b0871f083e0262101cee102d24e4c7d641ff82d23eb477082310072166c0ca81ef06960d3c7818f8d00de104ca24416981be3d640b4857483df037c7ac80e306960d2438a419586960d3c2ee85db1e463c0c7c640e781c60d241a580df067a3d6206fc0df001206f40e1830f01ce3aec0f7819503fe05ac0b78e8f29de3ea20cac19929de06520ffc1ff01c60d2c1a48bab175a0c4c75341ff81ce3aec1548ee083df0c3c06f80090dda1b3c36685ab26ba1bb418786cd0d9e3b840738ebb1f620ab407180df00120d2c0de81c31d1e06540b58bab26b23e64a6e8f3529e20bcc79140e79dc20d2c071834d1a323cd406f8009008e039c2d6922507fe05a47d4952529de0e4c7d68e8f1f1a166c1b24169837a14c42b040e7861e037c00486ed01ce3ea4a9286cc81cf0c3c29886ce81c7038c0de856081c7039c79a94dd1f320a1c0e381c9037a070c0ff8fb102d23d641588ee11d763d1c2cf84af01c64d4409d8e5e82d307fc7d880e71e6a53747cc828701be002410181691d7607bc7704169aa1615ec0b441ef8c6e12bc0f7420383fe3ec40738f3529ba3e6406f80091d1e080c7d695251d7600dc7af872f0ebe2774770420383fe3ec40738f3529ba3e6414380df0012165c4188ebb008e542c770857b27f20e4c1ff8b3f1f1907fe0738f35050e037c004834b069a53bc2d686451d1e0a1477080130f7a0e4c7d682f71f1907be2cf803d29e9039e0738ee082d310d49fc40e7850e0d2c1a780e71e46530c78194c914323eb2073c0e71eb205a472381c7069607240de81c3069a0bcc2ff8c3682d308bc11087b11f59039e0e381c9037a070c77080e7056e3d1c0f78fad02d208c41128e8f29923c8a0f7cee1037a070c0e381c901ce3d1c15b8fb10b3e0a1c0b494c31e46037c0048e4704463a3c0c694cd2de60ed40688bc91cbd05a6378869f069a0d241f640e79dc2037c00480e71d1e05a47d694c31e46088c0f783691f1a10a448a86c9083a3ea20f7c0e71d1e3b840b48fad29863c8c111806d1d76038401e82871c8e51fc72f416981ce3a3c770834b069e08c40f78f23042e00440b441ef9dc20a1c0738e8f1cbe4de43b0871f104d039e06f8009008a039c0b4c26301be00240e381c9037a070c1a683491e8e0af41f685ad0baa4caa073d4c91e463b8406f8009044a53b47d640df83fe3eb406f86c501cd037e0738ee104063cd402085a103fe3eb47ac81ef02d21ec4148822d03fa1d643c0876f00da0bcc1098771278615cc7cc8f8d04e2190c28d80df093107be77082031e6a3d6414881ff1f5a010472381c7039206f40e1834f1d1e)))) (q (q (ReplayFast.packedGroup 6 0x50ac401874b11d6154cb1888fa826f184c2989409138210b41a1889506da0dc409b88f315ee245447386172c4e1be44468552826f20c43098531085a05542aa8343112a23ac2a986f903a60c543e7891506b21f444ff942b0c2e02f440196270ea21d2c3d5866d02ee04dcb5e47d18df2210c3e8880286b3154c18a81d3112a1be40aa836f06e63b4445083590f521d243cf81772856041c45a47cf8aa60c5437c815506860dbc1b887cf291e5adc50286172c4e118433789db0a0a28723e7c5530f9e2242475c9c128120db41b8888dac8243ac36493b69063184c29889c1281210b435185550686225450989e711d220c448a89fb2856200c3cf874b111a252c30b881508ca1be45db8884911b038cb18891e8c2714c44e0842d112a0dbc1b886f7111a20c447586110c26115c4fd4831912a0dbc1b9883091d7279c1a1836f06e2589c4fd96b708e22212446c8950dee14c44e09409085a1a8c2aa834306de0dc41b9888d11c62bdc47788152c4e1e7c47388430a5e23aa477c36f06e21844309845711cd223631589c1281210b444a857d0b160db41b8888d01c6590459986f70a6227040aa86a30aaa0d0c014801f004a005c1b7837106e62cfc4a188ef0f3e210c4f58ed10a5e1ffc4be89e3039e3342477c6f706de0dcc59f88150cde19c458289ea911b225437b8531138250242168155004a0db400b837103a60c5444680a911de43ac36486c3074e1ea49f243a7862a1a8c1b68373074d23be0e985310052007c012801710fa23bc5c0488d862a14c44e08029003e009400b888d27d21ea43a493ef11df041c3ff488d86de0dc4b5b831503a614c42168895111a021ca1e87410e861ff43d1942b10865af41718b82911b0c54298842d0d460db41b8837321d61b2436193e90f520e9e3a4879f27de0e9c07e84af27bd10b6012836d002e0dc4a0489c113de10b4057c0af21d510b621689c10afa162c307442d941e2254492891514060db41b78371281223bc0a7831b142e27bcb208539012243ac21690e30caa25a450f83370d92154c9fe86f916ea223250fc36d06e6431c25590ca942f0db41b8860b0a9a10ea504cd51235127de23f9618906319bc338883093bf184c30b8950912b22544fb89c18a9a23de9fe89c0918b0dbc1b8837322f211248b94895a81228a444a948f142e2fbc1bb89df0a0a287c4628915141200a400b837106e623dc08c810715a6417c5124bef97de2b4c5124bef94522254a4783ff122a282450b836d06e20dcc1ec92d32d3e11fc5f7489594522454504846511292fbe2828a1e94532fc44fb8a2906de0dc45f796b708c628225f7cbf113ee2fbc5144bf18a9a0db41b88bf1087a009400b8bf5a81250c40534bf1945227dc9fe8bef88e22252299c37106e614ca5f0c97b00b621b24dfc36f06e226fa49cc343068e24e25e9c1cf03aa21725dbc25f0aa5286e2ab8555143502ae1a0834701552e0e1b7837312fe3b444ff4af986de0dcc57c4af786de0dcc337867115ed2dfe2778048941b128c96e449d893a45a22f0c5e1096e127c95449bf818a117a277c4ef141922e605b80b5137d13be5bf8b83115a13bc45c4b8389e613dc4e84b7f96fe17545c14b7f89e213e445c4a0d89da2dfc506858f0afa162c2c288bb09fe13f450f85d513a52e0e46284f3142d2e06a7b953496ff0dbc1b984e5abea13925bec61514092dde8e6923f044643125bac0891c952dbe11891d496db148486c4b59846242fa3e4c67d05a9139e1db844909ce1f247904b4d8b42337a4c2c36525190c9e931829925590bc6019859b1e0d02ae071893e80930db41b7905506de0dc40248287169a2d6417892130156100497840ab8b42484c1ff8025002e0dc40268ba101a202aa178cb4d00920dc4178840123dd0bc61b891ef2d7e2d6419382f086ff09cc16a82d30dd22612178d6bf004a162c1b991f323f20dfc288821d05e22c92193c9c906de0dc48f4832723f601342249693139a4cd448a8b6c96b30a1c5ac92131ff52d661b8840120b10c9e1b791e906e247bc21c908d089203544e696b710f102ae0558326969b0db4024928d06da5afc014801f004a162c00b8b4d01c6154c49f890f04364934106899306524eda5a6d6bf16b20b84176897b169a277a5acd6bf11592d3633e96e680935afc4ae804916b20db45a6928c80935afc024895d238e2d345acd6bf01c6154c12d825916da21e25a7c18d014d0126b5f804904ba21e448a89cd08ca1fe44e44049ad7e276c0248ac704a22734235887880935afc4ed8b4f06de0dcc5ac8ed113a6257448885a1127e18545b6887904b2154c456831d0df6075c09382e706aa555c3d081090ef2544c025804904892db606893ab04c12d662c78029002e0a045ac811d06e649c489e84ad13a12d662c78029050225ec4ae837106e60a4414b8265164a2d643b7917b22ba460428886c723112d664bd895d04ca264c2c78029050200a400b9363023d2d3e7fd902d06e6416cb5f895d0b1e00a41b7828b203e0a041418ed105e2274c592847f13a12d3617388ac96971664ae44b3f8c2a184c4dfc943158e278a4ddd5af00c126de374869e93671444a5d49af85ba26ae2d996da86ff0db41b8837323e647848f791f91ff64f648d58511006a0dfc03885e31831236e8c684ad25f504de2c7857d0b16) (ReplayFast.packedGroup 6 0xa4141828706da0dbc1b9820d06f20bbc8949253249254dc92c91a709561342177c28701521a2c1b689ab07761da4893879105620bbc189924086f30db41b78584850b00940ab858b043e163c014836d06de0a141bc855309ca1544438887910ca2184106852f0afa0b142c2d2090776482a2bec36d06de48b41dd922a8aa3055c1bc855309ca0b74014858f050a005c0128551126224fc19a805b1196029c2be88fa8aa3055c1bc855309ca0b74014858f050a00942c5821f002e154402d899312ba0cd446f80a712220834044909b058a424a2a8c0250b16087c2978551066a256410689008aa3009400b80a70aa2235c485857d81123f0c1628fc68aa300a400f802506da005c1b7820d121e154480383b7200915461b6836f058a40741db901a8a5f4034162900089cb00942c5821f002e25d45f0886d126a1ddc46980a7120e08340448fc486f302a4170886d12f611cc2e8898a8337175405441578336055c17084e50aa20d441bc85d304c10de60ab82e1033602a4271898309ca14bc1b983710102261c1b6836f12f6260423f900920a6412402785b306f60de45368ff88aa32b1c4bf855104a6262a2a8c46b10d914be05484ef17c2142c02444e582ae0b840cd84e504ba262a272c87512fe02a4b2a846712f5066e0ab82e7033614bc434887510d202a42ea895d12ca50c42308960833702a40ab82e70afa066c41e825308d625b20cdc57d09ca055c173852f015224c40cd86fb0ba225b20cdc0a906e60dc4040836f1da2286c4b381270b0a25a43098151119e185ca2187790f4254d418781df0aa2066a30bc20b2899184e30b81d706821c243a987a10efa54d4121830f04164f422c2c1bf061515f60ab82e70a5e2594054857d038a0c2a2bec37106de1162272c15705ce0b8405484e5158e161405b857d12fd16160ab82e105ce13942c2825110d91616054883d02ae0b8417384e504a221a2272c4e50b0a02cc05480250b160dbc1b880b5016e24c44a3826904e61a3a2c2c0b30b0a29fc12e8865017a22022c2c4e5016602a4012858b06de0dc4309886510d209a413985850d1f06fc22f86eb281d184e05484e510ea16144a389512caa119c49f4585815202f42bec83d12c914be41e80a889cb0dbc1b88935016a02f443696b712fd0c2e33e82d883330cac0ee41578aa60cb407186ab004a162c1b081b704360c2a031c55500c505261909436826f00d44dd40a9815200a400f8025002e04dc4e087fe826f0dbc1b98613026e066428284e4826f0dbc1b986131da202a409b889509de15f4a18899713ce16144be86ab02ae15541a28671024a0b9447181cf020e14d40a8814919fa1cd439b878b0e860b3c0bb8263061e0c240df84eb0dde26fc4f180bd1286038c37c9673122d06661b783730c263b44054889509de06642a6855113ce16144be887d17a6238c2aa8345024a0b9445c8063820e018a0ccc0a9033227044e44199802e14bc0548137005215f41b688f7132e279c43e815700b604640cc8a65020e3f92297c9c10a5d06660148017023229520abc6ab066615449b181df02ae1b3c75b81988a5f184c054836f06e20dcca04852f0dcd184e05489c12812184c34786e793c602a447189e70052007c01280170ffe046408388c48d1f27042c280a92812238c0a8861313d62b4c50d88950052007c012801706de0dc456396b708b2250c43e80b3068e07443ff81272a5d184e05489e726321616054813706e20dcc4cb808113dd097e4e9847f164902be20c868e815302a412f836d06e20dcc2c280af0832184c87590e50d861a3e25590ec8c27184c05440afa8120ffc012836d002e0dc4057837106da16141b992d3281202a412f8029002e1b0c96c84af0232459a2c2d4090152097c014836d002e0dc41b98401080e184c87590d70d86437c257811920dd02a62c283ff004a0db400b837119ae50249fe80a921d2100486d46138aa20ffcb20458584be14c429c8a3c8a6719c4171868e84bf097c0b38a0a84bf225412f8a130dee04dc4cf88e90a660dcc1b88081141e0cb42a983a7123d14ce12f8137133e1aac1ff857d0b1614cc30786d08a67097c09b899f0d560ffc2be858b0a66183c366453387fe0db41b886c31669097e48f889504be1be41b98371026e267c0408a0f004a162c1d388e9103a51321d3c1510a6e0c844f4425f8aa6097c4428915074d113695d8401258510b64ef8b7d128d04de569813686fb19bc373884286b31bdc1be42fd83ae4fd209bc42d06de0dc4a0489c1026e524c2b193fd0aa606ec22c82fd0e96524c1ac8885074f11944fd43598aa60c5429b889509de163c2be858b0b0a0d6412b88bb0a6622d212bc6f904ad0bf644a86f909de00a400f8025002e279c47187ff0a6a0c5412bc2ed1dd504dea0489c1085a055435188950a62184c09b89f311c624544f182571286245c18d820d106e0bf212bd4091382238c07182570df20c5443e8b75122d04de41886130a62502421686a30aaa0d0c44a836f06e20dcc09b8ac701c60d4437c83a711e628141ac83d928562874510879f0cde4bbc2268814874f04dc56388310a622704a04842d004a0db400b837104ae02a487586c90d860e9c3a5c8e708ca21721d3c89501c61be40e98315074e1ea41ad41378c2614c4a04842d026e25444658915128e)) (q (ReplayFast.packedGroup 6 0x5b7a1b7c37306de077449d854d15a215744a4895311361414176963312990dce27687f886e300540118bf486df077449d81d711350bbe0ee82ef2a7e0bbc2bf858d28620d8e12e860e85df0d8c0f888f90a2a008c00a82ef014e0bbc1b181f111f20dbc28a42ef85de09744a742ef86c623e40f885152812021c46481dd127618ac13086fb03e616340af893705de04a21b7d3bd23690d8e47c81dd12760c4c18e893704f224ba1abc6a90d9d07760ee88f8865f07cc1b741dd86e224cc1b181f30046005412c8863065e077446480a70112425485b82c521610cbe1b8893311360cbc16e8337125d0cbe12c837112660cbc49b81f3066e24bc132835723610dc644d81f326ce25340938363065e24dc01381f1002a1f241698953037213e41b08777066e232408b892f11f2053c08282eb2206582c111912286af23e41ab81f3004607c400a837105460dec1b986c50eee48c4053822321690dee47c81f3004607c411282312242426c3bb8cf086e707cc01181f1227e48bc111956521650dc60f981f124ce489c362822524c90d8e18781f306c624bc1b7c2b90eee1f521b1c32f126e0c641b1435786ae0d8e3bb88c886af194c0f9835706c624ba1abc89b06ae254c0b38027002a0a1c1758105022e0db60f991330532440a1abc65306da0cbc49b8167004e005444d811706ad0db60f98363866e0aea1abc1f30f920af4499892f05ba09940829132865f07cc0f8832d27cd01260b1804885df252429c9431128109e60f981f106624f9a12fc6210499069600b81a5277d087e13c830c8343189cb47419b8b420f145e441598d321bd20abc18f00f25082071c4bf095a4a92055d11d10922d1c46d40a9a0aa0f0c1e483bd208901260f981f10d6a0c32014c1d303a221ca012d58106a9007e23884631471005e0cd80490052007c012801702b2243a02bc1d71d9222f2024cb7f0152142c012858b02ae038c10d85530156012402b80a9002e0dcc0ac887912ba24fc19a80a711be022427190bd213a2744106825e82b3087c1df82ee82af02ac0ac862b00ae0d440cd815703ae4fd43d28739065e06841308ac702b2015c0eb93f50f4a1ce405484ef09c60d8ca31835711090d8e0ac8125024e11cc57c435780ae13bc1b6836f28c622f44448881095a0e5c943432f8092015c05484ef06da0dcc4ae84e313a6274409388bd0cca31720abc19b115a02ac0ab8158815700942c582510436056412c855301a20124315805706da0dbc43a842d01561e9c41296e90bf617f43c6884d078a484c65195b08157056437d804900ae0d5c9fa941b0626075c452889d112e1aac1974063a38e4aac1129238809313bc024837b02b2015c05484ef06de0dc41b184e30a16274c05588ad10f22744093846b08e207544e689c92aea11649de89d70166018c46f436386f60dbc1b896b7050e02a4014801709c6142c4e988ad139a274408e8ad302120d8c4eb437b850e0564014801706de0dc4236846708e604741bd96b71382278a1bdc05701520db41b988850d3a204a1bcca651fc9056605485d114260db4054805706e60de49458b7f0d3a174440980a90052005c08c84e302b228821bcc19b015217444ed8b7f0d3a0de402b836d06de342c25581a086f302a42e88a12843f015c1b6836f043d0d8e23f88c485df015c1b6836f078a4a1a142c84d2061087e81283b7204d068602b836d06de0dcc94a928b077640aa09cc67513ed015e05485d1027206841a8805710ae2304235821f116904e609c805710ea22d412e84671181087e5638260834322a402b88c10272154c12c815788e6215a09cc057033622b202bc05702ae04e405484ef009221d4b2a84e3004a162c128821f04ba276c4d28a13143a28144a883971252083434e84d08273015c05482590aa60b8443a965502ae00a400f8025002e18ac09c899312f60944b2c893f268e1a840d0890e8273015c128862b00ae02a412c855305c221d4b2c81390d424d1c233897e8273015c12c855310ea055c233899b128e068448d40578336015c09c8ac704a60a14448846711010a16563846908e6281209ccac710f22734129846b13b5015e277815706de0dcc49c82851da2015c177899310f224fc4e9813903aa02d42ab81270e121cd40a380fd01520db41b989d10212314c332895c85df015c1b78373050a0b0c01281570b16087c277804901520d8c1b683710d3a1f2417790052092411482390131fea41440f5804f0b66082431b85e30b3e1d52177c58f02ae00a4141828706de0bbc82b8fff20160dec4d542ef8b1e055c0148283050e02a4345836f06e6167417783790cb215c431b900920a63fe4027820906f71d9c62243798b3a163c0ab802905060db41b7837318a612ac1bd82b12012414c7fc93b7009e16cc536855285df20ac41987650ec62ea47f589ab1fed05065ea8bd0827305540a789d702b2237a02bc139028202a4142836f06e63b44161802502ae162c10f893909de007c00b804900520bbc02d8057132624fc4e985570d3a0de44e884d1041a243a268c36d06de0dcc9299249095649621bcc0b50152174434e89db0c2a0de44d585b30ed61f0ca83437993a200a41b6801706e6091488d877f023206d40ac815513ad0bbe0ab80a9050a1f2409d82c3004a162c10f887110f2219402c88610b1e) (q (ReplayFast.packedGroup 6 0xdec447860b03ba21fc05e800103e615fc01181f1002a586ca0487f928b621cc42c8855039a06dc083967f10de053c44d932b014e154a44dc4ed03ba0d1c56885051126221c176965c86f70dec44d887f10f6119c43b854d0ff2516c5688855292613b428281cd1126220c4398a19110d226e239846b13c2272c44bc54d0ff2516c56888b3292613b428281cd140e27e44d88a1913f922562b39327297522462a68440911b0224045890d2c36244a444c58f12050dc602d8370910b014cac4430982c61ad4a4a8497061122068ec829b236521f6066802a90f310a42f485ab0b720f3c1c7800f00220ebc1d883fb08a211ec35886f490eb169c022842b079e0e3a438c42b273215e4984486d80823bcc6224869a0c20f14972405580aa00aa03ac0752d110206a4a95ad010120e608482e709e6049cb0483548fd3011ca5746ed806239a2348c5bb2b89131e34884c70fd220e200bc0170dd91cee00b873a8d63005c358447b802e11ea432c017297919de00b867690c7005ca134861802e2f8a04fc017013d217600b96a490af005ca414849802e55da41fc0172b15030600b80c0907b005c9c64837802e4f3230cc0170c3120c600b93ac833f005c0cf481d802e4e6a40ac017264100ae00b802a8b27005c2c94803914e236408389b48fff089411890928ff741ec11591948fa3483411190988f9f075c84547c3866e06b23dec1f11fd91e76295867e89cf16642734295861e0a5232cc5a528d1087e37c865882b7056c10f464b856e488228ec64b0a390c0607b83008f2300e44ee44438b3a110a291c5a70a4508fe095823e8f1716acb4c4777866240523a5c07706090bce30f82f28197005c11d81dd01951b9e5eb84108d5b0d4441f465985da55520bec1d702f918ee17496c68c2f12ec6b7458b85ca5b722bec60b2dbd14de06696c28a33074cb3544ef8d5a59b204dc6f901350f8e0ee8957041a23f20aac1551a090cbe12e8926835b502419781f303e24f9c0d688d503ba231c106857c865f07cc0f893e7035a4edc27788d884eb009c00a811e835b06b40f981f127ce077411d8023002a0cbc1f1885f04ea21bc0538515041a098484f860b0c2d0f8e19781f303e24f9c1f1890d09de074c0f981f127ce24240a79431122615fc2c6825d0c1e249ca1f86fb27ca248c3d486a30a6e1e7c28c84071c950f8ea1896ed065e07cc0f893e70afe16341f1898f09de0d8c28a43e383e236c40ee857f0b1a083418d836324890cbe1a88259035a07cc0f893e703ba008c00a885f10de029c19741ada76e005c37380d103e607c49f385910afe008c2c68587002a19641f1850f014e162c48480890a2a182c4ca81ad2db243243de8401218d162e1f1874b0dce1ddc0a8855503ba074405a81f303e24f9c1a384d10e1206d42c587a10efe1e6c481953506aa4e2c36c82c50c7513460f987c312064d9c3c843e38cb21d2c37380d10046005426880a70f3a1e2c1f189030f87049444c479d83e607c49f389a31212150ca1f80890c16433c4ca853913390f8e3a58777029e134432c81dd0dce074405a80d1068e07cc0118015014e240c491943f0c16244c04590b1212a39fc16283e28eef03440118015014e1e2a268c74b0dce074406881f303e24f9c0ee8023002a4d9c05384d10eee162c2ab8f191342083449047778eee1e2c3c8c921024e22623c5c1d103ba02d40f880891b6251aa3bbc1f303e24f9c4d08127114513460f981f127ce164401384d08b17077405a834703e61c240da87a10efe54d436c86f904861f242c589a689a305340a784d113451da62c880270aba158c2858507036e27543b3d3d3024119660ee80d10cb11d2e068874a8eab270c2c789768e9707cc0f893e7131e07740118015014e2434197c20d065d1b9e9db86e7062a0c6c48646e783e607c49f393b709de263a34cc98f029e23620f0c1e106c11a3e0ee8659847609822bec1f1234607cc9148027002a48cc14596d311990cbe0f981f1063648a484f808910e615f44358265065e219a30bc09110f5184e2e9899087c70f8c1aa45fb92e6269c2c7c1f30f91162e106892a8b0b096c4b5457d83e60b4c0dc83608ae32354044886e8aa7008c2c68551887e1e74222452facfe0cf213ac87310de0c5442c41dd83ba094413a44ef89de231c18a890889df0c4c19088d489c71f542c8802727a623644da88a713720bbc4de437183e2050213ac37103ba09d427184e587a61fe2271c275277a0dbc2c8802700460054053854d0cfe158c2ae81b70a0a13469e9848c84eb4ef4129857f0b0e00542eb932b28b6005401180a706de2a3c0dd82750dd613440db8591004e008c054855b0a0e575433f44d1939621dc23589d8872f00542bf932a86e307741b88253072d10b60e2824c872f09441b7858d0afe183c8da802307f200543fd437b88c611c443f437183ba09441b8437388d2271a1b8c87b03ba0dc412989f086e307741b7846b13c10dbe067862704e90bbe083957883bb0dbc0ee96ed26ee0bba0eec1dd06de0dc4130894f1282118c887894486e30dbc1b8825d23690dc61b882ef06de1b244a088f903ba24eca04855d27fa2324431846f113624f428589492cee254a1b8c36f128223e42bf81f1002a174c49e838f02a60ddc4a4436f83ba50c4130836f06e215fc00a860b2656) (ReplayFast.packedGroup 6 0x40da8135113100c601481ad066e09e419d8023002a029c02c81d903ba047411d8031041e1ea4072814d02a2268ca02899504c211bc309420f835a0c3ca9a83550df217ec17088a281cb02240ee80b5035a0c3c1a387490e5605cc4228001036a04d44514031811200a40d6833704f20cec0118015014e01640ec81dd016a0c3c1a381f303e208340a7946b20fa426c8498e77033217e42cd87490e5606d40bc8173108a03941658031026a4d4473e84b5097e42b45e1933b214101660ec81dd016a0d1c0f981f100b21a6446c898f011208340cc8e772136424c0da82cb02460b4c4bb41d983b2074446c420184861b64b37419983ba08340d6830f0efe1e6c08fc2430dbe50ea02cc1ad11fa0cdc48640498ba62372014c0590052096c024811f114e0ba4461411f8092163c1b6404985d60b7417387548053502402c8371050e04740d6830f03e6008c2c681f104b60cf402486ab2cfe05340e081990d9614c408f885910be21cc01483550f521d242a28882823f008c0f88015014e0dc410788c704020a1c1b881f3004e005408f80d52bb1083e14381ad00b2096c1b8833d0d561634011811d009207c40f9967f03820664365820f0112022c2a68912841f074414381ad00b2096c1b8833d0d561634011811d009207c40f9967f038206643658531029a0054053830f02f21d0c3d18355121a08061008b7683331874305835a80b306b43478339035a083c02c837100460054053832d04ca0664484857104030804840426583e607c49338b7712060994484419983320a1c0ee81f3041a240c132827524ce46c4167c2af226508d635495e0841f0b0c02c820f06e207742c881f30afe16342c381f10b1e24b40cc82d505a6083437481bf061a17ea02cc20f00b204740d6830f03ba16440f9857f004616342c381f1002a0b3c16187c905aa0b4c51386e9037e0c342fd892d02aa08d451191b50a92029a167c20f035a0b3c16e82e712ee0b7c19685fa85bf0b3c16e890313120dc414381ad03ba07cc0f8820d046a0decadb828f054e4482167c37105be07740f981f11132227c132820d06f60a948cf423580b20dc40d6830f03ba083416793b506f617e43bd82a504690db645382db113d0b7e0ee823b04c2138c0d642cf83e607c416782a5051e41fc8cf822b23750b3e1b8837b059e088c1159200859f0dc40f983d92169083e02c81dd03e607c416782e905be0bac45388990ce60a9414782a7233e4404106836d0b0a083c83f808911a119ce16782eb11320dc40ee837b041a161416f82eb113d16160f981f105aa0b4c37496531145138e19688a287b30dc4146828b22260db4848437b83e607c4918828b235d0db60d68023002a2d3a167c36d0caa0b3c48e436d86e2077411d81f324ce473414b915304c20a1c0138015041e045a167c371035a07cc01181f1002a0b3c93391cd16ee0a5c053818d22a50b3e0ee8371035a08ec1308199041a008c00a8201041e029c840832d0ae1083e19c81ac84030dc40cc81ad03e6008c00a822305320abc8578b4f06d906660f981f1244e51b48d0405980b2224c0ee823b10aa0baca3783d880b3163c4358059009221bc13281dd03e607c442a82dd244e083442f40598baa2154445837b0b1e21ac4298371035a0c3c43b819910de346ca4580588333077411d819904c1016609282dd03ba07cc0f381f104ca499c80b9227241e46c41678059041a083c100859f03f219cca43437b86f60f6642c8371050e009c00a8855022e04141b6915286f7163c43582dd10a90dce8c4930f22d90dc60d6837103ba08ec363958286e3174414385910afe19aa1adc3fb08b504761ec835b06e2138c08e837b08ca0dca1bdc9e108de272a08ec58d00460fe4143859103e6009c2bf80150ece26c44f093ab0a161eec1bd811d0cd6281c1368655080216123b3c58d00460fe4143859103e6009c00e857f0b0e005423288052756142c282837b023a27d433583b30caa1d9c88444e389c61da4234961b13611da6b0d89a88ecf11242c244e3a77a1644013854d2926158c2ae81b70a0a1d9c271458583e645fc937829723e10dc6a04837086f7279423289f886e30d441ad828707b206b40f9802303e2005419e80a72cfe06dc1b888e508ca516c470437183e207cc1a88287035a0cf4b3f81b70046163402483fd050e06b42c881f3004e15fc00a827528b6158c3dd84990d921b1c875826d13ca244c1f2810b011241e414c906686b70f640d681f303e20dec1ad896308ca257c9de833d28b606dcb3f435b86f61a3c1bd81dd07b202d40d68023002a09e419d80a706b623944d8899912320744044820d28d617e42c283d9112e22cc1b889ca8b0b008c2c681f107f2278420290a486b7008c00a80a707b206b418781dd08ca11a43b48585041a510c3bf874906b61a6446c81d1111a200c0b9435b87b211a40ec835a8b0b164401380230b1a26442c289948ed31644013801d0046163400a890f122616163fc945b0a9a182c28281b708824f4c2a9c12107f90d6e0d6830f03ba0d6c10686d50df2510c3bd8795287650640a788ed11ea150c3b4437b86f61f0c2c243d9910621fc0d680270afe008c2c680150aa60fe443d87bb281216fc42c96c50232222c42a81070a7243ac1ec86c922f90d6e0d6830f03ba08349cf835a8aa7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe43fb4889910a0ec2443c6c10de9220e42c86f486071ba418182d6853747348d8829b22051dbe25f833e8ed70cfc26193e28d075114341859289c31dbc27091b923f904fe3b58fe7027e4182440d2d51f7e04fc7e7487f895a130c879487ba0de41e4255907090ef4b547e443e387c60b9469548739b522de41708d4c90df21bc25f84c1252521be94784c3256121ae25e914e90cf130c26092e290bf12e425d84b525d5216634286810b2517c62f886f48093012415e48558a5a4b92429c6890de920162f58592826700840994803a382472425f910285df292454d82ef15310c3637a830d0c921a223f9c23b03ba0d3c303860d2d2e164a3f5c6bf0de91f863f09037076e40d23f0c3bf078a4ad23e1c3c525211da63b4876782861d9a1fcc05307f11ef680783c524691e6e5f2831b1ac51e5635285928f0f02440468a4a8eff113c875477b950e0b8454e476b828604ec8c547699fb604fc81e476782764572376d0232dd649fa0c5c18b030a072a1fec7170dd9020603b85f5279e02041fe475597e60c846c547318dd6196436746df89860abc16646d5a50a0abc8a146b18cee20c234cc2a723b11a3e6528b0f05da32da33cc6ab0c1219dc9ad467381b603640e546678cce19cc517810b145519ce0838109148d199e51d8a77020a29422b8d4f904fe04ac2b8465f903a1b2a309d5ff185517ee358852a821f044c4184037806e1cc438f810e8b1f3554a6589ac8b0b368c1708d468ae30c2c16c85b70bad15be2cf94068ad73ee49c942658e1a09945a945578b36167c8c9454f8bd658821edc03907b515266c1846b1b1507b678581ed0e3111e623c854921c2088c92b4549844a08c4851452b8be20ff2284c22f09c708b487a44e18ede0abc14b927489a342048e4816d2205132e14b82a324c511e684391eb0456469a211c22523850fe6270896e87c70b841768d428183030406e43dfa6a62c3206fc0df110244121ecc2ff0ee90e162d083848197032c1264189806a10640c4437ba70a125a1b8c29b2b410db6a2786430a1219aa1adc40913650cfe19f835b230e12f48b4435b894a129c8b8433f9a4a464216fc6ab065a1b3a165c4ff284905160e982e702890b261fc83f70be214aa163c2c70592050c09e910285933fc409f8fd4858f2e8c7fd41b383a60c540d993ee858b074c18f86790a3109e633b869e84df0efc1374275a66a25c2137c449009a1f8423c400b8016001404a4163a79e07fc2fa808303e2011421593912b2e569c227833f292a058c0ed931d28ed099e2b783de84cb0b944d540278c6e009a107c435286508262e28592840b160c3354201806652149d281e683ef08c42128c2883cf00cca9d41d9844a159a0dac5b907650666265839e831303542a741358b3e0a646124123855608bc0fb875f0eba207c40c865b0ae64eba08ecc450b4250b41c240e98fd636645a182eb19c903862c4857b0c1d02ee24c86430d4a1b3a05cc34b0d561a42053c54327f9023e5049207212a088c8cc40598c0e183433b40498cce197c2c9403183ae1be4b00402983124d0a013c5a1008212ac211400d805206b418781dd004e219c19b8279067621cc437885910be074c0a7800d0f361ea49e0943a801b077401880b90176009c0148867035a0cec42c827910de053c42f820d066e21cc0e98023002a029c429830f03e6079c0f887490fe6012402c800d04ce03a443593670b1e221c42a864d1125016601381ad0052219c42f833b10b2024443d833703ba09e4437820d047607cc0f8919f04c208c4305922e801b079c01381ad0052219c42f833b10b207c40f9830f10a6008c00a80a7066e21cc0e981dd04f221bc106814f006202ec05c8049011e00343c3876b0dfa1d64048887b00b204740fd856b04de038471182c524190386014802710ce06b419b81dd0476038208ec029004e219c0d6833710be077413c886f041a08ec0f891ad01c3182c130405983e217e411891950f7a0b141028208809341f484d817301fa00f4070931b0dfa42ac3ac8ae88063009c0148867035a0cec42c827910de053c19b885f03320774106887303a60d1c0f981f1006221ac02492031e22489c16481b4809307741a381f1009206d416582c7240901260f88ef1058a3c52018c0270052219c0d6833b10b209e4437814f066e217c0cc887303a607741a381f326ce0b4c44381230aae06d2013c02903ba0d1c0d681f3004607c400a80b5004e23f4018895b065a0ce41f18957119a029c0a781d10112066484d8e77036a427409182c705a62552018c0310df61be44b585d1093500c61a888fd035a0c3c0f981f12812233419e967f029a06dc99c8b74804f00a40ee80b5023a06b41878023002a0cdc13c833b014e016401888c711aa083401395350f421de43c993b50486506447886df11da50ec0a6940511c211bc0244027835a0cec0f98027002a1be447a86651afd039610680b50efe1ea41004031805206b419b82790676008c00a80a700b207640ee80b5061e16442bf858d0b0e00c4484814f01ca1dfc3cd87a92a6a0d5436a86d90df20bec122892d058a2222072c2791212053c0d68337067607640ee823b04c21cf4013801d00460054072808b12261fe42e885d3113213b4495890f09a20bb4a3140e58e561d240ee80b5035a0c3c1a3817301ae) (ReplayFast.packedGroup 6 0xd40208ff091971e349484229919608a446f45e18bc2592a4d1c59b270207f24d0d033055e3f624cfc7bb002607ba4cec99d054a0a3c7f7499da0420a2c7ff499b85765424160499987620eac02883e708b5265e53d83aa9147228c90f9290932b4a3461491c6831316640c4499394be31dc5c88c7918ea30bc62581d10361264627f8c74931f2d9c4c5ca3708d62d7a4c4c98901220234528498997f2022455840c383c6030a039c61d04ba01cc67848898b72222210ac2150499236646c914509764a4a4c3d5910b25260e42c82d893033d54b22824c92ff189c067824c92fb18cc875497b8dea1a443444475801e11d24b7c85905a908a6114822f2341236625b84b922a522861bd94da81db07c445040ebac72554407680eb0ce633c2465c8d9239516c62d8896f1196472a464c0472c0916c64b788c90b61213e06c884e92f316a4070866a8997132c8a6497784925a2a4bac84927711b5636a91be92e7580c141496fa16e46fc118928291b7212422b449d88324aea1b9d30f06e612d424e4373a61e28341b9485f90be15d2416d4770cfd142690e86ce89c7138c4168508916722cc21f47dfa346236c8cc463f8c7e1f7c974841f21b525b66288c1692d7118c2388aba92d32a4c2358d8e92cf09243244965824a3522416c23316dd14566d88514900f201c41645e38bc6327495a92b7243601c492045e3a3a2468c8e791990bc6474a4b1d06d080e45624b0cde91bc613e45af410b821604245734295852a479a4afc4a121ad0a568f084a123bd037e14a80de92bb12e424f915a92b73784558846b1bdd226695b8407218d1f562e39334841f083c2b1479b835a06343ea476f869a580c68e476b8dde22620d1c1a30f36358219fc76b067e13043b748e58d565642073d5930b12039a079c0f701e6239413f49598be20fea4abcb671bea13e46fe49558a824ff24a0c9412b31254eb2f96808be317b42f8494bad1e252a4a8c51b0929253e1768b8a929b20c43f581ac86030c2c1804945928a07fa441c34d1105252e13586f49293044c3d84947a7a602aa4a2d477089d250e37786eb0ca221224a0d37b27e124fe0ff843e927b212422e493b8b521dc43074935946e2ae427c8ab283130f140c441639e0a058a109c3c1042500c617680309267075c49a48f5839e24ca188c8f50621178e1db85e291eb0c7447a48678976219a0ecc59b03b114ce37c8532885f1bdca4e41f585da07d20abc42f02ad24e628d84270af20fec010857b093124de0e88b80815f1004057493589e258ca499c12726fd24c61908b7484af13fc12b46e384621b8a0d8c319036107d627c81f4925f4a34200929e925b42fc203929e92570aa415591528eff0ffc3bf435386a64b9420c90f49147105c20092a090bf12c445145759256217c2ba492ba5c64b9c260916a9137226c8a284a32515247e495891e914712dc451489b893e12e48a54301857a0c0416044038806226a3b7c4a90ede4b82495c41508364a42494c2d305b207cc42c4863ac9e218a493c2eb1b55249617482e716f5248e1738b5c92374a3c94c83bb205d23a6474891b083a42e216dcccf05b60b9c5954921802e1a7a48fd2af082e4a3a48ed025084a40c248dc8e9251d240ea2a817a8be716242f988c10de91dae9f1876b27da0cfa44dc90319ae226a48cd62b16122e2c63146838d061bd248bc0432a3d245604e80a10055244eb40945c8a27075c37c835d024e58cc3378513190d244637586d08597073c165490f882e107c86343bd877a0f241df92be921b0efc8ed490b85620b4a484c691111120e60eb8838920f357418d8bde9207335c86d49018446404247ed27f238e08b485f48fb86362eb247cc31306422f2a47bcf3d1e26088476748f586260c845d548f3a16e46fc1119232804f431c86990cb004e420a113cd41044e42a4110908c844f089c11691aa91d700847a447c78f8e23ac84248f1824a1f3a449d323273a4ea44494403883a100c20a90d491df1be4094409f813e5b82476d23b02da448a475c7c7211123a620a84192181239e91a90b904464702472c34b0395238e019949691bf48cc8df822525051f463e8919c8db74cdcb1c45158a2a1b6c113822d235914268468509219923761e29648877b40dc1de903c91b7474c03891d08bc71004038c5e300e21124997954a91b348f4110928291af4e1428648d587fe5382469c22b04623b2a468c5f30de9138e96484e323f5233e97f8b26919b3f247f882312061232e11690c2919308bc11890b6918b388c462822b24b9231684082252139230e9558b59238d23062db86888433086410b85812cf522ee45d8b5d16560b8c5a048bbaa3a0b841768d3e87c73bf41f1897916850f8e1f18ef691030f4c21e4877910221da45ccc53078a314c1df92d122ca12bc96648b583ae2a02459c4450a8253ea456c2ff04fe1624ab84081810210ea349c6f70d2522a65cf8adb02162c2a453c59d0b422b8490048a58b4a1aecadf48a390be4642450c5eb0d8a09e244fc5a30d7e56fa03ac04300e91ace377869e8d5f1abc359873a8f871f0c818486990d20f241e1904e913b0f241e1902491331ba444c489b880243a244cc5f710b11ad635a95dc912f18343038858826700640994893910a0eca447d69727a522361f4845a91172ed43978b788fef)) (q (ReplayFast.packedGroup 6 0x9823eac4b71951057e2f5815f287117fe2ff8a628d331f544bf45ff98fe11ac64443f19c362b2c2358e0484730b0407cc0f92812046a113c5a3130103e69db80f881ef0a0413f80f727a103e6a0480ad01c203e42d587bb00260a8424d8357074e12641138b1507a60fc44fc84ff15ba2c6c0488af4844f038407c85ab0f76004ca0480ad1eaa0a841ab8499074e183c1a687710d0e22341e983f1044e246207cd40901c20ed42fc82a104720d5c34c8b1510264e2424c849301f214149ea85ff0dab0c4466c88fb18551a661ab86d50d310d5e2a183568d3302b434c46d58daa0cfc36786a916191b562a186d4847302b45d88c3114ee3444674898903a21bec1908239059a431a34cd367092618c434c88128dab126c0568b0d0c6202ac282869913c226a40458089185d1a6624d80e9123202444fb43a7976230c46888cff19d2343c37d83a68497092cb1742ad81960982150c2ad13f60a8434c910485430a8414f9112855b1b5449591cd055a440a29bc12f0a6d27ee151829d054a458a32bd033204a12ac81545e38bc602bc32b49f9a18a41ac25d90be93ef2eb41768adc93eb33bc1768b2293e711cc234805b16e1262e4e9845892d325a46cb401f803e262a2fdc1bb0bf5188e22d84590c460ec24f8cde9157211ac6fe49ef9592119c55d49eb94962fcc2358bea93cf279c27c89e993d211c42328e0e93d32b5c2318ac293cf279c23884651c11279e56784631579256e4b5895a93c7128c25d92c693c32ecc56e89331759277e8c49303095e4bda4eecdfd08d637a24edc46d08c211bc56048f99dc605b474e40c981921172057c0af1131223647c849a805700ac064888c8a97152c73a405d806601724ebc67119a5275625e811c935326a453b482d87a220b24e9c1bb0ac525ae4b58ac908ca380a0faca93157207d4559497d8cde25f24e8c83f1105273635b95be9397167c5d045ff823617fa0c0c18108e9254e4a9866a939301f47a4487d99ea29c42358cfa8193032443e49098f0a167c0fe94a3026923ae664937282bb124c9e988eb02b9147628e85fb1212147c56f49c5a3e612ac8fe40af883210040574187a8ae19420c0c1870302072a4d8ccfb14e211c467949a9945e29bc4998a78933316dc3d8497d8dee56ac34946578f8e195c44c493f8b3e52940fe490d81aa390a057c0af21c923e627884ff1641232e40e86ce913b3034528846b18050e6e269839a90231aa4408487f9bca37e42358ab490f721fc43d889c916b59d4b03489dad2a479a43fd1ff23ea478a43dc4bd094a47da434c4932cbe0e6a3f6d333135503ce079828087bf0f7ca6d478789362c741768ce68c0326a430046ad85120a7476646798c0a19e2318c87b10fe475c86f4629882e101495b45fb8382072448445c991f21fb45ed45c1903a1b3227dc649057513d600995b487af0f5c4868ff487af0edc1e28ff681df03bcac241df83be4f221bcc9c31719080e5bd832505d22c7a0efc787040500c631985d10061019627e84fb16d100c61bc80650062096c2e9825312fa07fc0ef938509ea14341a9437980ca0ffc31440658062096c2e9806506f203a41f195e5270a14349c282870b8217242e9825d001a18ac31885652bbe21a405481b903761e142cd8ae907560b649e3875d08b621646b288190bb226cc300437980ca10fc2e085c90ba600c412d825d001a18c412981ff03be4e1427a850d087e07fc0ef93850aca06e416c8859127e266405441df87da26cc45d40658ba600c412d825d00ca0f8c056938503be01ce286856480cb174c018825b0ff214349c28065037a516a032c25d14624ef435681d1162a232c2e988bb0ff214342768631010e17042e4800d01d6153421d83d700f217ec9df868309aa0fac368830f066201cc032805b020e0de47f0406583a201942348b7280cb01944e281510a6a3384a0a407380e6554c401cd4f05c236aa039cb7b064a2a04598403180620ffc12e857d258100c6401807304b609742e9889d136214349c288b518ca315c52f8aff18fa30ec02d8030916b16c418788b5137b1f0c8f68231137a42e245acb511b02370445a8d38913b22743a7480380e618a612e857da81202b2039c57d277a097400680870c521874039810d0ba6172440148cb8b92174c04393bd00e6043430e825d001a200e2a6843b0aba0f9c28688650d0518a69de825d010e0034318862902360434489854d0f7b2194365462984a618c49de825d29be174c7da85c10b92096c006862b050e1fe4276850d0a9a10ec2b1807903fe06dc0de8cf10bf64efc341866d09aa176440187c32b8618a43de4803850e09743158ba702ca2724401863d2426232ca7f49c99b0a2a94a908dd2938f2ae454982ed146d0b6e66782db16820b7469442919d9e0a4479640cd88b6236c06683b093872b641708b8893830edc82b49a38bba268a4dec3c51f91248e4de8b191246126a437cfe30986418a435c86f228a21ac8a948d1a9922344ab8491d923a3f224dfcaad05da28d2356c6ad17722b8c1728be6937b5b046c649bb9ba62d541768d84937301f41fd493f86a62634af2893f178526ce0a983c5028126c6960902d251a230c1e28994935b08bc61449a9a6e20e024d3ca5b14d20bb451649a58d560cf240dd5c1160518f640d92a686e30dc431e914a91bf) (q (ReplayFast.packedGroup 6 0x46f48a09211124e49ac933902102760a8c1df81e729321c3c2cd86ff24f2552caa4926e924f46f48a0803d0b420edc1c187b90ec6249a522d4e324e9261e11d81fe924f559c933484f831a213cadb492588564d2a2b3c8190acd1b5e12e86d6833f16944c341598dea0564a30819e8407080c5228925124d291624d82ed19d128f68a49261052e47122e0c1ad0b86172c2e049878d72261a211d23708464a6a51cca9308e6365a51aca7315622acc51b8839152528be332850c89af1cec36541cb89ae072a39dc6a70d4a1cea514c0391dea550a513cc6714ba11ac6374a258b3e0a94a53488d911a31d21e5c3cb16d9127e51284b9093d28968ef84a3220d288e2d286b70c0a18bc4c3d681130d270e9c494952571231e5138a228ba305449b745498a922a422e7c18f0db506960d28ad886f306eca2d427f83ae13e433782ed150506961bc8a4503aa06945cb827f173a2e544998b8d04b628bc5cd437984fe2e745ca81a5145109fe2e885cf148a06945cb8b9509e609fc33e869b205a09641bc427f8b9e29142e881a504ba2e6c5cb8b9509e609645c681d704fe270c17e9387281509fe2e185cb04fe231c1a688308ba3173c522827f118e09645c685d1138625561a6867d0b96170c41845d18b9e291412c8b8d04ba2e6c0d28b97172a13cc09382fd0f4a1fc4b2a8b8f04ba2e6c23683bf12a9173e2ea8b8f08e617445cd41a5834a2e6c2e78b9d144a2e3cb2a8a4504fe288c51a4a258b9e2e745128271148928960d28473173506962e78b9d118e141c33d8565037a06922e7c5cf171e1414a478a4504fe288c5c984650ff22e42511c50507421f2c22e45cf8a02173c5c686f9144a231c12e8a4528a22e241a6868710ca4efa2e7c25b173611cc511427f8b9e2e3c13f8b930c3a28965cd847308da2914a188b9084ff11a4233827e92ab13345c8847f12aa2e622e7cad90b9e2e545128a45291e1414514ca29172d28965128a39173528965ca825d148a28945c98a3d08ca2e4251ec54d0b9e2b64a49855d171a14144998b968b9f2e742e78b9b173a59545228a39944a28d62358b92944b289c56c861d17362e5c5128b9d146a29145ca8a29926628a251ac1d5172a24cc5174a258c3a189c5124a278742289a517c6f7171a2e54b1d8b8729d24eda514c2591719289e377850515112896b2a88ff04c1288e12c8a4484ff2e6c12e8a4484fb09f413f80211f4926464c88afe9443593c16a86450b25172618285c8943f09cc10e4a1d887e07fc4624a1b876e327250cd06920ee0894833492180b2181c49046d798c2097436b8c42942f4a3490991c68d63168c358966691cb00cc77743df8b262394ab8437b86f60f7a508cdbf154211ac6db45098a120afa380c58b272e1c024ffcdd10a43370c2358aa487970f2c29090de9203153430688ca8d132bc4344822d1201271605280ea92e306b42e045bb9be214045b0420facaa083a293c437086a1b4a1d9c07712e10ebe1d7850507650c6e6298bc9223502c62dd80b0863332242318c7e862727fc18c8bcd06262f7218cc31b0642356a188c311062e0c6436a44d789ae4ca21b3c367009a149a44dc2350a561b2a3eac69d142108de6168c9719f6336c671823719e50a563ea89c505290dae44d836a92bf166c59493928a4314844af47d58faa0a52509c691076128460ca945c93934b044e486e4941f451c94e84af2529283624b82bc941731a4644846718fd229e45393a694130f4cb1440df81be4f9c36a4a078b5a0e62502d28f01c6453a501c2331fe527fe62c8b93062a3132102c577040927f60d688ca93f711ec27549f988422d321dcc47917860ee40a943bb8282054c1dd84788633311c18c8b8c92130a6448449f7849a25fcb544317862e1b52482c6a3120916ae2d58f54921f05b429f48eb880a35c20d7c6711509035e0d780d6893b243c24e90d082bb057447549e1882a5662342c685007d2776ac08ae293b32cbc5a249c789524a2a33bc0170cee00fa24fc49f221526a696592c5095e457203ec07d127923ee5b58b7908d628ea036c06d00de496a3bdc77b148116161e68476874b0e942c2485f8df223ea356c4ed10bd0a46356829086e713b41b9493385da24ca10ac0c7042926061968f24849717bc125480583e220124adc00d04ba2762495c00d04ba2842197c32f0019144e1768512861b0d2c18645718c8a15c22f9c5ef0be5048e2cb812291f713fcb3e48f3878a306a478c2e111e11fde37887f68cf30d2c33c42df91e6434a064c2df287100ae31380c9005505869fd86a902c25512479d24704464762216c00d004e18342a686cf0b8a207213bc27710b20b6441b842c874b0bb45e040c9874a03223d8c313179d05be225817102de41aa3d6d07521f612bc8784689997e3fca18bc32306220c5c5e345e3885a0b622e4c9770de9112e8a1928102da42da113d3152525009e11380272755089e01385650376089a013d3b7004d08e62e4844a81f3315c5c8844b18fa2bfc12b8c74804f009c36785e71789009e07085052a1a009c34480f9001a543c41f87b0804f0d5c11c94092aa21eb405680e127b6540407c8287076a003415d82732a8a168c1e888db0bc6256c66688f3004e02bc4b489c713ba02241768ae68bc702b42f18d61089611c44d386e4911b022c5314227844e) (ReplayFast.packedGroup 6 0x24c1e79177009a0f4c8c683b522a6050c889803304261c3c38886ff0eb609948c9855715d2239414382a10516089400a913107b2447c0cc918684cb013c049c0930ff25382049cfe929c2024c215907901aa109c8c884292326099476285a708ae45dc2c2845126820fa41ff91130aae08c47d08097226205c418291628127169c132845722ee161422394e107fe3fa4762917f2c5241e401780d5222609d489887cd03e2169c2dc85850d361e2c4a6809313f909d66b8934f0d45024e22a93350a9e09d44a180190125115ea7083ff1fd2169c02683bf08ae45fc133955920f1115e7f494e1085641e406a842923260efc026845684cb454ca708fe90b4e094c2eb96470b7245dc88f804d077e26648c98265085641e406a8457ad661c443ad9393222509968bb917f08ae552c22487c504ca372a4cccfe904a6169c2eb85b922ee0efc02694e107fe5334214907904ce45fa3e6c7cd23251b8e288840f1129099e037802f01aa099cae7425384a600c2178c28b05fe0052129c99920f20bc48988633232618ac12981ff22fe104c2ed86e322252666178913104a601dc10d85790ba65562178c633232617747f4862b133241e4889822505e20ffc2e99432933318cc8c985dd1fd218ac20f822b05e2444a493c5a726b92496614911291ef0f147f441e785420a2c8988f9d0029013e88f804f07a6079a027c3b522e223dc8bb804f124a1c3c3d78fe90baa174c1da803500be034421686c92322278488949258dfe552c9f8917f088e0fcc83c911302123fa247bc3d103cf3fa48c69153076a18cc0a19113223e079c38787170dfe1ee447b91712b320ffc200938f22fd23de1da9549079e45fcaa5917691bb03541e4884a9197168ca0889990bad21e606a95da8f2b33cc1738b508adb06740d24267a6621bfc026844904ce0e721d6c97f075a27da275c5c3119504be09782d2844f13ac11392b089d713ac95284ab251d13ae98a84a72515071e37486ef02b104460de8111031e158a088c4eb010e15b408881c70576046a275c4eb031a52d4a1896828de303c4988456d837a4fdc2b244eb8ba62324018429187864eca0e3ce47069a0d2404394c90b4a1e549fb869d001215b42d08291050e0adc43c80d104ba071c1da8bc91c9a3924727822107d9071e0e381bd0de2175c28685b90ac6348427548798f2a4fdc427c03129690a463ca869d069a1db41484795837a1592148d4c906960d341a48795162a3cb479e8f1311ee0a446934795a992070c1a4818d0a5d1c862d48a2313991c662878b0c893f127c390424b88ae092c22c46fda5be4bb4257916e8cb740cc14c90168b3b167432d44fb822613ea351c03904463c2a189c46306250e9e1508813074d0df615882d486870d0c1be45678b2620dc10a4133826601fa2aac6372ac10df6351855506f9148e46382f487fb063c07543e58ace1d740fe439f85820aec021818f16910e3e2f3879483b716b4aac41018b4a546a064c16b0349024e26994ac80bb03241304015802a017406883e524d60404049926c820346f4810803324220174068804b002a0f9493593f724ea0f2402f870f0dfe169c1c7954b073e066493784c924e603c49eb93091a3e16440ed80c080bb0174080926c87cb46f49089021021242d41e285a1009600540cd95b1050e0ffc20a8eb324ed0e3e8108015242246f40218047216a49ac084c41901aa237202ed2112042012c8de8033002a0efc02e926b0b4e042402f870f0e221bfc3ad954b24de5ae49849279272642d2084c01500ba49ac9fb92750b4e40841df91bd0066484406a90b524ce084438786ff2a964c24937405da0420efc90891bd002a3cec02e96492426566461480d5050e1ebc85a86ff109e4fc4aa59269088e49bc11783f324f104069089021009646f400a8f3b020249ac2d083c500ba56c490980d5050e42d4427931282030054049c5a7079e0e6202ec4150802106493b926f02ae42d200ad021002a450490891bd00960f941ff805d24d60f14084405d87ca0ffc908804b237a45041c7926f00ba49dc21a8433216a49e406a823101fd01768a083e5071e49bc1b483ff2422012c8de8015007a07a425a9275141242d406a806f02da024c38c871b0dfa1c44080805c871f0ffc8de842908560e3a1f2c01522820ff493783e524d6169ca7087bb07a600440099275096a128c93b80e724e50f96908804b237a45041e283e5097e042493b84170832146c93c8e7521690ff6908804b237a00548a083fd24d60f1420081098b4204dc084921287fb4844025914129c2148c1da83d324da552c93a83fd0f8900568a09211237a249c00a926f2042012c52a926b0b4e0f3c43c934b216a035420380ff0462088c93c8f57246121e61e785a724de16e443c9559216921e61ff9211009646f479d80d501fe08c41119279246218cc0f885eb0d6225dc0089586802b408400a83ff124e45048de8a5524d6169c1e7892508520e3e21390b524f249dc06a859b04625aba00ac927242246f479d90210096295493585a7079e24941c790b5002a035443c92790b3608c442583c914892956908804b237a45042d083c52956499a07fc369007a07a403783db0e321c6c38f86fd0e221d8407f4927a4da46f48a089270c6649e42cd9211009e46f49339021148f0efca554927a4da)))) (q (q (ReplayFast.packedGroup 6 0x4dc3d7876522860a843b382dd0d3a26ac8ab83d10e41094e200938f22b1086e037821a84330a74144829f2201035e02d873d0e56035ca3141ed82ce0b9c0828903004907ae0f58e0308e6370a0f5c46b08d237420e4c341068e32aa0e1c1d102f61d143a387390e52035c0a341bd931222340d24197832e554c59882e30649065e4018b7a821b1d7c40f855481331f9c45e406f8aae4e742ab810d00de06f42b49541013238ec7328197084e395c2a582f6832f043412994e0813315a4129810d032e02642ab810d0b4e094c37981c908b6070c23b8e84838702642ab81bd1cda01bc0e1859b1c8e012c5238e7a813301bc0e1859b1c8e012c2b48557037a4c2c08685a704a61bcc0e4841f046203549c9809910963ee421383bf2656116c2298f7e838755042ab8253021a3a5446a8e4700de012c2b48557037a4c2c129810d06961bcc0e4834f01aa026421984271d823e4c22d80ff296a088c79382190c5609bc7c2409984a60434a718aa1079202620dec253119204320cbc42729c101be03795411dcd01be2ab810d0b4e094c72381eb0de607240de856527ee4cac0cb8e9d261639c4721800f08b63b64a8b804b1f6a01bc2248ed680df0da40378704832f0d3c1a58f030aae04342d382531c8e06f40e1839929c239c44868e431d963a7498583ff084e234c0259517032e23e442d81ec8aaf04342d382532ab10e961d289d916e5152e71f82a31c9910962cd949884a704340de83d30ac907e6129945313b9039e21380e68223168401d81f903ee10943ae88190a963e82086c10d0221152e212847326e9134e26983aa82234e74427410d810e0444086449f893e186c117895c8a2f40fc21390388a271e8417e44dd824e2592049c0930c2e130425492fa88af074c39944558aea219c35684bf26050f067e08a031ff905fe04e817f102a19ca133c04d04cd07f621a95ba81cf24e43dd80110026039a002c00503f90e7602683c10739112e03b938287fb008c2b343f582220ff21f9c5350ba10fc63408b38841f078c10743e98b4e16121ecc111107908563108214811f0974047427783e609da066c84901990ece2d28570874f166430043918b72265a075c11101d50d363f693f0869311c42328dc88613420461490b8822b145c08a864c85e3187448942ef8d525b3a10dc07f043501f61fd807d07e908262e6820885bf25b42e7887a84cb13d433f4253839e07440e98a32846f1eb411b804f095243ca11bc4a7098241c2108c4a71fc105be65d816f222612a48fb416f894e1304885416b85de28ca0b0c54d0c1a50243fc84ed2986023c0b0850b0a0a0f441e9949302be1aacac8880502d62204125877327ba13d4124888f0dea5a04324833f0cda20041019489113a442451e83f1089218ec6cd416b8c1a530c2a683d302be1aacac8880528b606dc1e8850503fe020c2189477105a1e7418486470b9105862a6860d0ff2530c0b085072b7e1aac07c41618a9a1834a0487f92986023c0b586c50d7e227cac8869b2682201407c82ff0ca2058412481fe82c3058424a801309ea563a07cd64d279e03e4aa2416b8a9a1834a6185eb03e21cc435895910d5655141c8815e811f523c128808e82bf5934853413382de112c860816b229d023e9fe85eb03e21b2435e808f2872057c13d85a313a1023e2f594c30436023c0f18132811f530c2f5821b00421b240af808f03e208444a482810b062404070421189ba078c03f40f98022563a047c6c50b5217ac0f894c30d6e56442c9864504a2057a004c5d50c66023c1a4834d1c8e52d406883e31c9a3b3cb24800929da4e72047c6330b4659147aa808f0422023c3198252811f08dc9c286330baa2f142c685a31eaa4e3c07083d307a2236c132827504c20344a0485bf27fa21a429886c90d860bc4143956d073e08e407c868905be023c02589cb0fbd0bc6074811b074d09d6af693b684cb59147aa8251049a06ec2b186c90d8610b211bc6332a1a17545e285e70b46591407082370a0a214a11bc633046e094e9d5948f04c108de31985a32c8a3d54108c7cb0499079e070938f107e4ee20a2c1d7063e357c0a2419998fe2c0c62d8c231916144c64240938c2e277a027d113042206648c6804f2326024c8b881e71fd2447c8a987170096050c3dc886d04022d2c14580ab0d5a45fc11e8014842306648c6809322e20f1c7f441e78332463411b8fe9223e08448a94199809e464c049917111ee08dc9d987af0dfe06648bf81e707a245dcaa5911e83cf3b14049917111ee013c8c981e7222607dc83c8225226201dc4bb822f22c61d2c9a084172426094c15a915305e255c211bc09322e2010488941e7809e464c0499171082e23dc4924199809e464c0499171082e23dc8898c2922a6013c8c9809322e2105c47b9113242608940f3404f812645c447b91131fd2454c02781992b32484c3d7828705420a2c9988015046e41e4084911e846f024c8b882530d924644109843122fe08dc9fd82ff22620d6c5869186846f024c8b8964d0eea44c41ad91868427038472d8f2901590666049917107fe1064200841520f245fc8c8854b0159013e8898fe9012645c447b80d1009e592488f404f809e024c8b888f704a60ffc20c8401082a41e48bf919101b20fcc73a86c9262e096412883b326a60a8411b40939fd2) (ReplayFast.packedGroup 6 0x24e04985a70a9a0a6c99580132812586c10384290c1605842b185bf036e02ec586852e812701542d3854d05364cac009800f2c52502408d961b28620ffc0b78211046e081c214860b02c216fc06a866701261bac35586bf09d6037c0054093823608dc06a8667009e167c04984c90a0e19441a783bf1f4244a2103c6d3134a1b2a049c6b1012635a4027415b943208ac11890fe80ab1534a18800d00aa182c3de40558a9a0a6c0ad808500aa50c42d3855d27ee141c99582bd0582003c0098331295a153cae68429131607ac4ff415b8a9a50c42d3800d0bae06542dc815b13a624f20adc5a72c8e065415a9431001a5024b0d815b09ea0f7c02282ac82b7169c26486a90d56591ca18961b02b64f3c295801100420ab20adc5a70bae1534b0d9431112205842b181bb0267189413040858a9a158c0dc85a72862003404293e105b10216303898280ab50c400694090a9a586c35b8429086e182c2ae8563036e06e40dd8133040e0e2456883cd085a058435f833d010a056c02a42078d6e50c4a0484290b7e182c37a961b040e248c67b8c691b0a2fb45aa8dcf154a5994082815101125a42103c54d0ac606ec2ae85a72862141c99589ff001e188a099c54d0d6e182c21b84290dea5024b0d943109ca046c09982db053233da099c2db040e098499a89eb144e04cc26894d30e0a21f214dc3d30ab90a6614d8299009e0a5c00a429985320b3a379c59b0de51ade2a686b685f7053c17d470596ee0abc891822320d507ae1da81ea8c4b189412646f5a8621534b0d86f50da64bcc319816104c22afc2b146f5876a50c4a04854d2c360cf435586cb0c6610a4130933503d707ac4f746f38b2e473236dc6db255e05b48a846db89a2500c2ee88ec8423419402782111fc9178e2f182608d6f1b2c35586d32812586c19e434f846e03541a746b18126277c02784a723010bc65268bf708d62ffa037c06f05e105fe037817e85bf01bc16f44fb80de13ea0e3c06f038d1a46037963e8d0701bc390468180de232a2e7c06f0b9d01fe037807e82b301bc0ac419f80de067a33fc06f138919ce037899e87bf01bc1ef465180de284a324c06f0db5191e03789528a3b01bc28e418180de06021cdc06f073503be03780ee831701bc0c5463b80de25ea310c06f12e5187603788888c3701bc4ac461780de4ca2087c06f021d184e037894a8be301bc2f8460180de24ea2f9c06f0fd5179e03785f28ba301bc34145c980de221a2d9c06f114916ae037889e8b0b01bc339457180de22122b4c06f0d21159e037935a8a4b01bc29241ef80de07ba2abc06f2681155603788b08a9f01bc500454b80de2b7a275c06f2b09132603795be896301bcb4b449f80de57f2245c06f2b21121e03793be890b01bc32440f580de03d223bc06f1061114e037934c886701bc99b41cb80de1bd209bc06f0395020609b8080853b12fc14e442580de597cb4b43a9854a013a1cecc6f01122fca1b4cc6918d655e4636434f8236199c5538a4b2af22aa207bc0f727cd0d2e0e79138853f074c5a142898cc219a42c9426f88e6119c557410b82ce09bc5b0810b163509be082810719fd099e21094fc84a712dc25c804e849701bc4b3854e802f01bc34b85c30ee2005a09bd47703fe092a030c5a72611002e09b9155001601141338061040310ac2424061a22e04dc8aa8fdb00964414019825322c2166c8ac8201076a0f3c8ab954b0f8a1c3438b876300c20a7c0fd4201826e4554b14800ba0da3f6c882825322c24e4c1299161220a08c42cd87610e3e03549be800700160ed4425400b8ec21c7c1299161104e4494882823126fa001c2cd80391f72456420f80d500163d0c3ac87dd026e45542d388dd109645741df91570b72359431a9529026e4554a5694b10992456c243848b0a6a5384213915e826f3f6c882828922ba0f1c12991610b320dd48a1876704de445c0258425040204dc14584b1093e102c89a915f047a4562171c06f12250a26037825322c20f141449213185207dc143822520da449403b897705421a74489429fa28626bc88b429d897a013a144c253082e4582137c25322c2105c1d4426784a6458413383ff083e105c83694d722a9099e06882671fb60ed4882826f05124552137c29d04ce3f6c8828033076a03441e983cf22ba455c02691170b66017c38786ff073a552c137429d84a64584882859b04ce3f6c1da80d120da08c4aa6911684df111c438915884cf099c137825322c2169c88282312ab241b2133c26f1fb6169c14e915d0792099a14ed11701a2094c8b0829d22ae0efc5779104853b09748a1911701a2094c8b085b90bae574c88282590d3a0c2c2cd8bfd05420b04309426f84a645848aa859904de3f6c06895db222d0a26b24911684df45541e28fda84cf450c3b38afc84a718cc133915504de0ffc129426f9fb60f14137911684cf53b4836829d079e455c1448fdb0c66021caa4915912c6099a14ec1ad0c660a7414f94b722be3f6c88b804b299a41b414491050066035420e805f0e261c7435191250ff216aa14ed105009e167c7ed911700965334836828905421f4a144cfdb05120ed40d6829d053f01bc34e872085130ed47ed829f05120efc8ab429f9fb60a761e4915c851318cc2dc9667035a168c3c584ea84df01bc88285a11fb6012c0d695992426)) (q (ReplayFast.packedGroup 6 0x4cc48a28431229252ec1ad850f161a452a095c3730912451401a84a9025645442d18f550d920ffc0af921309930bfc14c44a9878a4512095d145070607dc3dc906b0ec6105c0954489a22a451425486c5091112a6084906a8913440c8a8914500821224112912300ee25dc3a583c5082e484c143845305c504ae88191450e5a484c112812b22451226881872d0ec21edc1e283838b320e041c184a90912013c1ff85ad29aa107c83544a987fe1224254914b0836453c0738405229112a6a7084a107a64532244c41722890a0e8818225009e167c14c8489102621ac141823d22911226881914503b20e12141c8130e322252095c2a105320a1c014c2ff2ae201dc4568589048e0a0cae88621002604ac2c28028807700ec01a80411f810e261c482b313410e267f892cf1fa90d661c483c513810d161e88100800f03542cd954310961d84003952a85f7320c58082ed18b1064e0c981910c610bc65b2813916c50616093961481430dcc130409d830a028404e88150b09047e0a7820d023d096e13182fa84ab37a46f089331bc507560e782eb2c2d052e0ea8bdb15ce052c12a8bfb12662fe20eac14b04aa2fec57394d1175e096452681d504b62ffc37b963b17f1095612a9385177909561788ae717d2052c172825517fe1404338869310821eac17e8bdb06b2136a12ac14b024a0d1412e8a4d0b160754380873504c61de424486d90df22f6c12a8ba5034a02d41218429041608340a6967f179512260a5825d149a1404a28825b17b50bc61b9806f05e1052e1b98c0109522ffc2448bdb15ce23840a582e705c22ebc05d8bbc821f170c2e5810e829709c45fd8ae717fe12245ed81d705fa1e9439c81272caa2fa427b814b00ae03f43f881e3077e15942668bf929c21a7423e881285e3231c17844a998022ffc52684730baa2fa2244c259149a11cc47f8be8800b0aac2cf86370e06144441588330fba1d8c00284888903185c055440d9fa63f041178fca8773443426191fc876711740e284e880cb1d3c03285ba86e70dcc01843a98ebe15cc3834389a5a20efc828437380aa0e221b4c4a70952013a15ad251249612bc89342b385460ea2140c69d0cb20ad40cf41d9a6e207620f9c4c90d8e1aec26882b305024d1c27286450cc607cc30c883706d20cb41d94369ad4e0982140c4d10cc6502436386bb0d8a139432282b32ba21db4ad294bf05024e244e1840d05fe004c00d865126560dcc1dc848117860da21dcc3b906d30694ad9917506d10ee62c28bc286e71b1c27296a70d8e1aec36284d109ca0acc9c486452b4a1034a5f86630502004c995876d06e63bfc00d865105fe502424083b902822a945f68b55011204f450c44d18b4a1342272c645056614a2268c645056619aa1fec68507f9120615984810d8e13243ea855c89930acc32284878baa5172240d409090213d435d864505660a0417f81f30b4a121c3b595970061120632282b3281213d41414247848e085a23cc23b03ba20da22ac2492bd100060008cfc888300043a6443780021d4a214c0010e110f7e000875087bb00043ab438f8d76072a1c4c5d329c10e1e31982b517890de6a8685a32cce0e3c2ab429d8d5a15d422a829d23110d9e0c680ea86bb147c09b434f8a0e1f8a167d47d0c410ab6818841f1f910a6e8128c291fe108d600589e3135108ae42c856683df3be424941e9a8ee0982096c1e90ba604b20f4c1e9012609820f4ccc5012629acb0d84711971076e2b88fb4825b04b4662803102d70154a70412d812629ac2398cb281270944049412186a2313c19087b081bf042c5fc40939626024c09082e701be326a090c09304ba331437d8b1303ae0d743d2883b0242331c2ea8cb3286211b465c41218126097466286fb162658dc66093851942026c081c4ed291d037e589809303ba0bb41708cc7194202ee2e185cb0cfa043a049c25904a232aa037c505291d01b636281ad0d0501562a6829b0a9a01b42b181b700aa1574305862b0b4e50c400694092c360ffc50381db286a1104008869d0a1a01bc143886110ca1b4424385d107ba13642ec85f5012623140a08479077e22ea049c1a507da1b6c26894ff218501be037869528c2154a036c54d053601543fc87d500aa01b435d85a70cca1322036c54d00da058436886a70d5655c4042d3cf088101b6b0d943104c201b43758379049901b602a85a7286200342a686d10c0e19dc14d868280ab15342d39431001a0154214865f0b7201542a684292ade158c0dd85a708ba226c008829b265501562a6855d27ee15342ae8a090a9a02ec02a816f0b4e1574108803301260a1ca18800d07fe08dc22080d50c0e182c0b0806d076a0efc995800f00262bec04285090d7e16ac245868b0a0e164c3288a0f0c6a289492c406da862586c2a680930ac6110430580550aba05840db8ba70176084411b80d502de0484143940901be2b4428283cd28621534b0d94090ac606dc090816b025a01b45298a2b12662962036c54d006614d403681030902460a096cad5159a24cc51f40df94ba292c5458aab15222aa41118904817702ec21485bf01be15342ae84950a0a07bc283941081bf02ec21485bf01262c3407882bc80db07a42a683ff00da2bec1b392548177169ca18800d0a9a08d4365956f0d4e1a9440881ef002604b49958505070d) (q (ReplayFast.packedGroup 6 0x11b463a42cd81fa14c40b6856c8547251428a410d821a15ba0c0c00b24be0a8c14691b280a352cc2c18485296201440c0422b8fe21102100c3d302d507862dc848483bf16e40af40c1886e1df4121401d8b1a15fc307401b801e007400d9685018103de0ce8fd102950236045808d034903360e9940903be153436486bd0d86168c1c383730f1e4e3c2ab8f5501c21f8c1c880cd262e0a8407b93b705b61b541de40cd8a9a0e1c36186bd06e61e3c2ab87e3271e122c36481ad01c2168c04780cd1eaa2f140e981df04024edc1b9822105b607049e8899a83bf1b240d686bd03be1824302822a83bf023c36486c303be10b434041df8a9a1af43c793468243168c0af40af8baa10b2047c54d00e2523c35e825d0b4659141f440718426168c36186c903a607842a6836300de0d5c2c484930bd206b44ba9655076a0974a04808f29c600240ef93230f8e51040388287015e206c09082cd113102be057824b8626068a038c07104060c5c05741df87ea0e7c15087870936118c4fa41d38c66077c36486c3064e10b4a0486bd09160c9c12881df0d920784195878b09da168c12581ad0d8617e40e98365078e13ec2c986070bd21b9400443c788725a0a1b2c5f903be0c9c19584ed0d920784128931703a7046c1b280011116074c30a88a901250d9608d957b0001074e6bb81d71816074c037897d15d90cae10981de864f17540efc6bd0916168c0ef815e84971af41da824b0b460f22125c3b503bf077ca5b86c928121b0c1ab834f0a9a1af41258633015a03843c784930aae018c2f081bd21720f1c7e441df8d924edca04854d035a168c12580ad03be42dc0b28679178a3d54a2081c10441092e35e86c9035a0974070883f0aae523a07fd5b302360002038c11b2b66246400040698016000410c86d480c740b407f80632c52018c07f91c7251a16841e28069242e01c49558985065501c61b9928d078a03fc084929f125e576c41780d10f5e1bfc998954b04964a5c5088fb51d46537a034d28d078a03fc03492ab0c660424497899480d34a341e284171329018e07f91c704264aac2cd83b5242e01c494f832710ea01a421580d1128a018caa6432784260ed4946832700c60d944ca4327a51a01c494f821303fe09441b2821325560ed407f91c7132a285c117832680e3485c10992ab076a03fc8e38071251a102c4ca832bac92285c031822f01a20c9e143927f2ad200a42654071a42e012c07f91c704264aac2cd83b500660f3c94b84052a9601c43e292390e1a1c5c3b18077263e017ca96823b01a208bca5c80a12d1a0cac93f424ba53e111c99a8d7109110426218938e81ff485c1b9824b238e42fc06a8109251a03fcaa492ab0b36107c2ac923903fe094452f84270ab903fe85f91c702124a3406a804b04964a7c49683db01fe1c6c38f80010e221d84b59952d076a167c50392ac8497471c85f870b1186088c47e8633247203b436281f10bd616ac956921704120ed4125859f009603541938ba089131dcc91c40e3940a038c4e3448587a2574a20ec65b1fe1102670b81511261101e2c0857902bd0fa62ab83c98916057a1d3ca391b01056e0ad8a192222088c8974383836e14ba1c0c4731bf90dc66888cef164624cc68b436986d24c04260918486b700f411782a91e010486090890684271fe431985a3291e3d545e282132ae61584141c1bb0443097c1304213a91e18cc2ea80278d861b24013420187560e34054415f86e6175a035c06b025758a41e985a726ba5a9a04bc01f13ce255c4b0846b126901ae03585a726ba58a41e980452922317a00fc98f003e2dc42328a4080d758a41e9804503fa01ac04b96f327564d0c050956f0195025eb1483d303fa5242035d62907a6396c75184f480d30114100405d8d5e155a01ac7ff0fa100c62cd82311451000601891450b4e000483594d514121fe2000cfd9006245142d380d51d4a00d48a8841f00ba4524881859b0462001c9c98559012e44541da83c9077e1d643b0912317fa45348a387810e3e073c2dc937d1aca03cc0358069009e0fa40008451090a0494258913305320dc202ec03522a2440c017859b046215aa01ac0350c66035401891452a92452420386332206169c88a804b2d661c4c38e86a3224601547aa403580624514881863307920efc8a691470f1616e48a78345083a0fa4027859f0ab2448c0478ea9266a0172018cfd9220600c48358109222900c6881812b22a2168c7ec80310c560dd410980352286088489181611ea904ae20b8fd9078a440c7ec8375006a26b48a140318062057c835812b04264542095c031082e440c7ec83c5185100c61ba803122a2440c117828280630dd40959123006217ac0b08bc482570dd4881812b04420a0e8a180351fb104ae881804102be41ac1ba821322a2105c2ee89a3074e04ac1414213a2063f641e28c291fb20f148818375080210548a4914f0bd21b2466186c310260a84656415f9fb203541e284192206592488a412b876a0edc1e19147229a04062dc80f386e6040201ac4a90256448c2449145006a03cc8a88383044a1ee43b18ebd082e0a0a079c373228a03cc1ff938f0d924524204914e81e7451401a85a107021ebc095912306e612246149213050e0a6438286c902be1e3c07082130be6574406c80db0b0a0b44079415fa29e) (ReplayFast.packedGroup 6 0x502408d85d505c60dcc2ea80710d8a4edc1309409001a169441f85e50492189c321864512de4f14188806903022c5493e927b095a5222197c45b04dd0c762d1964506f10b9696081d311d10b869c282e105b206e42b142e18cfa143216ec1d7116a1cca14ec2ed1b3509e6af9813084d311c45214221883221e20d3d527141904863b486ec80e301c49fe4009876a100c21e800881db04840768339066618cca3a40ed8d7e15a41a783b1001e561c35f8569069e0ec442885fb001a1b2409085a30c66069c14e892104f203b405684410441069e1d8855708a20ef4a6f843c824304841a783aa824316e409041a38b6e04820a2c259162904c60a28c7b01fe299c09885d5034d02360d18167028a03fc533808d015a2c1c644810718f631bc1bb805b1f9a0e347df40ff81fe323c58381a302ce32241348c6105c20b7461942e1863a20e216ec14518f632240d3965518de0ddc13481a30a722c1c08380ff191e0b7462186d70cea000447a838d08fe56e494742dd834e0cbc05d4269a9a2069c0d18b071912041c07f8c8f09e6059c0a28c7b0236096453380ad011a41cc2858130834f2c1c64480ff191e32544998c610cde051463d81a30a72041c27981cf02ce049c0d38c3302360bac0ea8655009e23d439b897908fe1d0c64896572cd250fa0d3cb07191203fc647893305b9068ea0481a4828b05146378b0701fe323c568961b192a31844998c88828b03fc6478b07024e13dc9de81a528621534b0d8a6718c211a402d8c81028a55d46198563192232240dc8151020e14d40d38099126e09a40d1413188de31ba07fcb07281203fc0988c330cca0d3a098cc89192a03fc61981a5020e13fc0988c4305ca0b8439c87a508ae0b76a688c60826304c416e82d885c30b941a542dd834a1a1c33d8c43192a049417282dd18c2115c3d287390596322216ec0ff29a230ca07fc0ff05ba4e1462140ff850e03fa134c2ed05c232541348c42811b02340448c7a85330d7c1304015802a0a620bbc3ff015a100a00ac015054a05da225c6551b81110645f81bd10ed103e314844c87e70fcc36e8184864f20fc2ab407780ee25dc19340f988d6366a042c0f901090f8620783e08467162446085f0819308cc064431d863e0c740d2442fac36081a209cc7b14be11cc63242cd810e0b32018c413006106162798184869311bc1a443db80220f6a1e3c587078d091e03d8246868b16e41a243bd8c5e1e3a14fc1cf053d0dbe1ff89c8828b0b9c0a242f1835a2402015c36f00550afe51883a508d6163a146c3e3044d096e13982d283e713241504177851e0a9c8804015809e0054146829882730234534809114b10196032853127fa0dcc5b3813902ee2d42032c37316ce04e45a8806502ef11cc51b4065a812052c0328151014e2d92032caff08822d0c1b98b672812052ca0d87a90e920c8414f8b610a8a05dc58d80fd0206044c57f844116860dcc5b394090296506c3d087930f4a20ec190806503e64ff41388b6901362cb434381cb0b921a8435582bf04b62cea0f9c11316c62bfc2208b4306e62d9ca04814b28361ea43cf87a50fe22d8409c948f014e14345b282f107e62cb4350934682732bfc1b98b6708822d0c37d940902960c84a0d87a50f521fc43a4879f03e6078ca47806f014e158c2768b6316ca2d84298851902a204e44218b1b1c962cb459d808726464cb20f9caff08822d0c1b98b672812052ca0d87a90e921e9441d87f106420a7c2ea8b690df628dc044898f0a46231c5b18b610cde1a340f9893102f606a425784ce83e7130425381730352133a032d409029601940f9866506e60ef42768523291e007a1ded40902962bfc2208b4306e62d9ca0d87a5107607cc3328b690ca61bec1de8b630cde1a321dec4412812052c329837316ce07cc3328b6916862bfca0d87a5107614cc1de406595fe11045a1837316ce506c3d2883b03e619945b4865316a20194217809b16c60ef69c28b2c83e711045a1837316ce2bfc58d831d2812052c9f487a90e920a7c32988af16c2046c085946500162d9436381f3067a4fec35a81ff0106113c2fa81a1077a0e3c5b480e90cda2a0c2918064882b052c08d841488830dcc57f8259146e2d9c9db830f065a093c59d8b1102aa5a8c5b2429185221c8a21cc50b042510b62ea94e082b70504462813b02b510560858000881b141410943c198ae31f463b8c7512662bfa116c40d078208c4116904087b7008403b80ca811f023c9fe42e9a852253c59182e917090f1e2bb858112dd0ef635d86630ced0c0e33e85cb08ed03be374830305ae0ac4077439f8b96114c13c439191b2018a01dc8550a5a45bc25d92ec805f00ec3c28ff5005e4212195c05903950a463bc8793023d01162f487e48053018c818822f050a408c01483911fb20a44022902506ca12e408e4045807a2ba43b0880b00ee0114195968d2b4e40bc0b383ff096a14fa148d031050a08bc811802907223f6401e8ae90ec21edc0318291204a011419596a687230a14818822f20460a5e03b95690cfe245a014c2870052405c14b955f00010d968128365082a40ba1b2d02503a6105c81843638cfa218a02bc12700ad0d5e6de81b11b7509be508826f1bce11a455b432b886a112a193c05d0d36234218bc6f90dee3182189cc5714b611c463042db98d2))))) (q (q (q (ReplayFast.packedGroup 6 0x15c03680f30b6a16dc1c7406d80ae03cc34e820500da16d42c384070b06067c08085a5038250fc03e41c18b7e05d6a2385630a1a06e44fd88a125ea0ae202bc00907a6015c0e0863f02ea15f20e0c8ab02ea028436385c5001222ac0ba805707a20f4c34e85a50afa51dc96090eb054609aca1f891907da0fdc9d883fc82eb0964038805707a20f4c0ba92c11146029c0bcc6e7274105d612885c500e2097402b83d107a61a742d2817902ea4ff4a0480a70d8e191c1bf824b081e4e8424e417984ba05142c78463074a044c208417588221bbc30f8a2080af015c0bc83d10d3a1414128825901d2037c032865327fa502405381130a621ae40a5841103960a7c083866d02ea0d0417682551bee32f46fd80bd024e0544115818482eb36646c996791b29015e0bc806506e61a7427686530a0a037c12c93fd2812029c298814b053e041c02b81752bee131a0bcc3730d3a194c0e0817909da1414a04806501be052c0fc810700ae05d46cb912d1b25015e6fe8df700ae36620bcc1c1281205e20e0c8ab001a17141b983d10d3a1694032940901d20f8c0a586610512037c083850503ea07dc6fe8d9908d61bec12a893d11b60fbc0e08dfb265a054429a8239126d07de00682ed1b2625a46cb9477127a236c1f786f7194e07046ca8615265a14d41a18d58835b0bd403141a9835200248188055035906a61668009035207dc0318301085a0a44b1e43019fe2409414d8b4d09fa0192166c00905990a460048291059b40c4156841b082e40bca779024852300240d481f70baa018c4c88c7c83ef3fc401488cc83530dcc0049031068a409c0d481f7076a0f4c812841720063fc414d8941050a111c224844f205107de0d48373068a1a7400490310cb2101ca63838b033e40948018ff1205e108481383b712824ff4223826e83531a741b981a903ee531c14041f7801240c41e981ac835300240fb83d3035107de817869d06e6002481881ad27ee28240008fc9119a16cc16641a9835211120d6cff103523f2411883ff05360ed40d641a9a04a0ffc1b98009206206a47f88b4d070a07dc142822f0f5e0d148118765204e1b1c801931f130e10ea0d4c009204a0ffc0d480631fe200a41e1829a8353409400490310b4a06a41da8291205e0ffc3638ff1053608bc8114291876a0ffc25284bf205600041b68287052106a61b9902507fe1f5414381a90523484c7f841f780522d320d6c009204a3f2481881a903ee3fc20d4c3c3076e018c080902682f711cc087412d8d661a7c4db832b27c1043ea048c0d026204b46d4832116f2035c0bd810f159219941a78e13024e17546e8805b09ee0ccc3e7412d96f205ec06b810f15920794127812d016a0a4402d88ff1ba105ee0989409181a344419180d7021e2b2404481d116f2222c1a581ad1b52093c09685d5016a374402d88450e4e1c9439c874302f605cc29881a92ae613b40a341ad85ce2de206bc1ad1c362de406b94d11b51035e09886f9063e157409886f928123034190810f159254d43d482ed0112074427680d71ba214141808e12835b06b470d431fa81230340878ac90a62150c20441ada81234445bc811b111606b2180c2ed0e661e9441d83508523043c564833506c23034098830f065221141488d78821f5024087830116f20c7c7098c0d039e02ec098832106aa1e9441d96551c360d4637c9636863f01bc05d410f821e0c0612c8da8821f0d4408740bb96f224ac12c8da906020b9c43982ed1a2202ec70d430183c60c7c0898dd12862037c23093fd291e029c701841127720d7c88789cf2722186c2c484d90fee0fe42868a2f06010d7e06281e30b9e443a18fc2591b5250246068d1102060c7c5bc81d72862037c1aa87a50f521ce43a495bd012232221a5c11b11160002087c10f10e50d2608d888b05ce000219cc0cd0d9d043e5bc82591b520bb41738e1b1a2219f4495810e866703441a8887316f20bb41738e1b1a22098449593b112aa172c23c42e391420cfa16ec4310159092618781e90d9d07b61a4826e83d31aac18841df8b4e0f3c0ef416f82de08c411b41e78236199c00040df80f636e42ea80df1be2079c03240df81be534467f41e783560dcc03d8db9156237bc2358de1118e37ac6c882ed05ba0e540f440df81be0dcc6f740df83562ac463a807b1b7211ac6f088c71bd650240a581bd0646037c6c881ed03ce37c20f6d62d00ca14c40f641e78296087c03240df850e01ec6dc88ff1be2046c03280df035b0bac00041ab835601ec0378db8835709746f78c752812052c12c8d9128361e9441d8065035637c417686f72c6e37aa0d5c07b0baa36e20bcd4d1082901ee0bc807b156105e63ed817918ea50248db4179835a06ac3ed8d9100ca075c1b98def27ca1ea43a484671bc2078ca0493fd029614c40bc8087275106b63ed8d9100ca06b467f82e7281210520d6c3731bde119c6f081e3275227941da83731bde119c6f080930c2a1f6c6c8806503ae4f943d08779048631d41068d6d0f4e209437d943303ce18b4112948f0d560cc41eb81010d9901ee1b987d880d3141c2ae401780f6020c22f400980d2005c03885c50012003414494090c0e02b2004c01700d2171436181ad00e2003414485e9001106b6124801680d301a400bc06d0d8a06b400b406980d209261e9859480d3) (ReplayFast.packedGroup 6 0x19463e8c57270a35d463b401b876a02f412e81e3032a03640119385015252b42b8800f025e014c00d807503060b0416740bd818e0ed406087c90cfa56749c294ad004602f412e856307ea125c23688b9021d031e05e83b5018219f4ace87c9270a52b4011856307ea06ac24b88b88183036c05ed6e1061502a628680a8802f005c491407f81be08f421f407383b220d200cc50f07c1005e00b88bb0d1e2634041861500325024039807f03420b0c5a08bd9039e355c106814f017a098c17c87970f321fc43be824128860d349c296071b0d02f61069367025e361c09380bd1b06030405a8a91022610441d885bd05a903061a380c0817b0d1c05e96ad0efa10da041c3732d6101fea048164803306846c640179176005c03f808300321bbc1be40179176005c4c6823f276209449c2837304e60dfc1e380192aca0adc2d580f1137614349e980fa810722ec2038017043a01fc1268019038a242a00bc23b002d01fe45d823b002e07744c684070046087415d82c104ee168c28a86cd00861ba442b4019917608ec00b80190476077420385a712de287c13b4019917608fc9d89385004626ec2868946802f22ec0ee892327624e1406380170dde1bac23c82d905aa06e4a0880230b4e1b3415889bb0a1a120200bc8bb04a2085400c8011047e4e141b980cb00fe06e416c89830dd2194400b85a70346020a03fc8bb002208fc06583db042a031c9c2807f032222ec16a81ad131a00441b98023058216ac4dd850d092e581407d41ad80225024348419185a221642d282bd05761a440c8850d292101ce45d961d04e60b4c0dc8072834322ec0d089bf11ae523a0d0c373034203440d695e508e25ac20d6c00d281222ec2a6805528b61fe4aba81b90fde2c340d686070c1a260a0d6c923001a22ec222843b07ce260c33480eb067e26ea0d0c0d128f20bb45ad846b16a500860108264833f089c06f417582ea409a0c0c18100aa50320c4cfc9201e088c7f8418187a6084a0bac4492051059e5ec96cb149105860c0821900020aa414991b0821b167c086415f8c4e37220abc4a30942013a09fc96d0566204a081c10320a23f7425d904a8207094c4374097812e0ee48f040ffa70a125c3e4405da1d601746c080ff04ba01940eb8dbf27ca1e843bc80d11bb2030c88780b3195e32c41228243286e012c10596932142319207fc10321d601746c0806511e234e463296e106165794466405dadc24c8c0f18dd90186443c05f81db015203fc1dd81f1043615544bb805d080d04f64de80ff84ba31cc07f412186ba126208bc6fb062e318a080c023114d03ee5ab83cb04620a5201ac7d1006a1fea079cc5f023500c60b3803081e3169c0af40d78b6e16d42f940b184d20ba204bc253220e12ec8f3409586e604c2040c37302c101b60318001094612ec954406784da094c27040578bea097a015c5890c82191418340239156004ca4780130ff200341b9806d002603c401580630352015c011806501be0bd427f80fb13e1008e00685a501e21ae403683c9002600ac0d4805707aa018c004802306e6228c1728157000204f40408067033d02060d080b080cf228c36394610bea2b941bd836b01ae11c451d40578026018c03686c70012008c0ef94ef244a000409e8065119e50fc2b283fb07ee06ec2f6845c805703c435c848b0b4a01b41e486c7001a004ca048057244a019c04083e300ca55b4015408181e21ae424585a5002601b41b983c900ae077c00494ef01e619849128095001a15940dd893d003d015e2d280f10d7201b41e4848b001a0dcc009810100ae03cc144856503760204ab69475012d02061198081057d03ce0068067890e5184322806680af004c00480f10d8e5024080805701e50406006806d06e64e1415f80fb86e601b400985a501f60f54203964708f60eca07dc5b90742057a04ac877083e04fa015c2390241008e011802b0022004c1ea87f92dad019e4b78066804701b41b985a52c8e101c0118013033e157202fc6a9090500ae03681df0b72002404a80fb0022169402f815f074222ac0108013291e06b401580a0812b01b42d285b900be008c17985930c8a25bc455806785122c5202fc013291e01b41b985b9003206d49c288ab001216940af81df00260afc0d4806300be000409e87f9003d017e07d83b500ce040401781170b620c2406a80950e361c4402f804b242a062490c41178042004415b864b2922045a080c0210c0658e207dc2e500f2228a041c0210022098406380cb07b6020c3bf843f065d03ce078884700da0dcc0988013291e1fe44d38471078103c6009855c80db004ca478013275600342e186970b4a01b405040818c3e116a03ecfd51f7e3f7c17b8fe680db197423c847680af02b4271401380ae586ca04806d0026002402b869d0b4a19ac32086450a9a516c1c186d080db015c1b9807d00261714036800d05120a0ca2d401380ae1534009820106e60d14004805701021112071c0e3000101f603e80090d3a0dcc2d9943f00da00341408407068a16940ba407d81e61a7410240138c861a74a2e800906e601b400680570026282403e8715098a08242d9943e80fb03ec07884f506760ae2009c64300120dcc036800d00ae01f4a38871509aa004c99d843f088a0a042f8820880fb002402b854700aa1112036d43100af)) (q (ReplayFast.packedGroup 6 0x234003c007013901be0478033002e376400788c527e6101c03785e68067005c0078259221e09742c783a508c600ca01ad10f01a222cc0808153006a576c0a04017801e01cc0f180d1002e0ed403880750256096401180d9166e026cb5385cf007644640818bbb012d026e03a800f00e6096459b8145002e01c4095810101b2008c0f1850507a2026c2e7856281370af424b809280eb04ac039802300ea036404c407580ea0294011801700e6078c28280d90c9201ec2a0886a80f719242a5881280eb008c00b8071001e01cc06c80990a0a01ec451823300e902660f196a70b9e0e4203dc01700e2008c453808d04b20944007850507a20f0403b85e72ab501de03d884d009a108a03ac8a3123e330c02ec3f51025005e007807303c6097406c8023032a58a400b804b0b9e19fc03a855f026e089a025c39110d6204c07a8120802f003c12e8259002e163c2368033a8620f8a007c07303c65954a4782710ac60944047805d041e0364019800f03e201da019c25d0a96185c28d851d08b21092007c10101b20fd401180d1027e314c4b6911b1026024c01981fb0336012c1d581e1295a1d6437e82b511c6111c0c5800f266204ec8d288eb22cd0176b2a948f04b2170c2e5808f00461a6c6ec80bf221e078ca2d897129c6184c187805c8127034416f88b9063501ce03982592862024c40d825d0262595416d4093a86201cc12c802303c6097404c96550ac602ec04980df0c2a17f4231846d1b862d546c2910f03ae0b9c1fa943719ee0c3c1604099a86201cc12c8251004609740cb9385021e024c0e480df040618542fe846308da08fc4dd85cd0132443c29b809b142a36ac5bd891503ae0524607409b818a097408780930c2a1bdc3168823104220a43f887ab013626d46d283250cde1934b0383dd08fa0e5435083f11279026e12e810f28360bb445b891515d50266702829d16d501ee068878d11e60a12039d48f011e01cc049823b04ba13b49fb82590132443c960807b1416037cb2a8505088a15040cc409987ea19fc48f80de80f7287496080de80e7008c0008259011e0264039948f011e09740878a09013601ea046c7c30119026e2fe846d2522472c36f92b280f750c406f407384b2023c04c800104ba043c0f18c5b1606075c37d82fd0f4a1ce43f8883b291e13b4504809b191601ccb2a85c3190a282c63481272816127c236807b078a0efc05180a525264704a1184cd06c62efc086409bac6e026c6429385187d0266049825d021e1854068910f1bb202cc04c88c51416316c58183192caa075c37d82fd191635dc3d287a10de620ec3bc96370486321428288771f420b1a04cc0b30c2a082c1238243100207cc3bc8b1f0a2633a2039c023069d010602084bd00e502461b98082806300c47f940398c9e3a82018c031206a00e482084170122408a01cc031206a18cc8118039012210040849038812302a40189035054a047490984b7097a12ac26187e1207a40fc81d8051001500e601890351f961064011803920861a24af38c29169a002c1e187e1097a12ac81e903f00a240ea01cd0230b4618cc0118f552086153415289d5207d00c60188181208100de100948e8063008c82180310132169c9fc8fcb0462008c821800b101e0abc0488760806302647e58231083e166c2fc80390062002c40782af0ec23ee401b8516806300c48114099a9ae008c29340918bf2002c7e5841f05ee40e401b903f084e039c06f94e3004608d201bc22d1f9605b401b84c1015100c67f98031008e024401180f281234fdca484031808e169c04c8927072602447e58031207102a601190428133169c49383931f960bdc81c4091850e0a2c3c19018810704c404180990cca256c048854d01521cec36740998132362ca048b5b069233ea054d409012250c4555839d0a9a02643aa8d8b06822d6c5f981cf021e041c041895b0cca0cc41a7812d1ad6375c276814f024e05cc68987410e92578c21480e5016e32d42e1815f0605024604c94090eaa362c5ad8bf3039e020c0878dbf0a720244b1287450e821d0c3f887fd0f460d54af182e70cfa33ecb7386650a0e00746eb82ef07e6376a04ccb5b28122fcc0e7810f276e586ca68830f065a36fc67d8d6b18de27b43a087790f2609641278aab196a02d408f40839bbe02a46c586f928122fcc0878b5b0106584c0838933069602640008dd7024a34f4b0e93671ad62d241589537062a06cc023927b097a4a12054cb5b276e02a46ef82eb066e33ea054d409276e0cdc1a540a79fe240c41568c9d05ee4094814842729c902768cb82212381023694880d12062576c90c4043808610cc0bf8118803b007418e401b8036014c04788a3014e523c1e88178803709740988259022e09440298087011e006c62a801718e2531c6328afd123e228c298809d03fe0694477817d18921ddc616405384b20974029813103c64ea4047938507824b0423182fa80a709640f180dd017e02cc06193a92dc2023c00d80530b8a008c9c2889305a64ff404696e105a6085c3bf825b05fe03a42d8408d914e03444628153006a050428a95db04422cf429e87c12b52056ca4d40538036097400b92c100ca36fc6c08caf19620bf43d087790486082c462401b876a02f4203838703c60964128805300365b8410d89b280a709741da808d08da) (q (ReplayFast.packedGroup 6 0x13c40a881d10cde2c5cabe8127030a04543fa86e10e7e0f7c069814680b70dcc67780bd08e2339406d8ad119c5015e06793350746037402b85cd015209ec096402f80b6022c0628507076a05dc09d80ff06ce15341b9815f06620a1c011868b010a111435f81970c6a03744f9802e82ef153406285070d3604ec07f837302be008c0bb843d088a17c406b817b00930cfc24b804882bf0ed40b540ff80b6022c1b980c5076a502401184730a9a01541a5811b021e177c07f833e8207008c0af40c5804626dc359816f00b6022e237806480b70ed4a04802300b603140bf8189034202b408d94e110ee040c04580de834306241da8373034604ec198819f86e603720c4c0c50ff105fe06294090ff211bc0a540c589da0dcc02d83b5281204ec1878023018a0074177817b08de11cc0a581311bf2041c04485350385031634d8373281204ec011854d02fe081c00a85f30c4e03120bfc0550a9a141c1b9805b076a04ec011868b050e0cc40bb8085088a1afc0cb8635005f0ed406283ad005e0f5c1ac893f144a06220bbc13b066201542a6869b2812008c075800f018a057c4bf931b05c605920b7c0230a9a060c365414982de0da48c792fd095e4c1a09dc0230b82003421c83388223042c0a540f981f2024a020c42100810076319801c804f18cc0134105844a0442077c6eb01dd03ee4ce841c800b129c00240e18b364de41d4940281b702f42398cee81374a4c1e2903281071cbc23980f0802b05fc3198015035e502413a850b0a0a126c1b880db08d62c746738d091266341a01fc1490356020a00ac03f001205fc31980150d9202bc00e4015a812046c004801505421afc004803f01365024056863301c209d40c0817f01b6068c282815d092e05dc074819e81b7036c0d0409b8c660384a048181069e10e40ae8177029100fe0049409030218cc2a6811b007e00541a78439092e0cfc0b2813a807f516c0dd800904ea1534a0486070c1a06043198015054203ec0c98133007e58d458a833f000205cc08281188107026c04140fb8c0e1afc17f827d08aa03ea0a0c5a902fe18cc0a0860082ff008c3198213275603140bf87f9070d05fe4db86b302fe17ac3e5825e839718cc07040f392fe028201fc33d04f61aac306860701e600fc05441c98c6616aa0cfc8e9033d04e609c814b18fa022403d41c7a66a03120e2d4090159070617581a0837f0acc3eb82a7220d06f623180a281ff4e1407f850c816b0d1c05a83de836b43aca73863e8137068c0a48463013501de237846d00ed001e003854882cf001c0b34133800e04ca0d9c00705b900860038020835f001c53a40b1800e02c2057c007015d06b60038a388357001c4ed41a3800e07b20d0c00703cd0036006873a8337001c3bd4199800e0afa0cbc00d064d0656006828882ef001c0bb4193800e0a62076c00701d9064600384128317001c13c4183801a0caa09cc007027105fe006839e82fb001c1894179800e0e9a0b9c00711f5028600380a0804f001c013416d800e178a0b2c00703d5007e003801e82bf003426b415b800e06f2024c00d0091056600381f882a700341044149800e09ba0a2c00703f9050600681c6827f00340ac413d800e28d209dc00713fd04de003852080b3003402c412f800e06ba096c00d12dd04ae00385fe824b001c4f44121800e25a208fc00712d50466003889c822f001c43f4113800e26c2086c00709e9042600389928203003449e40fb801a220a07ac00d0ba103ce006889681e3001c3334025800e0092072c0072d0d0376003947481b7001c52140d9800e56ea068c00d107d032e00393dc818f003440e40ad800e02b2062c00704c1030e0038a3a8183001c52040bf800e29da05ec00714dd02ee0038a62816f001c51640b3800e29a2054c00d0b2502960038a608147001c54a409f800e2a9204ec00714b9026e0038aa28133001c5284097800e2b2a049c007152d023e0038ac4811b001c5674087800e2a7203dc007157101de0038a7c80eb001c5594073800e2ab2038c00714e501be0038a5680bb001c56b4053800e2ada026c0071531012e0038a9e8087001c5274037800e2a3201ac007152500ce0038a5e8037001c55a400d800e003200bc22507c9003eab885ef11a1001e0079655000e005ca4783d32862014a00bc00f00e20ed400d800700e6078c09580d9020200cc01a8023002d00d606c879b008500ce9c28617092e16242bd859112dd005e06882df18a6446c1598bc8801f006c003938500e6078c0078017037e0714b70808f004618740808565270a143417080ff07ea0b7c15980928037001c03980370036008c00796e1038a4e1404c850d05c203fc02e401b806e001c9c2807303c60ed4b2a8071006600d406c876f04a20964011809907a22174025804d00360f02026c101010e0974068822908460a1403b804d239602345d088a3123e01bc143895103260d2a025d55b07b21624025406f9146247c2fe83f512a218f201ac033006e001c9c2807303c602949fe854101b2008c03d403380e259541da8037000e443c6ec836f00a6040401a8074802f001c1cb800f2dc2027ca19400fa70a0c2c286948e800f523c003943129c5001e037808f0066005c6ec80bf221e003c080836f011a001c1da813d080e1542003c29b000e0c2203ac29b0612) (ReplayFast.packedGroup 6 0x42e408b853b0c72201c2ce40038a86015422285bf0ac606dc0dd805f00a25a8c1989545001218342fc830f07d655d424681b92812056426f84ed010e028407f89290fe602a4308849109de069c23a83af000a03dc00180d5000e50dc025897d0099001e023806b00c224cc02e40058bf2056421c8005000e0244060809b123612f44734007a86e059c003808908ce028a060c0fb005e0242043c05f2a8a55d42df83eb0c1a5a8c2a18563037603e418781b7091a11f40dc940902b2137c27680ff125203f405493e50182032409b80cf010e13bc3d280892c5a13743f88097011e04bc26740f9ad46022a016c54300aa16fc1f5957506624f3c2b181b7091a06ec0dc9409005a022e07c80fc805b1114004860d01fe24a405496350c6a13bc15e84751a3e00b408b80f70d1610e400383d7144a022a08bd0c1218a12f485c40518d521b3c00486d08097012c02881172aea11ac6d141179b320144238804a822b16a400a8627027d02e605c819e822710341ff81c5004e072c0898402801f512ca23800e8223153408841138d7e0572087c5a3003a17e418786bf03920fa430880fd286e0c946c281890125041605e8cf280b7126c02d89d7150500161b9800480ef0dcc03b40bd86e602f205ac3730169020e1b9808280af0dcc02b400786e6001a07fc373026502c61b980b0815f0dcc05740fd86e6043a07dc373033503de1b9819881c30dcc0c940dd86e6064206dc37302f9034e1b9888a819f0dcc0b940cb86e605b2064c37302c9007e1b9801e807f0dcc01f40c186e604aa053c373024902361b9811e810f0dcc08c407f86e6045a037c373022501ae1b980c080c70dcc6d0406186e6023202ec373010d014e1b9806e80a30dcc6da404786e60172020c37300a500f61b98c0880730dcc6fe403186e6340a014c0c70bee02a2013c439004d006624784d50a49005e187813a800b04c40c58c6708d60272001cff1007240940c08047035240cc0028003205e010481880171f9200649fb80630966038407d82ff279e06a400b8fc9003200e48128181119a40cc81885970b4e40a403f8398803300e48128181008e40cc8178041206200041c484c101c1005e01c90250302011c0d49031000a000c817829702c600041c49029007a3c045048028800b000c023902f007240940c09031201e3fc4142859b000a3f2400b8001031a565c81481a900d61fa4371902a802f06a47f8803d01fa00e481281812062166c80780410712005a002cff1007240940c09031201e1774020895e800706a48198039204a060481880512052176c023902f006201047f8835b045e0aac3df8001000a3c0440b902b00064cc43f480190b5d01460188039204a014400080610856011c8178fc902e200e4812804127ee06a40319033096614fc40687630f223fc2030c047007240940c092250da50146018804701fa00e4812818120620104028842b01923f22028c06101ed011e0d48039204a249c0288039204a011c0658ff1030240c47e482f7014e40a41da84270719032e143948101f5029e7e48039204a060446680a700a101fe73c83cf02e90146819800100a2010401c9025030240c421a94d901b2018c0188ff10976048a028cfc9000240cc0208039204a06048188ff107120bdc814842701ce40ac25780de808300e48128181206210141568061205100e601c903103a606a4819902f097a0dd4a0480411f9223a422187b5103e202429f890f02e200040188ff1026a140c80b4041807240c4a048633008200540d99493038d01067f881a9206640bc25e8287038a0ffc08e403986ea01040678fc9007240bc2cc85f91fe2233406984bd0886242413387b3202e0aac40c8031267e0bfc9e79028808300e48178ff1008200c411789f906ea0412020c0dd1fe200e48178297201e0104069403981ba17e401c80512052102c03f81a91fe2237c81983850f721d8c9b28031052e0a145a6407f80720dd406d4051807203741ba96d101b500e609083750bf2014448e81a9007201fc08a89bd1fe203eca7e405181ba17e40c796d10de23fc48148287081600e4a7e80cb050900e61ba81a901fe06a481984b700c603747e480392052139c028902682430dd40d4865680730dd42fc891d01ba3fc446680d30ca612dc32b806300a200e481380fb143504562fc88cd06ea17e448e829a81bb0dd42fc80dd119a3fc41b2902503520e2407f811c81bb00047f89025035203748194105835203fe81290330cae130c25e80011a4240ba06ec4172bcd036e2fc891d204a3fc44668b4c81a706a481940cf9f92403c81281051fe103260ce80c8818b1bec49b407388e21954039407780ee11b4237865500b902d605a80bd0caa0e0403d40bd80e211cc68140b58896044a045d4ad06b100d61b981792812052c0458d93017a366403284f9024e03143fa873f03aa016c1b9829f006a033c06f82cb07c6015c65380b5029a053c9968d58819f0dcc09040c5817a36640458d9300ca19bc326847d018a12346ca818501bd031606f81b70116364c03280bd1b3219bc0c287891b2902f605e85d51b0102f61b981ac8117022c1b98d96811718ac09081ad118e3602042c02305dd016e05e837319de11aca048ce9175a339c1b980db19c633bc05e88c719d611c4672957519da11fc29a805b0936)))) (q (q (ReplayFast.packedGroup 5 0x4442a180df000a004c0038415001a33cc6de8dbb0f2a06c401a89811acd0036a7080bd037e0f141c440078026013c06f850701690016003800304ea00142b18015081a58b40a081cb015e1afc070805728ee189c31d4007800600142b181bb002a0e1c011813b01da1174068857b008a4cd40704005804e0332001c00728b606ec0dc81cd000a002430686070a9a09d40c085f9000650240508929001a1034b168081049a02843088627004203dc24a822701fa35dc045400d800e516c0028275014206ec006941101020932006c00504ea001ca2d81cd0012181c3fc854d0302000c034813b00b2003406b8197021e01241588186800f00140c08009001e00fc0038113015d003e00282750142000c34c4007a812052c0028275000600fc03f80272c5a02bc06f8065066214d4007400580460014a0480070a62000c00e86cd061e0cc419b8029003e069404a80db08da11c400880bb016e095c2ea80b2803f00cc0cf80a7011a007c01b802d2cee06f402e403788e2119401e967700c500ce2ea819f007d00b6021846300a500a6a0481590296037c01a8019069e1754014802d008201d401b801b27ca57c4421402d805e02240488af31a4500a6019802f18c9007600e86a50d4e054a00ec0070d8204ec3558005281202b4298800329c24edc00c90eb02d2171c079401981be003c032401181220374238809c801f052c08380350472095c01c807b1afa0312003c563037606e42ae9493000a000ca0480ad000e01a428294e30c7e004c06f94e30da61b2cab7800f07360cfc077828c801f55bc22e803e800f1574081850d2926158c0dd800702060014a0481b70aba000c007956f049a0282007cba7015a194c330866928e2004406f814b006a003c01c81391bf635cc37d85350251004631f9325079a028407f8011020211e41648028800f040c00294090ac606ec2ae94930006171c0098006801f00d4032814b078209fc42f8df2800f02b436986cb2ade0c14408845b2aa2001c11b808d01bd001e056815b042203540a480a5012a118c1e0400580aa153421d84452c365024075810d000e008c0024007a79e0cc40074005ab9a4f8436582bd01964872001d4092d46150c2df85630376000c0288331279e06cc05682ef07d603fc0ca4003810a000c00285bf0a86158c0db848d09be5a8c0e58007081a4f5c24b931a800f143401f80190c4e0282002c4df08720072001c5430ac606dc24681b92d4650240ac84df0b7e1aa4287828707fe0154aba83eb00a2111418783310bf2183400480031252001421c816f09a61844087802d022e50dc0604005a9b603dc86090c5215e) (ReplayFast.packedGroup 4 0x4eac00886ef001e07bc0ef84e88023000400384df0022169c33940118002000ca04811b001a4eac007c0b100d900362168007a812000c00280012756008c00380ad0236003400782032581003e08d800d0baa003a006c7c106a600ec25b84bb083e41ba003c0230002000ca04811b09be4eac06f80ab161a001c2ea80670209001e07484148003538c00e80032812046c008800d0002001401182ef015a001c3e08505012201cc037401d8022003400080032812046c03b80830026013a008c00d0022000200bc0bf012e026404980c3043e023a008c0fd0006502423880bf012e0704061400d8002142c006800f81fa11b407e8471013d003600680032812046c002802305de141c00080ad000d0036285816a800f18fc875855b000e06d42a585891371001e3188419083e1bf2000c0070ab607940e694090296001400180df0002008cb1680690d96005c177813d0d5600bc6b3835719e5000600180072812046c0a5810b03ca03a400040078ac6150c29884ed000a000ca048111000e14142858013001e03a4006400fa812046c027814b01ca037c4c093b7061e042420a824f001e00c4680807119ba055464c400f8caa0a3c6fd8d0d1ae5003603280df2812052c01a80191e4a0c3c12b959f0df600e2003c0032812046c0a580e50ac6)) (q (ReplayFast.packedGroup 3 0x153409d80050ff25024b0d80f101a6046ca2d81bb03720564003860d087650fc3688911289601e4295845d0736002408694f88013194c27682d702c22c5402d80e308e6141467b40078276081406386d1022a0282002c00908890006011800700060004a04811b0aba14c426f93ab000a00340a5803501be04440328011001e04ec7928018802301c400d82e70589003e027800f02ae0c3c29880111fc22c340738fd7028a01f2008c0d502865894a2a8024801f3f8c06c80d520e50036000800d00064eac00780fd28120044046847108da231c04f401181fa11c400b400f801a000400385650372000ca04811b09be) (q (ReplayFast.packedGroup 2 0x6dc070892928ee189c2b480f501020c32002c13b00021fe42a6961b0006502408d80050016517c09d860d04920c440f48115005619aa002c00128b606ec2a6961b0006001436992f3002a0bc405c845c800b04ec000945b036e1fe42a680550006518400280070d56511c9e881152ab5001e001800100aa) (ReplayFast.packedGroup 1 0x42a680050ff250240018013085d0016002800128b6586c0019409002a1afc00381830c4e0382003c33d0d7e183430380150372)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33834 : (runProg 6 (evenMask 217) (s33834,get4 s33834 0) p33834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h40 h76 h84 h86 h88 h104 h106 h112 h116 h126
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R (R Z6764 u68 68) u83 83),(R u1 Z3 1)⟩,⟨Z935,Z4630,(R Z7292 u82 82),Z935⟩,⟨(R u40 Z1925 40),Z5163,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2776,(R Z5818 u106 106),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z238 65),Z4020,(R (R Z6905 u82 82) u92 92),(R u65 Z238 65)⟩,⟨Z1285,Z4827,(R Z7639 u92 92),Z1285⟩,⟨Z2090,(R Z5394 u86 86),Z2090,Z2090⟩,⟨(R u127 Z3057 127),Z6062,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z463,(R Z4260 u86 86),(R Z7040 u82 82),Z463⟩,⟨Z1479,(R (R Z4944 u76 76) u86 86),Z7842,Z1479⟩,⟨Z2262,Z5554,Z2262,Z2262⟩,⟨Z3319,(R Z6270 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z704,(R Z4444 u106 106),Z7158,Z704⟩,⟨Z1735,(R Z5048 u76 76),Z1735,Z1735⟩,⟨(R u113 Z2530 113),Z5708,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,Z6579,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R Z6817 u68 68),(R u65 Z28 65)⟩,⟨Z1081,Z4700,(R Z7361 u83 83),Z1081⟩,⟨Z1941,(R Z5316 u86 86),Z1941,Z1941⟩,⟨(R u127 Z2847 127),Z5860,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,(R Z4072 u76 76),Z6936,Z284⟩,⟨Z1301,Z4859,(R Z7665 u92 92),Z1301⟩,⟨Z2139,(R Z5436 u106 106),Z2139,Z2139⟩,⟨Z3124,Z6110,Z3124,Z3124⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4290 u86 86),Z7069,(R (R Z511 u76 76) u106 106)⟩,⟨Z1514,(R Z4973 u76 76),Z1514,Z1514⟩,⟨Z2329,Z5589,Z2329,Z2329⟩,⟨Z3380,Z6326,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z726 15),Z4490,(R (R Z7190 u82 82) u92 92),(R u15 Z726 15)⟩,⟨Z1796,Z5091,Z1796,Z1796⟩,⟨(R u49 Z2551 49),Z5729,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3614,Z6666,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R Z6837 u68 68),(R u1 Z45 1)⟩,⟨(R Z1151 u24 24),(R Z4748 u76 76),Z7434,(R Z1151 u24 24)⟩,⟨(R Z1974 u104 104),(R Z5346 u86 86),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2943 113),(R Z5959 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4112 u76 76),(R Z6978 u92 92),(R u79 Z331 79)⟩,⟨(R (R Z1340 u82 82) u92 92),Z4880,Z7706,(R (R Z1340 u82 82) u92 92)⟩,⟨Z2155,(R Z5488 u106 106),Z2155,Z2155⟩,⟨(R u126 Z3213 126),Z6162,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z582,Z4334,Z7106,Z582⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5002 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u112 Z2376 112),Z5622,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3451,(R Z6455 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z748 79),Z4544,(R (R Z7228 u82 82) u92 92),(R u79 Z748 79)⟩,⟨Z1827,Z5121,Z1827,Z1827⟩,⟨(R u116 (R u84 Z2680 84) 116),Z5759,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3647,(R (R Z6714 u68 68) u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3988 u86 86),(R Z6876 u68 68),(R Z165 u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4791 u86 86),(R Z7570 u92 92),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 Z2031 40),(R Z5370 u86 86),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u126 Z2998 126),(R Z6011 u68 68),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4154,Z7007,(R u1 Z414 1)⟩,⟨Z1400,(R Z4909 u76 76),Z7758,Z1400⟩,⟨Z2235,Z5530,Z2235,Z2235⟩,⟨(R u63 Z3240 63),(R Z6214 u82 82),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4388,Z7126,(R u79 Z659 79)⟩,⟨(R (R Z1655 u92 92) u128 128),(R (R Z5022 u76 76) u106 106),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z5658,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3495,Z6531,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z792 79),Z4590,(R Z7252 u82 82),(R u79 Z792 79)⟩,⟨Z1896,Z5142,Z1896,Z1896⟩,⟨(R u49 Z2718 49),(R Z5789 u106 106),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3701,(R Z6742 u68 68),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R (R Z6773 u68 68) u83 83),(R u1 Z9 1)⟩,⟨(R Z941 u20 20),Z4644,(R Z7297 u83 83),(R Z941 u20 20)⟩,⟨Z1929,Z5169,Z1929,Z1929⟩,⟨(R u126 Z2790 126),Z5825,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨Z261,Z4028,(R Z6909 u82 82),Z261⟩,⟨Z1289,Z4836,(R Z7644 u92 92),Z1289⟩,⟨Z2108,(R (R Z5400 u86 86) u106 106),Z2108,Z2108⟩,⟨Z3068,Z6071,Z3068,Z3068⟩⟩,⟨⟨Z475,(R Z4266 u86 86),(R Z7044 u82 82),Z475⟩,⟨Z1496,(R (R Z4950 u76 76) u86 86),Z1496,Z1496⟩,⟨Z2276,Z5560,Z2276,Z2276⟩,⟨Z3325,(R Z6287 u83 83),Z3325,Z3325⟩⟩,⟨⟨Z711,Z4458,Z7163,Z711⟩,⟨Z1751,(R Z5075 u86 86),Z1751,Z1751⟩,⟨(R u113 Z2534 113),Z5712,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3561,Z6599,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R (R Z6821 u68 68) u92 92),(R u65 Z32 65)⟩,⟨Z1085,Z4724,Z7412,Z1085⟩,⟨Z1956,(R Z5328 u86 86),Z1956,Z1956⟩,⟨Z2855,Z5883,Z2855,Z2855⟩⟩,⟨⟨Z295,(R Z4080 u76 76),Z6941,Z295⟩,⟨Z1305,Z4863,(R Z7677 u92 92),Z1305⟩,⟨Z2143,Z5456,Z2143,Z2143⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6126,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4304 u86 86),Z7073,(R u15 Z531 15)⟩,⟨Z1527,(R Z4980 u76 76),Z1527,Z1527⟩,⟨(R Z2343 u111 111),Z5598,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3395,Z6346,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),Z4514,(R Z7196 u82 82),(R u15 Z731 15)⟩,⟨Z1808,Z5102,Z1808,Z1808⟩,⟨(R u113 Z2572 113),(R Z5735 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3618,Z6674,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R Z6842 u68 68),(R u1 Z89 1)⟩,⟨(R u88 Z1159 88),Z4757,Z7444,(R u88 Z1159 88)⟩,⟨(R u40 Z1978 40),(R Z5353 u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2953 113),(R Z5970 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4130,Z6984,(R u79 Z341 79)⟩,⟨Z1349,(R Z4886 u106 106),Z7725,Z1349⟩,⟨Z2189,Z5506,Z2189,Z2189⟩,⟨(R u126 Z3223 126),(R (R Z6170 u82 82) u83 83),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z588,(R Z4342 u106 106),(R Z7110 u92 92),Z588⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5006 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2383,(R Z5632 u106 106),Z2383,Z2383⟩,⟨Z3456,(R Z6478 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z754 79),Z4556,(R (R Z7234 u82 82) u92 92),(R u79 Z754 79)⟩,⟨(R u40 Z1836 40),Z5128,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u116 (R u84 Z2686 84) 116),Z5765,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3661,(R (R Z6719 u68 68) u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3996,Z6886,(R u1 Z195 1)⟩,⟨Z1248,(R Z4797 u86 86),Z7587,Z1248⟩,⟨(R u40 Z2037 40),(R (R Z5375 u86 86) u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u126 Z3009 126),(R Z6026 u68 68),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4164 u106 106),Z7012,(R u1 Z426 1)⟩,⟨Z1407,(R Z4913 u76 76),Z7764,Z1407⟩,⟨(R Z2240 u111 111),(R Z5535 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3253 127),(R Z6227 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z685,Z4404,Z7131,Z685⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5027 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2510 49),Z5667,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3503,Z6539,Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4598,(R Z7260 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1901,Z5148,Z1901,Z1901⟩,⟨(R u113 Z2732 113),Z5794,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3708,(R Z6747 u68 68),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z6782 u68 68),(R u65 Z20 65)⟩,⟨Z1044,(R Z4662 u106 106),(R Z7331 u83 83),Z1044⟩,⟨Z1933,Z5178,Z1933,Z1933⟩,⟨Z2806,(R Z5838 u106 106),Z2806,Z2806⟩⟩,⟨⟨Z267,Z4040,(R Z6916 u82 82),Z267⟩,⟨Z1293,Z4849,(R Z7650 u92 92),Z1293⟩,⟨Z2128,(R Z5409 u86 86),Z2128,Z2128⟩,⟨(R Z3095 u52 52),Z6083,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z485,(R Z4276 u86 86),(R Z7051 u82 82),Z485⟩,⟨Z1501,(R Z4957 u76 76),Z1501,Z1501⟩,⟨Z2300,(R Z5569 u106 106),Z2300,Z2300⟩,⟨Z3352,Z6299,Z3352,Z3352⟩⟩,⟨⟨Z716,Z4474,Z7169,Z716⟩,⟨(R Z1762 u106 106),(R Z5079 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2538 113),(R Z5718 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3585,Z6615,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,(R (R Z6827 u68 68) u92 92),(R u1 Z37 1)⟩,⟨Z1095,(R Z4738 u76 76),Z7422,Z1095⟩,⟨Z1960,(R (R Z5333 u86 86) u106 106),Z1960,Z1960⟩,⟨(R u116 (R u88 Z2892 88) 116),Z5915,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4088 u76 76),Z6960,(R Z299 u86 86)⟩,⟨Z1320,(R Z4869 u106 106),(R Z7684 u92 92),Z1320⟩,⟨Z2147,Z5465,Z2147,Z2147⟩,⟨(R u127 Z3164 127),Z6134,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4316,Z7081,(R u79 Z557 79)⟩,⟨(R u126 Z1533 126),(R (R Z4984 u76 76) u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2348,Z5602,Z2348,Z2348⟩,⟨Z3418,Z6410,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z737 15),Z4522,(R (R Z7215 u82 82) u92 92),(R u15 Z737 15)⟩,⟨Z1815,(R Z5108 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2609 49),Z5744,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3633,Z6686,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R Z6847 u68 68),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4761 u106 106),Z7452,(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2015,(R Z5360 u86 86),Z2015,Z2015⟩,⟨Z2961,(R Z5990 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z353,Z4138,Z6990,Z353⟩,⟨Z1383,Z4892,Z7740,Z1383⟩,⟨Z2214,(R Z5514 u106 106),Z2214,Z2214⟩,⟨(R (R u126 Z3227 126) u128 128),(R Z6190 u82 82),(R (R u126 Z3227 126) u128 128),(R (R u126 Z3227 126) u128 128)⟩⟩,⟨⟨(R u15 Z622 15),Z4360,(R Z7116 u92 92),(R u15 Z622 15)⟩,⟨Z1606,(R Z5012 u76 76),Z1606,Z1606⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5640,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3463,Z6494,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z760 15),(R Z4564 u106 106),(R Z7239 u82 82),(R u15 Z760 15)⟩,⟨(R u116 Z1852 116),Z5132,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z5771 u106 106),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3670,(R Z6727 u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4004,Z6895,(R u1 Z213 1)⟩,⟨Z1260,Z4816,Z7618,Z1260⟩,⟨(R u40 Z2046 40),(R Z5380 u86 86),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z3025 63),(R Z6034 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4178,Z7023,(R u65 Z441 65)⟩,⟨Z1447,(R Z4918 u76 76),Z7771,Z1447⟩,⟨Z2245,Z5540,Z2245,Z2245⟩,⟨(R u127 Z3259 127),(R Z6235 u83 83),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z691,Z4416,Z7136,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5033 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),Z5677,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3521,Z6551,Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4610,(R Z7271 u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,Z5152,Z1912,Z1912⟩,⟨(R u113 Z2743 113),(R Z5800 u106 106),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,(R (R (R Z6752 u68 68) u82 82) u92 92),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R Z6807 u68 68),(R u65 Z24 65)⟩,⟨(R Z1071 u86 86),Z4674,(R (R Z7341 u83 83) u92 92),(R Z1071 u86 86)⟩,⟨(R u40 Z1937 40),Z5185,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z2834 127),(R Z5845 u106 106),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z272,(R (R Z4058 u76 76) u86 86),(R Z6930 u83 83),Z272⟩,⟨Z1297,Z4853,(R Z7656 u92 92),Z1297⟩,⟨(R Z2134 u106 106),Z5422,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3100,Z6098,Z3100,Z3100⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4282 u86 86),(R Z7058 u83 83),(R (R Z507 u76 76) u106 106)⟩,⟨Z1506,(R Z4969 u76 76),Z1506,Z1506⟩,⟨Z2319,Z5575,Z2319,Z2319⟩,⟨Z3372,Z6307,Z3372,Z3372⟩⟩,⟨⟨Z720,Z4482,(R (R Z7177 u82 82) u83 83),Z720⟩,⟨Z1786,(R Z5083 u86 86),Z1786,Z1786⟩,⟨(R u49 Z2547 49),Z5723,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3594,Z6654,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R Z6831 u68 68),(R u1 Z41 1)⟩,⟨(R Z1102 u24 24),(R Z4743 u76 76),(R Z7429 u92 92),(R Z1102 u24 24)⟩,⟨Z1970,(R Z5341 u86 86),Z1970,Z1970⟩,⟨(R u49 Z2921 49),Z5951,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4096 u76 76) u106 106),(R Z6972 u92 92),(R u15 Z314 15)⟩,⟨(R (R Z1335 u82 82) u92 92),Z4874,Z7692,(R (R Z1335 u82 82) u92 92)⟩,⟨Z2151,(R Z5474 u106 106),Z2151,Z2151⟩,⟨(R u126 Z3209 126),Z6147,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z573,Z4324,Z7098,Z573⟩,⟨(R u126 Z1542 126),(R Z4991 u76 76),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2366,Z5608,Z2366,Z2366⟩,⟨Z3434,Z6442,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z743 79),Z4530,(R Z7222 u82 82),(R u79 Z743 79)⟩,⟨Z1820,Z5116,Z1820,Z1820⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z5754 u106 106),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3641,Z6698,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z156,Z3978,(R Z6858 u68 68),Z156⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4766,Z7460,(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5365 u86 86),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2989,(R Z5999 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u88 Z382 88),Z4146,Z6996,(R u88 Z382 88)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z4905 u76 76) u86 86),Z7747,(R (R Z1392 u83 83) u92 92)⟩,⟨Z2223,Z5521,Z2223,Z2223⟩,⟨(R u63 Z3234 63),(R Z6202 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4376,Z7120,(R u79 Z648 79)⟩,⟨Z1629,(R Z5016 u76 76),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5654,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3488,Z6514,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z766 15),Z4578,(R Z7247 u82 82),(R u15 Z766 15)⟩,⟨Z1873,Z5138,Z1873,Z1873⟩,⟨Z2700,Z5777,Z2700,Z2700⟩,⟨Z3692,(R (R Z6736 u68 68) u92 92),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4012,Z6900,(R u65 Z227 65)⟩,⟨Z1273,Z4820,Z7632,Z1273⟩,⟨(R u40 Z2053 40),(R Z5385 u86 86),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3049 127),Z6050,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4254 u86 86),Z7032,(R u65 Z450 65)⟩,⟨Z1468,(R (R Z4940 u76 76) u86 86),Z7835,Z1468⟩,⟨Z2252,Z5546,Z2252,Z2252⟩,⟨(R u63 Z3271 63),(R Z6254 u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,Z4428,Z7146,Z695⟩,⟨Z1726,(R (R Z5039 u76 76) u106 106),Z1726,Z1726⟩,⟨(R u113 Z2526 113),(R Z5690 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,Z6563,Z3536,Z3536⟩⟩,⟨⟨(R Z887 u20 20),(R Z4622 u106 106),(R Z7283 u82 82),(R Z887 u20 20)⟩,⟨Z1920,(R Z5158 u106 106),Z1920,Z1920⟩,⟨Z2753,Z5808,Z2753,Z2753⟩,⟨Z3726,(R (R Z6758 u68 68) u82 82),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R (R (R Z6767 u68 68) u83 83) u92 92),(R u1 Z4 1)⟩,⟨Z937,Z4632,(R Z7294 u83 83),Z937⟩,⟨(R u40 Z1926 40),(R Z5165 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R Z2778 u62 62),(R Z5820 u106 106),(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4022 u106 106),(R Z6906 u82 82),(R u65 Z239 65)⟩,⟨Z1286,(R Z4831 u106 106),(R Z7641 u92 92),Z1286⟩,⟨Z2104,(R Z5395 u86 86),Z2104,Z2104⟩,⟨(R u127 Z3061 127),Z6063,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z466,(R Z4262 u86 86),(R (R Z7041 u82 82) u92 92),Z466⟩,⟨Z1480,(R (R (R Z4945 u76 76) u86 86) u106 106),Z7845,Z1480⟩,⟨(R Z2264 u48 48),Z5556,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3320,(R Z6274 u83 83),Z3320,Z3320⟩⟩,⟨⟨Z705,Z4448,Z7159,Z705⟩,⟨Z1736,(R Z5049 u76 76),Z1736,Z1736⟩,⟨(R u113 Z2531 113),Z5709,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3557,Z6587,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R (R Z6818 u68 68) u92 92),(R u65 Z29 65)⟩,⟨Z1082,Z4702,(R Z7387 u83 83),Z1082⟩,⟨Z1942,(R (R Z5320 u86 86) u106 106),Z1942,Z1942⟩,⟨(R u127 Z2849 127),Z5866,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z286,(R Z4074 u76 76),Z6937,Z286⟩,⟨Z1302,Z4860,(R Z7673 u92 92),Z1302⟩,⟨Z2140,Z5443,Z2140,Z2140⟩,⟨(R u63 Z3140 63),Z6118,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,(R Z4294 u86 86),(R Z7070 u92 92),Z512⟩,⟨Z1517,(R Z4976 u76 76),Z1517,Z1517⟩,⟨Z2330,(R Z5591 u106 106),Z2330,Z2330⟩,⟨Z3392,Z6330,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z727 15),Z4494,(R Z7191 u82 82),(R u15 Z727 15)⟩,⟨Z1797,Z5092,Z1797,Z1797⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5730,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3615,Z6667,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z6838 u68 68),(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),(R Z4749 u76 76),Z7439,(R Z1153 u24 24)⟩,⟨Z1975,(R Z5349 u86 86),Z1975,Z1975⟩,⟨(R u113 Z2946 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4114 u76 76),(R Z6980 u92 92),(R u79 Z334 79)⟩,⟨Z1341,Z4881,Z7710,Z1341⟩,⟨Z2156,(R Z5489 u106 106),Z2156,Z2156⟩,⟨(R u126 Z3220 126),Z6163,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z585,Z4336,(R Z7107 u92 92),Z585⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5003 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5623,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3452,(R Z6462 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z749 79),Z4546,(R (R Z7229 u82 82) u92 92),(R u79 Z749 79)⟩,⟨(R u40 Z1829 40),Z5124,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z5761 u106 106),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3649,(R (R Z6715 u68 68) u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3990,(R Z6877 u68 68),(R Z166 u20 20)⟩,⟨Z1235,(R (R Z4792 u86 86) u106 106),(R Z7573 u92 92),Z1235⟩,⟨(R u40 Z2033 40),(R Z5371 u86 86),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u126 Z3002 126),(R Z6015 u68 68),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u1 Z415 1),Z4156,Z7008,(R u1 Z415 1)⟩,⟨Z1401,(R Z4910 u76 76),Z7759,Z1401⟩,⟨(R Z2236 u111 111),Z5532,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3242 63),(R Z6218 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4390,Z7127,(R u79 Z660 79)⟩,⟨Z1659,(R Z5023 u76 76),Z1659,Z1659⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),Z5660,(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,⟨Z3496,Z6534,Z3496,Z3496⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4592,(R Z7253 u82 82),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1897,Z5143,Z1897,Z1897⟩,⟨(R u49 Z2719 49),Z5790,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3703,(R Z6743 u68 68),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3747,(R (R Z6778 u68 68) u83 83),(R u1 Z12 1)⟩,⟨Z1023,(R Z4650 u106 106),(R Z7298 u83 83),Z1023⟩,⟨Z1930,Z5170,Z1930,Z1930⟩,⟨(R u126 Z2793 126),Z5826,(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨Z262,Z4030,(R Z6911 u82 82),Z262⟩,⟨Z1290,Z4839,(R Z7646 u92 92),Z1290⟩,⟨Z2109,(R (R Z5401 u86 86) u106 106),Z2109,Z2109⟩,⟨Z3071,Z6078,Z3071,Z3071⟩⟩,⟨⟨Z478,(R Z4268 u86 86),(R Z7047 u82 82),Z478⟩,⟨Z1497,(R Z4952 u76 76),Z1497,Z1497⟩,⟨(R u112 Z2285 112),Z5563,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3326,(R Z6290 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z712,Z4460,Z7165,Z712⟩,⟨(R Z1759 u106 106),(R Z5076 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2535 113),Z5714,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3572,Z6607,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R (R Z6823 u68 68) u92 92),(R u65 Z34 65)⟩,⟨Z1086,(R Z4733 u76 76),Z7413,Z1086⟩,⟨Z1957,(R Z5329 u86 86),Z1957,Z1957⟩,⟨Z2859,(R Z5887 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R Z296 u86 86),(R Z4082 u76 76),Z6944,(R Z296 u86 86)⟩,⟨Z1306,Z4865,(R Z7680 u92 92),Z1306⟩,⟨Z2144,(R Z5457 u106 106),Z2144,Z2144⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6127,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4306 u86 86),Z7074,(R u79 Z550 79)⟩,⟨Z1529,(R Z4981 u76 76),Z1529,Z1529⟩,⟨(R Z2344 u111 111),Z5599,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3397,Z6347,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z732 15),Z4516,(R Z7197 u82 82),(R u15 Z732 15)⟩,⟨Z1812,Z5103,Z1812,Z1812⟩,⟨(R u113 Z2573 113),(R Z5736 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3619,Z6675,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R Z6843 u68 68),(R u1 Z91 1)⟩,⟨Z1171,Z4758,Z7447,Z1171⟩,⟨(R u40 Z1981 40),(R Z5354 u86 86),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2955 113),(R Z5978 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4132,Z6986,(R u79 Z343 79)⟩,⟨Z1355,(R Z4887 u106 106),Z7726,Z1355⟩,⟨Z2191,Z5509,Z2191,Z2191⟩,⟨(R (R u126 Z3224 126) u128 128),(R Z6174 u82 82),(R (R u126 Z3224 126) u128 128),(R (R u126 Z3224 126) u128 128)⟩⟩,⟨⟨Z590,(R Z4344 u106 106),(R Z7112 u92 92),Z590⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5007 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u126 Z2384 126),(R Z5633 u106 106),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,(R Z6486 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4558,(R (R Z7236 u82 82) u92 92),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1842 u52 52),Z5129,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R u84 Z2688 84) 116),Z5766,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3663,(R Z6720 u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3998,(R Z6889 u92 92),(R u1 Z199 1)⟩,⟨Z1256,(R Z4806 u106 106),Z7596,Z1256⟩,⟨(R u40 Z2040 40),(R Z5376 u86 86),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3015 u106 106),(R Z6027 u68 68),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,Z7014,(R u65 Z434 65)⟩,⟨Z1410,(R (R Z4914 u76 76) u106 106),Z7765,Z1410⟩,⟨(R Z2241 u111 111),Z5536,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3254 127),(R Z6230 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,Z4410,Z7132,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5029 u76 76) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),Z5669,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3505,Z6546,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4600,(R Z7263 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1905,Z5149,Z1905,Z1905⟩,⟨(R u113 Z2733 113),(R Z5796 u106 106),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3710,(R (R (R Z6748 u68 68) u82 82) u83 83),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R Z6783 u68 68),(R u65 Z21 65)⟩,⟨Z1048,(R Z4664 u106 106),(R (R Z7332 u83 83) u92 92),Z1048⟩,⟨Z1934,Z5180,Z1934,Z1934⟩,⟨(R u63 Z2814 63),(R Z5840 u106 106),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z269,Z4042,(R Z6917 u83 83),Z269⟩,⟨Z1294,Z4850,(R Z7651 u92 92),Z1294⟩,⟨(R Z2130 u106 106),(R Z5410 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3096 u52 52),Z6087,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z491,(R Z4278 u86 86),(R Z7052 u82 82),Z491⟩,⟨Z1502,(R (R Z4959 u76 76) u106 106),Z1502,Z1502⟩,⟨Z2314,(R Z5570 u106 106),Z2314,Z2314⟩,⟨Z3353,(R Z6302 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z717,Z4476,Z7172,Z717⟩,⟨(R Z1763 u106 106),(R Z5080 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2540 113),Z5719,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3589,Z6622,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3849,(R (R Z6828 u68 68) u92 92),(R u1 Z38 1)⟩,⟨Z1096,(R Z4740 u76 76),(R Z7423 u92 92),Z1096⟩,⟨Z1967,(R Z5337 u86 86),Z1967,Z1967⟩,⟨(R u116 (R u88 Z2898 88) 116),Z5931,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨Z300,(R Z4090 u76 76),Z6969,Z300⟩,⟨Z1321,Z4870,(R Z7687 u92 92),Z1321⟩,⟨Z2148,(R Z5466 u106 106),Z2148,Z2148⟩,⟨(R u127 Z3165 127),Z6138,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4318,(R Z7095 u92 92),(R Z562 u76 76)⟩,⟨(R u126 Z1536 126),(R Z4986 u76 76),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2353,Z5603,Z2353,Z2353⟩,⟨Z3420,Z6411,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z739 15),Z4524,(R Z7216 u82 82),(R u15 Z739 15)⟩,⟨Z1817,Z5109,Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z5745,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3635,Z6687,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3895,(R Z6850 u68 68),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4762,Z7455,(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2016,(R Z5361 u86 86),Z2016,Z2016⟩,⟨Z2965,(R Z5991 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u40 Z360 40),Z4140,Z6991,(R u40 Z360 40)⟩,⟨(R (R Z1388 u83 83) u92 92),Z4895,Z7742,(R (R Z1388 u83 83) u92 92)⟩,⟨Z2217,Z5515,Z2217,Z2217⟩,⟨(R (R u126 Z3229 126) u128 128),(R Z6194 u82 82),(R (R u126 Z3229 126) u128 128),(R (R u126 Z3229 126) u128 128)⟩⟩,⟨⟨(R u15 Z630 15),Z4362,(R Z7117 u92 92),(R u15 Z630 15)⟩,⟨Z1625,(R Z5013 u76 76),Z1625,Z1625⟩,⟨(R u126 Z2394 126),Z5645,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3464,Z6495,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z761 15),Z4568,(R Z7240 u82 82),(R u15 Z761 15)⟩,⟨(R u116 Z1858 116),Z5133,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z5772 u106 106),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3689,(R Z6729 u68 68),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4006,Z6896,(R u65 Z221 65)⟩,⟨Z1262,Z4817,Z7622,Z1262⟩,⟨(R u40 Z2049 40),(R Z5382 u86 86),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3031 63),(R Z6035 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4180,Z7026,(R u65 Z446 65)⟩,⟨Z1452,(R Z4919 u76 76),Z7774,Z1452⟩,⟨Z2246,Z5542,Z2246,Z2246⟩,⟨(R u127 Z3261 127),(R Z6242 u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z692,Z4422,Z7139,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5034 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),Z5678,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3527,Z6554,Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4612,(R Z7278 u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,Z5154,Z1913,Z1913⟩,⟨(R u113 Z2744 113),Z5802,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3722,(R (R Z6753 u68 68) u82 82),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R Z6808 u68 68),(R u65 Z25 65)⟩,⟨(R Z1072 u86 86),Z4676,(R Z7343 u83 83),(R Z1072 u86 86)⟩,⟨(R u40 Z1938 40),Z5190,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z2837 127),(R Z5850 u106 106),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z273,(R Z4062 u76 76),Z6933,Z273⟩,⟨Z1298,Z4854,(R Z7658 u92 92),Z1298⟩,⟨Z2135,(R Z5424 u106 106),Z2135,Z2135⟩,⟨(R u116 Z3105 116),Z6099,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4284 u86 86),(R Z7062 u83 83),(R (R Z508 u76 76) u106 106)⟩,⟨Z1508,(R Z4970 u76 76),Z1508,Z1508⟩,⟨Z2326,Z5579,Z2326,Z2326⟩,⟨Z3373,Z6310,Z3373,Z3373⟩⟩,⟨⟨Z721,Z4484,(R (R Z7179 u82 82) u83 83),Z721⟩,⟨Z1787,(R Z5085 u86 86),Z1787,Z1787⟩,⟨(R u49 Z2548 49),(R Z5725 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3595,Z6655,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R Z6833 u68 68),(R u1 Z42 1)⟩,⟨Z1129,(R (R Z4744 u76 76) u106 106),(R Z7430 u92 92),Z1129⟩,⟨(R Z1971 u104 104),(R Z5343 u86 86),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2927 49),(R Z5954 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4098 u76 76),(R Z6974 u92 92),(R u15 Z317 15)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4876 u106 106),Z7695,(R (R Z1336 u82 82) u92 92)⟩,⟨Z2152,Z5478,Z2152,Z2152⟩,⟨(R u126 Z3210 126),Z6150,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z579,Z4326,Z7101,Z579⟩,⟨(R u126 Z1545 126),(R Z4993 u76 76),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2369 u48 48) u62 62),Z5612,(R (R Z2369 u48 48) u62 62),(R (R Z2369 u48 48) u62 62)⟩,⟨Z3436,Z6446,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z744 79),Z4532,(R Z7225 u82 82),(R u79 Z744 79)⟩,⟨Z1822,Z5117,Z1822,Z1822⟩,⟨(R u113 Z2632 113),Z5755,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3642,Z6699,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z159,Z3979,(R Z6869 u68 68),Z159⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4788 u86 86),Z7464,(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5366 u86 86) u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2990 u62 62),(R Z6006 u68 68),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u88 Z393 88),Z4148,Z6997,(R u88 Z393 88)⟩,⟨Z1395,(R Z4906 u76 76),Z7754,Z1395⟩,⟨Z2224,Z5522,Z2224,Z2224⟩,⟨(R u63 Z3235 63),(R Z6203 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4378,Z7122,(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),(R Z5018 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u112 Z2493 112),Z5655,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3489,Z6518,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z786 79),Z4580,(R Z7248 u82 82),(R u79 Z786 79)⟩,⟨Z1892,Z5139,Z1892,Z1892⟩,⟨(R u49 Z2706 49),Z5780,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3696,(R Z6737 u68 68),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4014,(R (R Z6901 u82 82) u83 83),(R u65 Z232 65)⟩,⟨Z1274,Z4821,(R Z7633 u92 92),Z1274⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z5387 u86 86),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u127 Z3050 127),(R Z6054 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4256 u86 86),Z7033,(R u65 Z452 65)⟩,⟨Z1470,(R (R Z4941 u76 76) u86 86),Z7836,Z1470⟩,⟨Z2256,Z5548,Z2256,Z2256⟩,⟨(R u63 Z3273 63),(R Z6255 u83 83),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z696,Z4432,Z7147,Z696⟩,⟨Z1727,(R (R Z5040 u76 76) u106 106),Z1727,Z1727⟩,⟨(R u113 Z2527 113),Z5693,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3538,Z6566,Z3538,Z3538⟩⟩,⟨⟨(R Z888 u20 20),(R Z4624 u106 106),(R Z7285 u82 82),(R Z888 u20 20)⟩,⟨Z1922,Z5159,Z1922,Z1922⟩,⟨Z2766,Z5809,Z2766,Z2766⟩,⟨Z3729,(R (R Z6759 u68 68) u82 82),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R (R Z6769 u68 68) u83 83),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),Z4640,(R (R Z7295 u83 83) u92 92),(R Z938 u20 20)⟩,⟨(R u40 Z1927 40),Z5166,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u126 Z2781 126),(R Z5821 u106 106),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨Z244,(R Z4024 u106 106),(R Z6907 u82 82),Z244⟩,⟨Z1287,Z4832,(R Z7642 u92 92),Z1287⟩,⟨Z2105,(R (R Z5397 u86 86) u106 106),Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z6066,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,(R Z4263 u86 86),(R Z7042 u82 82),Z471⟩,⟨Z1482,(R (R Z4947 u76 76) u86 86),Z7848,Z1482⟩,⟨(R u112 Z2273 112),Z5557,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3321,(R Z6278 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z706,Z4450,Z7161,Z706⟩,⟨Z1737,(R Z5054 u76 76),Z1737,Z1737⟩,⟨(R u113 Z2532 113),(R Z5710 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3559,Z6594,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R (R Z6819 u68 68) u92 92),(R u65 Z30 65)⟩,⟨Z1083,Z4704,(R Z7391 u83 83),Z1083⟩,⟨Z1943,(R Z5324 u86 86),Z1943,Z1943⟩,⟨(R u127 Z2850 127),(R Z5875 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z288,(R Z4076 u76 76),Z6938,Z288⟩,⟨Z1303,(R Z4861 u106 106),(R Z7674 u92 92),Z1303⟩,⟨Z2141,Z5454,Z2141,Z2141⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6121 u92 92),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4296 u86 86),Z7071,(R u15 Z518 15)⟩,⟨(R Z1522 u62 62),(R Z4977 u76 76),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨Z2338,Z5595,Z2338,Z2338⟩,⟨Z3393,Z6334,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z728 15),Z4504,(R Z7192 u82 82),(R u15 Z728 15)⟩,⟨Z1798,Z5093,Z1798,Z1798⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z5732 u106 106),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3616,Z6670,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z6839 u68 68),(R u65 Z68 65)⟩,⟨(R Z1154 u24 24),(R Z4752 u86 86),Z7442,(R Z1154 u24 24)⟩,⟨(R Z1976 u104 104),(R Z5350 u86 86),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z5963 u68 68) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4116 u76 76),(R Z6981 u92 92),(R u79 Z335 79)⟩,⟨Z1343,(R Z4883 u106 106),Z7718,Z1343⟩,⟨Z2158,(R Z5491 u106 106),Z2158,Z2158⟩,⟨(R u126 Z3221 126),Z6166,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z586,Z4338,(R Z7108 u92 92),Z586⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5004 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u112 Z2378 112),Z5627,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3454,(R Z6470 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z751 79),Z4548,(R (R Z7230 u82 82) u92 92),(R u79 Z751 79)⟩,⟨(R u40 Z1831 40),Z5125,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 (R u84 Z2683 84) 116),Z5762,(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3651,(R Z6716 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3992,(R Z6880 u68 68),(R Z167 u20 20)⟩,⟨Z1236,(R Z4794 u86 86),(R Z7576 u92 92),Z1236⟩,⟨(R u40 Z2034 40),(R Z5373 u86 86),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u126 Z3004 126),(R Z6022 u68 68),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u1 Z420 1),Z4158,Z7010,(R u1 Z420 1)⟩,⟨Z1404,(R Z4911 u76 76),Z7761,Z1404⟩,⟨(R Z2237 u111 111),Z5533,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3244 63),(R Z6219 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z669,Z4392,Z7128,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5024 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z5661,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,⟨Z3498,Z6535,Z3498,Z3498⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4594 u106 106),(R Z7255 u82 82),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1899,Z5145,Z1899,Z1899⟩,⟨(R u113 Z2727 113),Z5791,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3704,(R Z6744 u68 68),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3749,(R Z6780 u68 68),(R u1 Z18 1)⟩,⟨Z1025,(R Z4652 u106 106),(R Z7305 u83 83),Z1025⟩,⟨Z1931,(R Z5175 u106 106),Z1931,Z1931⟩,⟨(R u126 Z2796 126),Z5830,(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨Z263,Z4032,(R Z6912 u82 82),Z263⟩,⟨Z1291,Z4840,(R Z7647 u92 92),Z1291⟩,⟨Z2121,(R Z5403 u86 86),Z2121,Z2121⟩,⟨(R Z3092 u52 52),Z6079,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z483,(R Z4270 u86 86),(R Z7048 u82 82),Z483⟩,⟨Z1499,(R Z4955 u76 76),Z1499,Z1499⟩,⟨(R (R Z2292 u76 76) u106 106),Z5564,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3328,(R Z6291 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z714,Z4464,Z7166,Z714⟩,⟨(R Z1760 u106 106),(R Z5077 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2536 113),Z5715,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,Z6610,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3845,(R (R Z6824 u68 68) u92 92),Z35⟩,⟨Z1093,(R (R Z4735 u76 76) u86 86),Z7414,Z1093⟩,⟨Z1958,(R Z5330 u86 86),Z1958,Z1958⟩,⟨(R (R Z2881 u24 24) u52 52),Z5903,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4084 u76 76),Z6945,(R Z297 u86 86)⟩,⟨Z1307,Z4866,(R Z7681 u92 92),Z1307⟩,⟨Z2145,Z5459,Z2145,Z2145⟩,⟨(R u127 Z3162 127),Z6130,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4308 u86 86),Z7076,(R u79 Z551 79)⟩,⟨(R u126 Z1530 126),(R Z4982 u76 76),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2345 u111 111),Z5600,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3412,(R Z6402 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z734 15),Z4518,(R Z7200 u82 82),(R u15 Z734 15)⟩,⟨Z1813,Z5104,Z1813,Z1813⟩,⟨(R u113 Z2575 113),Z5738,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3620,Z6682,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R Z6844 u68 68),(R u1 Z92 1)⟩,⟨(R Z1181 u83 83),Z4759,Z7448,(R Z1181 u83 83)⟩,⟨(R u40 Z1983 40),(R Z5355 u86 86),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2956 113),(R (R Z5982 u68 68) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4134,Z6987,(R u79 Z344 79)⟩,⟨Z1356,Z4889,Z7735,Z1356⟩,⟨Z2211,Z5510,Z2211,Z2211⟩,⟨(R (R u126 Z3225 126) u128 128),(R Z6182 u82 82),(R (R u126 Z3225 126) u128 128),(R (R u126 Z3225 126) u128 128)⟩⟩,⟨⟨Z618,Z4346,(R Z7113 u92 92),Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5009 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z5635 u106 106),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3460,(R Z6490 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z758,Z4560,(R (R Z7237 u82 82) u92 92),Z758⟩,⟨Z1846,Z5130,Z1846,Z1846⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z5768 u106 106),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3665,(R Z6721 u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4000,Z6890,(R u1 Z200 1)⟩,⟨Z1257,Z4808,Z7604,Z1257⟩,⟨(R u40 Z2042 40),(R Z5377 u86 86),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3018,Z6030,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4170,Z7015,(R u65 Z437 65)⟩,⟨Z1413,(R Z4915 u76 76),Z7768,Z1413⟩,⟨Z2242,Z5537,Z2242,Z2242⟩,⟨(R u127 Z3256 127),(R Z6231 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z689,Z4412,Z7133,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5030 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2512 49),(R Z5673 u106 106),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3506,Z6547,Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4602,(R Z7264 u82 82),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1906,(R Z5150 u106 106),Z1906,Z1906⟩,⟨(R u113 Z2738 113),(R Z5797 u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3716,(R (R Z6749 u68 68) u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R Z6791 u68 68),(R u65 Z22 65)⟩,⟨Z1065,(R Z4666 u106 106),(R (R Z7333 u83 83) u92 92),Z1065⟩,⟨(R u40 Z1935 40),Z5181,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u63 Z2815 63),(R Z5841 u106 106),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z270,Z4044,(R Z6921 u83 83),Z270⟩,⟨Z1295,Z4851,(R Z7654 u92 92),Z1295⟩,⟨(R Z2131 u106 106),(R Z5415 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3097 u52 52),Z6094,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z502,(R Z4279 u86 86),(R (R Z7056 u83 83) u92 92),Z502⟩,⟨Z1503,(R Z4966 u76 76),Z1503,Z1503⟩,⟨Z2317,Z5572,Z2317,Z2317⟩,⟨Z3357,(R Z6303 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z718,Z4478,(R (R Z7173 u82 82) u83 83),Z718⟩,⟨Z1765,(R (R Z5081 u86 86) u106 106),Z1765,Z1765⟩,⟨Z2541,Z5720,Z2541,Z2541⟩,⟨Z3591,Z6623,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R Z6829 u68 68),(R u1 Z39 1)⟩,⟨(R Z1098 u24 24),(R Z4741 u76 76),(R Z7424 u92 92),(R Z1098 u24 24)⟩,⟨Z1968,(R Z5338 u86 86),Z1968,Z1968⟩,⟨Z2912,Z5935,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),(R Z4092 u76 76),Z6970,(R u15 Z308 15)⟩,⟨Z1324,Z4871,Z7688,Z1324⟩,⟨Z2149,Z5470,Z2149,Z2149⟩,⟨(R u127 Z3166 127),Z6139,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z567,Z4320,Z7096,Z567⟩,⟨Z1538,(R Z4988 u76 76),Z1538,Z1538⟩,⟨Z2355,Z5605,Z2355,Z2355⟩,⟨Z3432,Z6430,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z741 15),(R Z4526 u106 106),(R Z7217 u82 82),(R u15 Z741 15)⟩,⟨Z1818,Z5112,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5750,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3637,Z6694,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z3974 u76 76),(R Z6851 u68 68),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 Z1217 88),Z4763,Z7457,(R u88 Z1217 88)⟩,⟨Z2022,(R Z5363 u86 86),Z2022,Z2022⟩,⟨Z2981,(R Z5995 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u40 Z366 40),Z4142,Z6993,(R u40 Z366 40)⟩,⟨(R (R Z1389 u83 83) u92 92),Z4896,Z7744,(R (R Z1389 u83 83) u92 92)⟩,⟨Z2218,Z5518,Z2218,Z2218⟩,⟨(R u63 Z3232 63),(R Z6195 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4370,Z7118,(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),(R (R Z5014 u76 76) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5650,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3465,Z6502,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z763 15),Z4570,(R Z7243 u82 82),(R u15 Z763 15)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5135,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u116 (R u84 Z2693 84) 116),Z5774,(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3690,(R (R Z6731 u68 68) u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4008,Z6897,(R u65 Z225 65)⟩,⟨Z1264,Z4818,Z7626,Z1264⟩,⟨(R (R u40 Z2051 40) u48 48),(R (R Z5383 u86 86) u106 106),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u63 Z3037 63),(R Z6038 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4182,Z7029,(R u65 Z447 65)⟩,⟨Z1464,(R (R Z4938 u76 76) u86 86),Z7804,Z1464⟩,⟨Z2250,Z5543,Z2250,Z2250⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R Z6246 u83 83) u92 92),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨Z693,Z4424,Z7140,Z693⟩,⟨Z1712,(R (R Z5036 u76 76) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z5684,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,Z6555,Z3528,Z3528⟩⟩,⟨⟨(R Z885 u20 20),Z4614,(R Z7279 u82 82),(R Z885 u20 20)⟩,⟨Z1918,Z5155,Z1918,Z1918⟩,⟨(R u113 Z2745 113),Z5804,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3724,(R (R Z6754 u68 68) u82 82),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R Z6809 u68 68),(R u65 Z26 65)⟩,⟨(R Z1074 u86 86),Z4684,(R Z7356 u83 83),(R Z1074 u86 86)⟩,⟨(R u40 Z1939 40),(R Z5313 u86 86),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z2840 127),Z5854,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,(R Z4068 u76 76),(R Z6934 u92 92),Z275⟩,⟨Z1299,Z4856,(R Z7659 u92 92),Z1299⟩,⟨Z2137,Z5432,Z2137,Z2137⟩,⟨(R u116 Z3111 116),(R Z6102 u82 82),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4286 u86 86) u106 106),(R Z7063 u83 83),(R (R Z509 u76 76) u106 106)⟩,⟨Z1511,(R Z4971 u76 76),Z1511,Z1511⟩,⟨Z2327,Z5584,Z2327,Z2327⟩,⟨Z3375,Z6311,Z3375,Z3375⟩⟩,⟨⟨Z722,(R Z4486 u106 106),(R (R Z7186 u82 82) u83 83),Z722⟩,⟨Z1788,(R Z5086 u86 86),Z1788,Z1788⟩,⟨(R u49 Z2549 49),Z5726,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3602,Z6658,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R Z6834 u68 68),(R u1 Z43 1)⟩,⟨Z1141,(R Z4745 u76 76),(R Z7432 u92 92),Z1141⟩,⟨(R Z1972 u104 104),(R Z5344 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2932 49),(R Z5955 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4100 u76 76),(R Z6976 u92 92),(R u15 Z320 15)⟩,⟨(R (R Z1338 u82 82) u92 92),Z4877,Z7696,(R (R Z1338 u82 82) u92 92)⟩,⟨Z2153,Z5479,Z2153,Z2153⟩,⟨(R u126 Z3211 126),Z6154,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z580,Z4330,Z7102,Z580⟩,⟨(R Z1547 u86 86),(R Z4997 u76 76),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R (R Z2372 u48 48) u62 62),Z5614,(R (R Z2372 u48 48) u62 62),(R (R Z2372 u48 48) u62 62)⟩,⟨Z3437,(R Z6450 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z745 79),Z4534,(R Z7226 u82 82),(R u79 Z745 79)⟩,⟨(R u40 Z1823 40),Z5118,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2634 113),Z5756,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3644,Z6711,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3980,(R Z6870 u68 68),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4789 u86 86),Z7481,(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5367 u86 86),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u126 Z2992 126),(R Z6007 u68 68),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4150,Z6999,(R (R Z401 u68 68) u104 104)⟩,⟨Z1397,(R Z4907 u76 76),Z7755,Z1397⟩,⟨Z2225,Z5523,Z2225,Z2225⟩,⟨(R u63 Z3237 63),(R Z6210 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4384,Z7123,(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),(R Z5019 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R Z5656 u106 106),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,⟨Z3491,Z6519,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z787 79),Z4582,(R Z7249 u82 82),(R u79 Z787 79)⟩,⟨Z1893,Z5140,Z1893,Z1893⟩,⟨(R u49 Z2707 49),Z5781,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3697,(R Z6738 u68 68),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4016,(R Z6902 u82 82),(R u65 Z233 65)⟩,⟨Z1282,Z4823,(R Z7637 u92 92),Z1282⟩,⟨Z2083,(R Z5388 u86 86),Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z6058,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,(R Z4258 u86 86),Z7036,Z459⟩,⟨Z1471,(R (R Z4942 u76 76) u86 86),Z7838,Z1471⟩,⟨Z2257,Z5549,Z2257,Z2257⟩,⟨Z3317,(R Z6258 u83 83),Z3317,Z3317⟩⟩,⟨⟨Z697,Z4436,Z7148,Z697⟩,⟨Z1733,(R Z5042 u76 76),Z1733,Z1733⟩,⟨(R u113 Z2528 113),Z5700,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3540,Z6567,Z3540,Z3540⟩⟩,⟨⟨Z889,Z4626,(R Z7286 u82 82),Z889⟩,⟨Z1923,Z5160,Z1923,Z1923⟩,⟨Z2769,Z5814,Z2769,Z2769⟩,⟨Z3733,(R (R Z6762 u68 68) u82 82),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R (R Z6770 u68 68) u83 83),(R u1 Z8 1)⟩,⟨(R Z940 u20 20),Z4642,(R Z7296 u83 83),(R Z940 u20 20)⟩,⟨(R u40 Z1928 40),Z5167,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z2787 126),Z5823,(R u126 Z2787 126),(R u126 Z2787 126)⟩⟩,⟨⟨Z247,Z4026,(R Z6908 u82 82),Z247⟩,⟨Z1288,Z4835,(R Z7643 u92 92),Z1288⟩,⟨Z2107,(R (R Z5398 u86 86) u106 106),Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z6067,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,(R Z4264 u86 86),(R Z7043 u82 82),Z472⟩,⟨Z1495,(R (R Z4949 u76 76) u86 86),Z7851,Z1495⟩,⟨(R u112 Z2274 112),(R Z5559 u106 106),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3324,(R Z6286 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z710,Z4452,Z7162,Z710⟩,⟨Z1750,(R Z5074 u86 86),Z1750,Z1750⟩,⟨(R u113 Z2533 113),Z5711,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3560,Z6595,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R (R Z6820 u68 68) u92 92),(R u65 Z31 65)⟩,⟨Z1084,Z4722,(R Z7411 u92 92),Z1084⟩,⟨Z1955,(R Z5327 u86 86),Z1955,Z1955⟩,⟨(R u127 Z2852 127),Z5879,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4078 u76 76),Z6940,(R Z294 u86 86)⟩,⟨Z1304,Z4862,(R Z7676 u92 92),Z1304⟩,⟨Z2142,Z5455,Z2142,Z2142⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6122 u92 92),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4302 u86 86),Z7072,(R u15 Z519 15)⟩,⟨(R Z1525 u62 62),(R Z4979 u76 76),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R Z2342 u111 111),Z5596,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3394,Z6342,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z730 15),Z4506,(R Z7193 u82 82),(R u15 Z730 15)⟩,⟨Z1799,Z5099,Z1799,Z1799⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z5733 u106 106),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3617,Z6671,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R Z6840 u68 68),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),Z4754,Z7443,(R u88 Z1158 88)⟩,⟨Z1977,(R Z5352 u86 86),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R (R Z5966 u68 68) u83 83),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4126 u86 86),Z6982,(R u79 Z340 79)⟩,⟨Z1344,(R Z4884 u106 106),Z7722,Z1344⟩,⟨Z2159,(R Z5492 u106 106),Z2159,Z2159⟩,⟨(R u126 Z3222 126),Z6167,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z587,Z4340,(R Z7109 u92 92),Z587⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5005 u76 76) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u126 Z2382 126),Z5630,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3455,(R Z6474 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z752 79),Z4554,(R (R Z7233 u82 82) u92 92),(R u79 Z752 79)⟩,⟨Z1833,Z5127,Z1833,Z1833⟩,⟨(R u116 Z2684 116),Z5763,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3656,(R Z6718 u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,Z3994,(R Z6884 u82 82),Z194⟩,⟨Z1247,(R Z4796 u86 86),(R Z7577 u92 92),Z1247⟩,⟨(R u40 Z2036 40),(R Z5374 u86 86),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3006,(R Z6023 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z423 1),Z4160,Z7011,(R u1 Z423 1)⟩,⟨Z1406,(R Z4912 u76 76),Z7762,Z1406⟩,⟨(R Z2238 u111 111),Z5534,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3247 63),(R Z6226 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,Z4400,Z7129,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5026 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),Z5663,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3500,Z6538,Z3500,Z3500⟩⟩,⟨⟨Z811,(R Z4596 u106 106),(R Z7256 u82 82),Z811⟩,⟨Z1900,Z5146,Z1900,Z1900⟩,⟨(R u113 Z2731 113),Z5793,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3706,(R Z6746 u68 68),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R (R Z6781 u68 68) u92 92),(R u65 Z19 65)⟩,⟨Z1038,(R Z4656 u106 106),(R (R Z7320 u83 83) u92 92),Z1038⟩,⟨Z1932,(R Z5176 u106 106),Z1932,Z1932⟩,⟨(R Z2802 u86 86),Z5835,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z264,Z4038,(R Z6915 u82 82),Z264⟩,⟨Z1292,Z4844,(R Z7648 u92 92),Z1292⟩,⟨Z2122,(R Z5405 u86 86),Z2122,Z2122⟩,⟨Z3094,Z6082,Z3094,Z3094⟩⟩,⟨⟨Z484,(R Z4274 u86 86),(R Z7049 u82 82),Z484⟩,⟨Z1500,(R Z4956 u76 76),Z1500,Z1500⟩,⟨Z2295,(R Z5567 u106 106),Z2295,Z2295⟩,⟨Z3351,Z6298,Z3351,Z3351⟩⟩,⟨⟨Z715,Z4470,Z7168,Z715⟩,⟨Z1761,(R Z5078 u86 86),Z1761,Z1761⟩,⟨(R u113 Z2537 113),Z5717,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3578,Z6611,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R (R Z6825 u68 68) u92 92),(R u1 Z36 1)⟩,⟨Z1094,(R Z4737 u76 76),Z7421,Z1094⟩,⟨Z1959,(R Z5331 u86 86),Z1959,Z1959⟩,⟨(R u116 Z2886 116),(R Z5907 u92 92),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4086 u76 76),(R Z6959 u92 92),(R Z298 u86 86)⟩,⟨Z1308,Z4868,(R Z7683 u92 92),Z1308⟩,⟨Z2146,Z5464,Z2146,Z2146⟩,⟨(R u127 Z3163 127),Z6131,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4314,Z7080,(R u79 Z555 79)⟩,⟨Z1532,(R Z4983 u76 76),Z1532,Z1532⟩,⟨(R Z2347 u111 111),(R Z5601 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3417,Z6406,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z735 15),Z4520,(R Z7201 u82 82),(R u15 Z735 15)⟩,⟨Z1814,Z5106,Z1814,Z1814⟩,⟨Z2594,Z5740,Z2594,Z2594⟩,⟨Z3632,Z6683,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R Z6846 u68 68),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4760,Z7451,(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z1984 40),(R (R Z5356 u86 86) u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2958 113),(R Z5986 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4136,Z6988,(R u79 Z346 79)⟩,⟨Z1364,Z4891,Z7736,Z1364⟩,⟨Z2212,Z5511,Z2212,Z2212⟩,⟨(R (R u126 Z3226 126) u128 128),(R (R Z6186 u82 82) u92 92),(R (R u126 Z3226 126) u128 128),(R (R u126 Z3226 126) u128 128)⟩⟩,⟨⟨(R u15 Z621 15),Z4358,(R Z7114 u92 92),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5010 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u112 Z2389 112),(R Z5636 u106 106),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3462,(R Z6491 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z759 15),(R Z4562 u106 106),(R Z7238 u82 82),(R u15 Z759 15)⟩,⟨(R u116 Z1847 116),(R Z5131 u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2690 116),(R Z5769 u106 106),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3666,(R Z6726 u68 68),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4002,Z6891,(R u1 Z201 1)⟩,⟨Z1259,Z4815,Z7611,Z1259⟩,⟨(R u40 Z2043 40),(R Z5379 u86 86),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u63 Z3024 63),Z6031,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4172,Z7022,(R u65 Z440 65)⟩,⟨(R Z1416 u20 20),(R Z4916 u76 76),Z7770,(R Z1416 u20 20)⟩,⟨Z2244,Z5539,Z2244,Z2244⟩,⟨(R u127 Z3257 127),(R Z6234 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,Z4414,Z7135,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5031 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),Z5675,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3517,Z6550,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4604,(R Z7267 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z5151,Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R Z5799 u106 106),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3718,(R (R Z6751 u68 68) u82 82),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R (R Z6806 u68 68) u92 92),(R u65 Z23 65)⟩,⟨(R Z1070 u86 86),(R Z4668 u106 106),(R (R Z7338 u83 83) u92 92),(R Z1070 u86 86)⟩,⟨(R u40 Z1936 40),Z5184,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z2826 63),(R Z5844 u106 106),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z271,(R Z4052 u76 76),(R Z6923 u83 83),Z271⟩,⟨Z1296,(R Z4852 u106 106),(R Z7655 u92 92),Z1296⟩,⟨(R Z2133 u106 106),Z5421,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u116 Z3099 116),Z6095,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4280 u86 86),(R Z7057 u83 83),(R Z506 u76 76)⟩,⟨Z1505,(R Z4968 u76 76),Z1505,Z1505⟩,⟨Z2318,Z5574,Z2318,Z2318⟩,⟨Z3359,Z6306,Z3359,Z3359⟩⟩,⟨⟨Z719,Z4480,(R (R (R Z7176 u82 82) u83 83) u92 92),Z719⟩,⟨Z1770,(R Z5082 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2546 49),Z5722,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3593,Z6627,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R Z6830 u68 68),(R u1 Z40 1)⟩,⟨(R Z1100 u24 24),(R Z4742 u76 76),(R Z7425 u92 92),(R Z1100 u24 24)⟩,⟨Z1969,(R Z5340 u86 86),Z1969,Z1969⟩,⟨(R u49 Z2920 49),Z5947,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4094 u76 76) u106 106),(R Z6971 u92 92),(R u15 Z309 15)⟩,⟨Z1333,Z4873,Z7689,Z1333⟩,⟨Z2150,Z5471,Z2150,Z2150⟩,⟨(R u126 Z3208 126),Z6146,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z568,Z4322,Z7097,Z568⟩,⟨(R u126 Z1539 126),(R Z4989 u76 76),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2357,Z5606,Z2357,Z2357⟩,⟨Z3433,Z6434,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z742 79),(R Z4528 u106 106),(R Z7218 u82 82),(R u79 Z742 79)⟩,⟨(R u40 Z1819 40),Z5113,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5753,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3639,Z6695,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z146,(R Z3976 u76 76),(R Z6855 u68 68),Z146⟩,⟨(R u88 Z1218 88),Z4765,Z7459,(R u88 Z1218 88)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5364 u86 86),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2987 u62 62),(R Z5998 u68 68),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R Z374 u24 24),Z4144,Z6995,(R Z374 u24 24)⟩,⟨(R Z1390 u92 92),Z4901,Z7746,(R Z1390 u92 92)⟩,⟨Z2219,Z5519,Z2219,Z2219⟩,⟨(R u63 Z3233 63),(R Z6198 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4374,Z7119,(R u79 Z647 79)⟩,⟨(R Z1628 u24 24),(R Z5015 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5653,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3467,Z6510,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z764 15),Z4572,(R Z7246 u82 82),(R u15 Z764 15)⟩,⟨Z1871,Z5136,Z1871,Z1871⟩,⟨(R u116 Z2694 116),Z5776,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3691,(R Z6735 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4010,Z6899,(R u65 Z226 65)⟩,⟨Z1265,(R Z4819 u106 106),Z7629,Z1265⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z5384 u86 86),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u127 Z3045 127),Z6043,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4184,Z7030,(R u65 Z449 65)⟩,⟨Z1465,(R (R Z4939 u76 76) u86 86),Z7833,Z1465⟩,⟨Z2251,(R Z5544 u106 106),Z2251,Z2251⟩,⟨(R u63 Z3269 63),(R Z6250 u83 83),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,Z4426,Z7144,Z694⟩,⟨Z1723,(R (R Z5037 u76 76) u106 106),Z1723,Z1723⟩,⟨(R u113 Z2525 113),(R Z5688 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3531,Z6562,Z3531,Z3531⟩⟩,⟨⟨(R Z886 u20 20),Z4616,(R Z7282 u82 82),(R Z886 u20 20)⟩,⟨Z1919,Z5157,Z1919,Z1919⟩,⟨Z2750,Z5805,Z2750,Z2750⟩,⟨Z3725,(R (R Z6755 u68 68) u82 82),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R Z6813 u68 68),(R u65 Z27 65)⟩,⟨Z1075,Z4688,(R Z7357 u83 83),Z1075⟩,⟨(R u40 Z1940 40),(R Z5314 u86 86),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 Z2846 127),Z5855,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z277,(R Z4070 u76 76),Z6935,Z277⟩,⟨Z1300,Z4857,(R Z7662 u92 92),Z1300⟩,⟨Z2138,Z5434,Z2138,Z2138⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6106 u83 83),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4288 u86 86) u106 106),(R Z7067 u83 83),(R Z510 u106 106)⟩,⟨Z1512,(R (R Z4972 u76 76) u106 106),Z1512,Z1512⟩,⟨Z2328,Z5587,Z2328,Z2328⟩,⟨Z3378,Z6319,Z3378,Z3378⟩⟩,⟨⟨Z723,(R Z4488 u106 106),(R Z7189 u82 82),Z723⟩,⟨Z1789,Z5088,Z1789,Z1789⟩,⟨(R u49 Z2550 49),Z5727,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3613,Z6659,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R Z6835 u68 68),(R u1 Z44 1)⟩,⟨Z1142,(R Z4746 u76 76),(R Z7433 u92 92),Z1142⟩,⟨(R Z1973 u104 104),(R (R Z5345 u86 86) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2940 113),(R Z5958 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4102 u76 76),(R Z6977 u92 92),(R u79 Z328 79)⟩,⟨(R Z1339 u82 82),Z4878,Z7700,(R Z1339 u82 82)⟩,⟨Z2154,Z5485,Z2154,Z2154⟩,⟨(R u126 Z3212 126),Z6155,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z581,Z4332,Z7105,Z581⟩,⟨Z1553,(R Z4999 u76 76),Z1553,Z1553⟩,⟨(R (R Z2374 u48 48) u62 62),Z5615,(R (R Z2374 u48 48) u62 62),(R (R Z2374 u48 48) u62 62)⟩,⟨Z3439,(R Z6454 u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z747 79),Z4536,(R (R Z7227 u82 82) u92 92),(R u79 Z747 79)⟩,⟨(R u40 Z1825 40),(R Z5120 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 Z2678 116),Z5758,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3645,(R Z6713 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3986 u86 86),(R Z6873 u68 68),(R Z164 u20 20)⟩,⟨(R u88 Z1228 88),(R Z4790 u86 86),(R Z7567 u92 92),(R u88 Z1228 88)⟩,⟨(R Z2029 u111 111),(R Z5368 u86 86),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2995,(R Z6010 u68 68),Z2995,Z2995⟩⟩,⟨⟨Z406,Z4152,Z7000,Z406⟩,⟨Z1398,(R Z4908 u76 76),Z7757,Z1398⟩,⟨Z2229,(R Z5525 u106 106),Z2229,Z2229⟩,⟨(R u63 Z3238 63),(R Z6211 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4386,Z7124,(R u79 Z658 79)⟩,⟨(R u88 Z1646 88),(R Z5021 u76 76),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z5657,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3493,Z6526,Z3493,Z3493⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4584,(R Z7251 u82 82),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1894,(R Z5141 u106 106),Z1894,Z1894⟩,⟨(R u49 Z2713 49),Z5786,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3699,(R Z6740 u68 68),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4018,(R Z6904 u82 82),(R u65 Z237 65)⟩,⟨Z1283,Z4824,(R Z7638 u92 92),Z1283⟩,⟨Z2084,(R (R Z5390 u86 86) u106 106),Z2084,Z2084⟩,⟨(R u127 Z3056 127),Z6059,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z462,(R Z4259 u86 86),(R Z7038 u82 82),Z462⟩,⟨Z1478,(R (R Z4943 u76 76) u86 86),Z7839,Z1478⟩,⟨Z2258,(R Z5552 u106 106),Z2258,Z2258⟩,⟨Z3318,(R Z6262 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z702,Z4440,Z7151,Z702⟩,⟨Z1734,(R Z5045 u76 76),Z1734,Z1734⟩,⟨(R u113 Z2529 113),Z5705,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3542,Z6570,Z3542,Z3542⟩⟩,⟨⟨Z934,Z4628,(R Z7289 u82 82),Z934⟩,⟨Z1924,Z5162,Z1924,Z1924⟩,⟨(R Z2775 u62 62),(R Z5817 u106 106),(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3735,(R (R Z6763 u68 68) u82 82),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33834 ok33834)
