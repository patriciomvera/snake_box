import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s34404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 1153055659521900632) (lf 57349)) (node (lf 2751782921) (lf 1144021519413788718) (lf 2751782921) (lf 2751782921)) (node (lf 1614019) (lf 900812289282998300) (lf 1614019) (lf 1614019)) (node (lf 132506789404841) (lf 10403086356) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92918464454791) (lf 3178861) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384971431) (lf 98965710602256) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 774711502937882664) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 16846340214) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731940489) (lf 11274838056) (lf 9731940489) (lf 9731940489)) (node (lf 134702322458773) (lf 11677319196) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509781) (lf 8265096202707324796972) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310192311) (lf 8707529812508821061644) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191210140077751713934) (lf 138549404860444) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548443) (lf 116560312827956) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 1080973869785677896) (lf 843877) (lf 843877)) (node (lf 141304224686305) (lf 828753596270444582) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 128104447402149) (lf 107214598504502) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 1135007169977434140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943787) (lf 1130534359360454692) (lf 16040943787) (lf 16040943787))) (node (node (lf 765696608578928779) (lf 3539321) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 7583686697) (lf 6641539514444890226704) (lf 7583686697) (lf 7583686697)) (node (lf 102762974726248130400632852) (lf 9371756729744811786280) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 140754334449752) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46731190509573) (lf 13422362659) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407757334) (lf 100066161770526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827027) (lf 8265006131814288850990) (lf 1827027) (lf 1827027)) (node (lf 66528305946681) (lf 1153012773601722382) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1351843) (lf 1080953531370700830) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 109964048269376) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 1080987063925211232) (lf 1990851) (lf 1990851)) (node (lf 3375365) (lf 118759604551736) (lf 3375365) (lf 3375365)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 1135023665269669972) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 1144046255204073500) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177957) (lf 140754334040102) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 6715398548333900709904) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 8855392010868080934952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867061) (lf 639585919246123016) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10256777044238822162438) (lf 16107044899) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925142) (lf 117659019165736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810645) (lf 9298059832039456702516) (lf 1810645) (lf 1810645)) (node (lf 14020088513050675216444) (lf 1153049057888632852) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229436549) (lf 954855490918711336) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592311) (lf 123159530176596) (lf 4362592311) (lf 4362592311)) (node (lf 16443613413) (lf 1130504670667014152) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 127556503011396) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763674276) (lf 131954482544752) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15839494284) (lf 8264952079822667284510) (lf 15839494284) (lf 15839494284)) (node (lf 140203907735787) (lf 1130537660042870852) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96217938911367) (lf 1008913528579162128) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 8855337954478412857360) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568621101266) (lf 7084333445201925619756) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1135041811574325428) (lf 8560117987306438590472) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1269907) (lf 92369915805724) (lf 1269907) (lf 1269907)) (node (lf 106115288719541) (lf 138550008840236) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038111) (lf 8265105215404137693238) (lf 14967038111) (lf 14967038111)) (node (lf 115457101795695841518534718) (lf 7969822192339821985828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005338443943) (lf 1080958479508570156) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325175) (lf 139654083887216) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 10403020812) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 129757942218856) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 548875) (lf 548875)) (node (lf 57727112241161) (lf 1008905283517022260) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953868501719538221060) (lf 1134999473395925020) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108474212521) (lf 140747891441684) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (node (lf 855780147877691534) (lf 116557896908816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 6715398561528040243240) (lf 16309199059) (lf 16309199059)) (node (lf 7584211049) (lf 118757658394704) (lf 7584211049) (lf 7584211049))) (node (node (lf 3422724115) (lf 11677319203) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 13422362652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866687700) (lf 9371909854331165917228) (lf 123159866687700) (lf 123159866687700)) (node (lf 1144050111280234678) (lf 1153011673955860492) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 15101075601) (lf 756694358199435294) (lf 15101075601) (lf 15101075601)) (node (lf 1564827) (lf 12080578612) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 1144024264971583560) (lf 1892581) (lf 1892581)) (node (lf 1157564759124345056) (lf 11140726822) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 954868679756505152) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 1080973869248479260) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 140754334023716) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740957888517) (lf 3391869) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362444841) (lf 9297870661063897497616) (lf 4362444841) (lf 4362444841)) (node (lf 119311307530389) (lf 819747499211669544) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753663525096) (lf 1130537662727225452) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 117110136283269) (lf 14227767331) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505339063) (lf 117658348077086) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728667) (lf 8855446057362144362542) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466033208) (lf 17181032462) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351717) (lf 1134996726899245086) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 131954281152576) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 1144037459111116896) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 972878680488017976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 117655797940291) (lf 15772016811) (lf 15772016811)) (node (lf 127556839309448) (lf 6715371534432717832222) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175177901) (lf 138001057972280) (lf 16175177901) (lf 16175177901))) (node (node (lf 9961448981879765196806) (lf 711647910458277904) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12148170899) (lf 783705508053106704) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 9298122875837170237480) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 6125057697579801018376) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985488007) (lf 1335416) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 138549740404776) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 9298113875234985246772) (lf 6510338135) (lf 6510338135)) (node (lf 141304224719069) (lf 10066984982) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8412526037914533249156) (lf 1134999476013858856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 139652204838996) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 85221278613512) (lf 16443547813) (lf 16443547813)) (node (lf 3260687) (lf 1062957271447371844) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 1144046259834699888) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1949918) (lf 9298113863140357341214) (lf 1949918) (lf 1949918)) (node (lf 16175194343) (lf 2056272) (lf 16175194343) (lf 16175194343))) (node (node (lf 6420178585566483398790) (lf 89619862323216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 9298113855443775946768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568621101206) (lf 7822239236948668891180) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 69827109511255) (lf 127552476479496) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020038606868) (lf 107214061027356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105565532897460) (lf 105564793733166) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843297) (lf 8855337980866691924032) (lf 1843297) (lf 1843297)) (node (lf 140204310388927) (lf 107763145932836) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100617059360903) (lf 1135014320024813612) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588483047582) (lf 756691601501437980) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16577781927) (lf 1130533258238197772) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 135255768875116) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 1135006073083625524) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295834821) (lf 1135001672419213340) (lf 14295834821) (lf 14295834821)) (node (lf 8855486620552901755048) (lf 1130538756467507222) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 900812293645844612) (lf 3482023) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664227982) (lf 9664659472) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 8264925063722461151272) (lf 16309182611) (lf 16309182611)) (node (lf 7584194641) (lf 138005084799056) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013723795) (lf 12080021539) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 16107044892) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 9371954890327439704108) (lf 778333) (lf 778333)) (node (lf 66528440393833) (lf 127552744914956) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 123158188507280) (lf 878297595452440606) (lf 123158188507280) (lf 123158188507280)) (node (lf 2056371) (lf 109963377180726) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 9298167936022699835476) (lf 1876131) (lf 1876131)) (node (lf 1157563658807279808) (lf 972868784883367974) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 828755251310133384) (lf 1080973874818842696) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333810761) (lf 1080980466318344220) (lf 57730333810761) (lf 57730333810761)) (node (lf 13429734148749317144620) (lf 16845684774) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95117487743115) (lf 3539325) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583834157) (lf 7379454313390888255504) (lf 7583834157) (lf 7583834157)) (node (lf 121510599237781) (lf 9371810772940340330536) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662515) (lf 140754334679156) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087049461892) (lf 14362001443) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617327796375) (lf 138549069316126) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 7379517383576880857140) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 90169885884436) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414891845003001860) (lf 1144001175226966046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 116561655005256) (lf 12953559221) (lf 12953559221)) (node (lf 7315693637) (lf 1144052852273938552) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 140749837041720) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 7315234853) (lf 1144031961552699459) (lf 7315234853) (lf 7315234853)) (node (lf 1486246156182241290) (lf 9297915704756752678942) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16980484269) (lf 1130537659237564472) (lf 16980484269) (lf 16980484269))) (node (node (lf 96216999387271) (lf 783715955024183312) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308920467) (lf 7822230214356251344912) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856315822162) (lf 9298167911833444024360) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139104664461493) (lf 1153011673687425032) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 819742003734659206) (lf 16912449603) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558569) (lf 100067101294636) (lf 35737953558569) (lf 35737953558569)) (node (lf 6376054815) (lf 9298167918430513791028) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345000124) (lf 1153056754604359702) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 56628003282983) (lf 810742501865848876) (lf 56628003282983) (lf 56628003282983)) (node (lf 8523341871) (lf 138552827412566) (lf 8523341871) (lf 8523341871)) (node (lf 7449944167) (lf 1044920334828765192) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 15838576720) (lf 3375389) (lf 3375389)))) (node (node (node (lf 747680011046158471) (lf 3228003) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 3154436111) (lf 139651063988344) (lf 3154436111) (lf 3154436111)) (node (lf 15973728398) (lf 1008893186003435550) (lf 15973728398) (lf 15973728398)) (node (lf 16175194287) (lf 16846225512) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973577) (lf 1144003925214478352) (lf 1140973577) (lf 1140973577)) (node (lf 99517816152213) (lf 9298239956233342550032) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 8265006130714777223212) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826975162455) (lf 17180983304) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10551816850382935736334) (lf 116559171977244) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1007677) (lf 123156980039726) (lf 1007677) (lf 1007677)) (node (lf 1585320401457315920) (lf 8265105220901695832128) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099197104318) (lf 129753378816036) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486285992611741450374) (lf 864786796906020910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559295) (lf 86869471903772) (lf 17248559295) (lf 17248559295)) (node (lf 66528037642281) (lf 1130511268139532302) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 1044953867785797712) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 7046766601) (lf 963877534855512118) (lf 7046766601) (lf 7046766601)) (node (lf 125907571875973) (lf 1144009971319816220) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449976939) (lf 11007123492) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033287691) (lf 3342711) (lf 5033287691) (lf 5033287691)) (node (lf 3154485265) (lf 954842291477118992) (lf 3154485265) (lf 3154485265)) (node (lf 64327403610181) (lf 7084360464600666636328) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363565) (lf 1130533263338471512) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 92369580261406) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 8264961095818015064110) (lf 1827037) (lf 1827037)) (node (lf 66528440295481) (lf 8707836057283482812428) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 303139) (lf 900827138461597726) (lf 303139) (lf 303139)) (node (lf 9224227824150015983770) (lf 131953610063926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892515) (lf 1008923972329013334) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 1153049059096592422) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468488) (lf 1008922877850550356) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12101532535098593321028) (lf 1135024762163740700) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16980484331) (lf 1130531060959739942) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940485) (lf 3441023) (lf 9731940485) (lf 9731940485)) (node (lf 7583637521) (lf 7084324422609508073488) (lf 7583637521) (lf 7583637521)) (node (lf 134705007206597) (lf 900812292504485928) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 630578719991365640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836371475) (lf 15033172003) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505322663) (lf 100066832859176) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369885) (lf 7822320306140008218676) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 9002839851673342902292) (lf 2056427) (lf 2056427))) (node (node (lf 99517145063557) (lf 783718705078321192) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091061) (lf 13422755912) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 1130493675550572552) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 1153055657374416952) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125901) (lf 123158389522528) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906611341) (lf 8264916051025648255006) (lf 15906611341) (lf 15906611341)) (node (lf 69826438324271) (lf 107762542051396) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745239183) (lf 864780748316999696) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412517) (lf 7379517363785671557136) (lf 64324987412517) (lf 64324987412517)) (node (lf 122610110881943) (lf 9372026945722454507560) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980596) (lf 8560036922513145774088) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870386419851398) (lf 17046683715) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 66524816023605) (lf 117659287601196) (lf 66524816023605) (lf 66524816023605)) (node (lf 17114603743) (lf 7896107283534492270646) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529118) (lf 8781397866791225835556) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120682653817520134) (lf 954857689941966892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575583) (lf 138553498501216) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 1098963530357309448) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 2097232) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810471) (lf 86871082516496) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 7084324435803647606824) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 16846274670) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957257) (lf 10940039198) (lf 5435957257) (lf 5435957257)) (node (lf 134702859493557) (lf 9372080975723843518480) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287332425) (lf 8265042159511796252716) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421687) (lf 1153040260990173192) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 86441664369572064459407374) (lf 123158389325852) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 139649654702126) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305049) (lf 9298113886230101524552) (lf 15101305049) (lf 15101305049)) (node (lf 141304359002305) (lf 17181212708) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 2751782949) (lf 95665565229102) (lf 2751782949) (lf 2751782949)) (node (lf 1153027620231151800) (lf 783718697226534940) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108807751456828358694338600) (lf 137998239399950) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359023) (lf 1099008059235991632) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3326259) (lf 1153056760107286632) (lf 90117)) (node (lf 7046766631) (lf 864790088998453300) (lf 7046766631) (lf 7046766631)) (node (lf 1728707) (lf 963862685005709340) (lf 1728707) (lf 1728707)) (node (lf 128108608430249) (lf 16845537300) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110510650499207) (lf 3244397) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384971407) (lf 100065222246416) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 9297933724652820332584) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 2097307) (lf 1974385) (lf 1974385))) (node (node (lf 79724123619464) (lf 11544059948) (lf 79724123619464) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 12080021532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764553) (lf 8855392013067104190508) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805189939383) (lf 6789140486433576091660) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12953313425) (lf 138551552344092) (lf 12953313425) (lf 12953313425)) (node (lf 2056381) (lf 117659824472116) (lf 2056381) (lf 2056381)) (node (lf 942181) (lf 9298239987019668127816) (lf 942181) (lf 942181)) (node (lf 141304224686273) (lf 8560118003799113007142) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 1135007172595253302) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 954868679756480540) (lf 1646665) (lf 1646665)) (node (lf 1126030764565946538) (lf 1130537657895387172) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 4362461201) (lf 6715326490739862650896) (lf 4362461201) (lf 4362461201)) (node (lf 102762974726246480931749908) (lf 7379517376979811090472) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507124990184) (lf 1071984265065775208) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46732801187861) (lf 13423108168) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 105563719991326) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056415) (lf 8855337970971087274030) (lf 2056415) (lf 2056415)) (node (lf 66527500640313) (lf 107761669537806) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1368227) (lf 1080950779504255006) (lf 1368227) (lf 1368227)) (node (lf 8389140541) (lf 116561118134336) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 9298240000213807661152) (lf 1990819) (lf 1990819)) (node (lf 3416479) (lf 127555697705016) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 10000343173) (lf 10000343173)) (node (lf 11611234443) (lf 1135023667417153620) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 139646433427484) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057823917) (lf 1130511270958104632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 25840603766799) (lf 9664225296) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691421747) (lf 7084333429808762830864) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 8265105207707556298792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528305913909) (lf 1152999579059339272) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100615985488019) (lf 16107462768) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 123156577386536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353237) (lf 9371846808334429126708) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050138345532) (lf 9003074038853966594068) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6641602578041397330052) (lf 1008898686447255592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592303) (lf 131955623329876) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 882790748243132424) (lf 15906676933) (lf 15906676933)) (node (lf 3162383) (lf 129755526299716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 1135039055815114819) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129757137633420) (lf 8855337962174994251806) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194347) (lf 1130538759554515012) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671480967) (lf 1080953530431176720) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 9298059812248247402512) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917878962176150) (lf 7379481350381815316524) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2023543) (lf 107761266884616) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 94568939094044) (lf 1269899) (lf 1269899)) (node (lf 101717107974313) (lf 139649520484396) (lf 101717107974313) (lf 101717107974313)) (node (lf 2089183) (lf 963870383869182006) (lf 2089183) (lf 2089183)) (node (lf 141304358953199) (lf 8560118002699601379364) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100616656707719) (lf 94568939716652) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 16912449656) (lf 12819226783) (lf 12819226783)) (node (lf 15638257831) (lf 16845471756) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 130857453863016) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1008913530995081268) (lf 3825541157) (lf 3825541157)) (node (lf 11953940559313576148996) (lf 1144006672784883740) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789159081) (lf 10403102742) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261177481) (lf 3309935) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176664260774) (lf 117657408552976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 7084333443002902364200) (lf 14295916691) (lf 14295916691)) (node (lf 7584211025) (lf 138003205521488) (lf 7584211025) (lf 7584211025))) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 14227767324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311374647496) (lf 8855446056262632734764) (lf 119311374647496) (lf 119311374647496)) (node (lf 1112522164304265398) (lf 8707691942095406694412) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12886196368) (lf 756691603313459230) (lf 12886196368) (lf 12886196368)) (node (lf 2056383) (lf 138550545711156) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 9372081006510169096264) (lf 1925349) (lf 1925349)) (node (lf 1157564759124345024) (lf 118758396592166) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 128105521160357) (lf 963875879145463872) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 109959216431132) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930661) (lf 828753601303609382) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3020234769) (lf 9371657637358869921808) (lf 3020234769) (lf 3020234769)) (node (lf 134704470319301) (lf 9297978760649094119464) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 140754334613612) (lf 7986913395) (lf 7986913395))) (node (node (lf 98966046916740) (lf 14228414548) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107859607) (lf 123155906297886) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967398977690) (lf 1008901982096457774) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 13872496543862660726840) (lf 140747018469390) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 29140078370853) (lf 1134993975838007326) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094009373) (lf 12885884992) (lf 4094009373) (lf 4094009373)) (node (lf 7047258181) (lf 9372081019704308629600) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 1044936275599687736) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 1135024764781297750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 7084306415907579953182) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16980484325) (lf 1130522266074546232) (lf 16980484325) (lf 16980484325))) (node (node (lf 87420906365067) (lf 878288798419763216) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 9297942718657935556624) (lf 16308936883) (lf 16308936883)) (node (lf 48934106587159) (lf 9371909852132142661672) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664576181) (lf 6789140484234552836104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532423) (lf 983107) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 139649252048936) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523620447) (lf 8265105214304626065460) (lf 8523620447) (lf 8523620447)) (node (lf 141304224719037) (lf 17181098006) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8412526040113556504708) (lf 1144006675268616232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 123159664394326) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 137997836746760) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 140750642348100) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 138549404860536) (lf 1433647) (lf 1433647)) (node (lf 1818766) (lf 8265105202209998159902) (lf 1818766) (lf 1818766)) (node (lf 132507192058031) (lf 14496784472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187857) (lf 107212048367632) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 9371900831738748370960) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553951382) (lf 8264961094718503436332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69827109511223) (lf 129751499767816) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478164998020038606860) (lf 100066497314844) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717040857256) (lf 109962840309806) (lf 101717040857256) (lf 101717040857256)) (node (lf 53332555800657) (lf 9371846814931498893376) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445881521099734106334) (lf 11006509092) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005875364007) (lf 1144008874291871788) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 774706000279355420) (lf 1581121) (lf 1581121)) (node (lf 1108016365787996326) (lf 140754333827084) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3326245) (lf 17181802604) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 1144013272338382900) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369576645) (lf 1144008871808172060) (lf 15369576645) (lf 15369576645)) (node (lf 1049465172316979368) (lf 747687708499165220) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 900812294115631238) (lf 3277173) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8781505959233624260750) (lf 138548129792016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 783718702192640040) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584161873) (lf 138005219033168) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161207443) (lf 12080930868) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 983068) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 1080958476622889004) (lf 761939) (lf 761939)) (node (lf 66528440393817) (lf 17181016076) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 123158188507280) (lf 810734798842003486) (lf 123158188507280) (lf 123158188507280)) (node (lf 1400987) (lf 116560447045686) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 9371954912317672259668) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 1044926379995037734) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468516) (lf 1135017065582231619) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852041) (lf 1135023662652096540) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104396091627) (lf 137999850012710) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940491) (lf 3359103) (lf 9731940491) (lf 9731940491)) (node (lf 7583670289) (lf 7822176171160722800656) (lf 7583670289) (lf 7583670289)) (node (lf 134704738771141) (lf 7896107275837910876200) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 140754334695542) (lf 16577880275) (lf 16577880275))) (node (node (lf 116560313360516) (lf 14362632278) (lf 116560313360516) (lf 116560313360516)) (node (lf 135801968418983) (lf 139648580960286) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 8264961099116549947444) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 8707601874500905631764) (lf 2072827) (lf 2072827))) (node (node (lf 99517413531813) (lf 1144021518340046878) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559213) (lf 117661166649416) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 698134917183275016) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 8781695115361749106744) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 7315234829) (lf 1144031966183538774) (lf 7315234829) (lf 7315234829)) (node (lf 15906611397) (lf 9371702681051725103134) (lf 15906611397) (lf 15906611397)) (node (lf 9298240007368016167084) (lf 1130538758749208632) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956871) (lf 783705504496336912) (lf 9731956871) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 810727105817378832) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 9371954888128416448552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664330421) (lf 6789149491433807593480) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963857191810515078) (lf 16913031292) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524816023607) (lf 105564659515436) (lf 66524816023607) (lf 66524816023607)) (node (lf 8523603999) (lf 9371954894725486215220) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513899808129212) (lf 6789149506826970382372) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88858040197222780681601030) (lf 819749701120606252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8523341855) (lf 139652339056726) (lf 8523341855) (lf 8523341855)) (node (lf 7986815079) (lf 1130531058946473992) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 15972810832) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3260771) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 1144052854756982908) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 9298167906335885885470) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 15838961772) (lf 17114718443) (lf 17114718443))) (node (node (lf 5435957263) (lf 1335324) (lf 5435957263) (lf 5435957263)) (node (lf 134702322573477) (lf 9372026932528314974224) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348809) (lf 9298023798844391161900) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 972852292208951304) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960965571011592206) (lf 116553870237724) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516147) (lf 131953073193006) (lf 516147) (lf 516147)) (node (lf 1585320401323098192) (lf 963875881427320896) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9408965512754617893054) (lf 130852890460196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322021408760414342) (lf 900827139535339566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559225) (lf 1134993975837704220) (lf 12953559225) (lf 12953559225)) (node (lf 108807751488355205487820872) (lf 10403037198) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309863) (lf 1062968266563715152) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 57728185999369) (lf 1080963977066709046) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369674949) (lf 1080962874132037660) (lf 15369674949) (lf 15369674949)) (node (lf 7449960523) (lf 16845668388) (lf 7449960523) (lf 7449960523))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 7583686701) (lf 79172890492944) (lf 7583686701) (lf 7583686701)) (node (lf 48933972254741) (lf 7379508369780556333096) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363561) (lf 1130534362850115672) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 29139004465171) (lf 12214362166) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 94568603549726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 819750797746552878) (lf 1810643) (lf 1810643)) (node (lf 66528440164409) (lf 1153040261258608652) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 319523) (lf 954849988058832926) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 12214796342) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 9371954913417183887446) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 1153052357631524902) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962452104) (lf 1080980466318344259) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12101532535098123517960) (lf 1144031961552699420) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104127639725) (lf 1130533259983028262) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11611021453) (lf 3506559) (lf 11611021453) (lf 11611021453)) (node (lf 7583834129) (lf 7379472327789397770256) (lf 7583834129) (lf 7583834129)) (node (lf 134704470204565) (lf 9298059825442386935848) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 7969624018563054534664) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327047) (lf 15033720928) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968320663) (lf 105564391079976) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 7896107282434980642868) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 134150351650836) (lf 2072701) (lf 2072701))) (node (node (lf 125906229469349) (lf 810740295393411107) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091053) (lf 138551887888456) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 747682759421771784) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 1153056756886061112) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884133) (lf 1135030262339436640) (lf 130304812884133) (lf 130304812884133)) (node (lf 15839494340) (lf 8855211861385427648542) (lf 15839494340) (lf 15839494340)) (node (lf 69826438291503) (lf 138001863278660) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96217938911371) (lf 900827137522073616) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412501) (lf 819734305072136208) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415255) (lf 1134999473396580392) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513849524) (lf 1153012773199069192) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 237595) (lf 17047249022) (lf 237595) (lf 237595)) (node (lf 66524279119913) (lf 123156845821996) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101321375) (lf 8855337975369133785142) (lf 15101321375) (lf 15101321375)) (node (lf 14093884496544902529086) (lf 1153012775078117412) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811120685952352403462) (lf 963864889196724268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114341567) (lf 139653010145376) (lf 17114341567) (lf 17114341567)) (node (lf 7986798631) (lf 140747891343368) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 127557845188696) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205152082650513412) (lf 3228009) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 92368640737296) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890756680) (lf 7379472340983537303592) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203773452463) (lf 16375832692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724190736521) (lf 10603749406) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 10603446300) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 8855337969871575646252) (lf 66526963769429) (lf 66526963769429)) (node (lf 135805995245751) (lf 1153049057083326472) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10671546511) (lf 131954482479132) (lf 10671546511) (lf 10671546511)) (node (lf 1564861) (lf 100067638165556) (lf 1564861) (lf 1564861)) (node (lf 17248821469) (lf 963880279473832008) (lf 17248821469) (lf 17248821469)) (node (lf 141304358904033) (lf 1153040262869221412) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 22542605918217) (lf 1135002774548742190) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 810740295393411100) (lf 565315) (lf 565315)) (node (lf 108807751488355205487591464) (lf 1130538755930636302) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178801) (lf 140753326932048) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 548869) (lf 548869)) (node (lf 31338833174537) (lf 954862087988478004) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 1008898681950502940) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 1130537656821645332) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110512261111943) (lf 3162479) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384938639) (lf 105562780467216) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 9371720700947792756776) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946257) (lf 2097275) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 12214255644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 9371900847131911159852) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280365782) (lf 90169349013516) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15100797073) (lf 139648916504604) (lf 15100797073) (lf 15100797073)) (node (lf 1564851) (lf 123157382692916) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 9372026963314640552008) (lf 843843) (lf 843843)) (node (lf 141304224555201) (lf 9076626837863919976486) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 1144014371850010678) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852101) (lf 1135012667535654940) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 1130538757407031332) (lf 1941613) (lf 1941613))) (node (node (lf 24740957888523) (lf 3219847) (lf 24740957888523) (lf 24740957888523)) (node (lf 7583834159) (lf 7379409277394614468624) (lf 7583834159) (lf 7583834159)) (node (lf 119311307530437) (lf 8264961092519480180776) (lf 119311307530437) (lf 119311307530437)) (node (lf 140753663541484) (lf 1130538761970434152) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10182981059645083369476) (lf 13422362691) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669491) (lf 109961766567966) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 9298059828740921819182) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164312) (lf 118756785979406) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400995) (lf 1080971123556745246) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 117660629778496) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 9372026976508780085344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 135252279214136) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 15772000427) (lf 1080981571400237142) (lf 15772000427) (lf 15772000427)) (node (lf 127557845983428) (lf 1144052852273938460) (lf 127557845983428) (lf 127557845983428)) (node (lf 16980517101) (lf 12349300792) (lf 16980517101) (lf 16980517101))) (node (node (lf 25840603750411) (lf 13087408144) (lf 25840603750411) (lf 25840603750411)) (node (lf 92487031301390908245950482) (lf 7379481334988652527632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002017000365523092) (lf 8855401018067335692328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 9002677715489687502856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532435) (lf 16107044931) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 131952670539816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2072797) (lf 8265096207105371308084) (lf 2072797) (lf 2072797)) (node (lf 114852565098911132447113276) (lf 1153055654958497812) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526040113757855906) (lf 1008913530189774888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592287) (lf 14228062292) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 10402988040) (lf 15906676901) (lf 15906676901)) (node (lf 3211535) (lf 130855037943876) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674252) (lf 1135039060579942512) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 129757137633420) (lf 900806794946347038) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507192090799) (lf 140750642700356) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222791) (lf 1080943082922860560) (lf 11745222791) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 8855391997673941401616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571222) (lf 7822230229749414133804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827109511283) (lf 9127460872) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10478020865789331144716) (lf 107213926793244) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288719529) (lf 98967723868206) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826975) (lf 1008906380142968886) (lf 1826975) (lf 1826975)) (node (lf 141304358953183) (lf 9076626836764408348708) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 127005875314855) (lf 94566053601324) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325167) (lf 17046683768) (lf 17114325167) (lf 17114325167)) (node (lf 16577847527) (lf 85221547048972) (lf 16577847527) (lf 16577847527)) (node (lf 3195173) (lf 135255500439656) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 1106053) (lf 1106053)) (node (lf 2751766537) (lf 98966986227764) (lf 2751766537) (lf 2751766537)) (node (lf 97926681115941660810297348) (lf 900814488306286620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461640) (lf 16845553686) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 756683911430455428) (lf 3342703) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071952929991475342) (lf 123154966773776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 7379481348182792060968) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 127553751547984) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 11677491246) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 14362001436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687688) (lf 1008900882584829996) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050110474928310) (lf 8707745985290935238668) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 15033680016) (lf 774706001822973982) (lf 15033680016) (lf 15033680016)) (node (lf 1466539) (lf 139650057355316) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 9371909876321398472788) (lf 1990885) (lf 1990885)) (node (lf 1157564759124213952) (lf 127554489745446) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 1080969474624847936) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 1135017065582231580) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930605) (lf 1130504672680280102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997286160605194) (lf 3441021) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583670313) (lf 6346436645261274316816) (lf 7583670313) (lf 7583670313)) (node (lf 134704470319253) (lf 9371765736944066543656) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896691) (lf 1130538762775740532) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558232961156) (lf 14227767363) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802102669479) (lf 131951999451166) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 9298167915131978907694) (lf 1810525) (lf 1810525)) (node (lf 13872496542763149099064) (lf 1153052356020912142) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88253503491431971867082756) (lf 1135014319085289502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107757) (lf 138551351017536) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 1135039055815180400) (lf 7047258149) (lf 7047258149)) (node (lf 3383707) (lf 1062950674377605176) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1135024762163740739) (lf 1417261) (lf 1417261)) (node (lf 127557845983368) (lf 7379454321087469649950) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104127590573) (lf 1044936279022436408) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96216999387275) (lf 774708755769425936) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 6715425569931664982032) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 8855446054063609479208) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 90169080578056) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782210711) (lf 1597560) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813353) (lf 95669054717996) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338079) (lf 8855446060660679245876) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345131228) (lf 972859988790345750) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 783720904101576748) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 131955757547606) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041038983332) (lf 972862740790706184) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211543) (lf 14496235600) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 3154468903) (lf 138551552344184) (lf 3154468903) (lf 3154468903)) (node (lf 1949838) (lf 9371909846634584522782) (lf 1949838) (lf 1949838)) (node (lf 17114734831) (lf 16846094424) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 1134996725959720976) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740197) (lf 8855446040869469945872) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 9297978762848117375020) (lf 1777753) (lf 1777753)) (node (lf 66528440148023) (lf 130851011411976) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663780156267462668) (lf 107215269134364) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105565532897448) (lf 116559910174766) (lf 105565532897448) (lf 105565532897448)) (node (lf 1585320401457348696) (lf 7896161332227578953792) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099734106302) (lf 118758262374436) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6715398561535624495238) (lf 1144021519279570988) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 963857187447488540) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 1130494775464869902) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 17181868148) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 3825541129) (lf 954863182198366262) (lf 3825541129) (lf 3825541129)) (node (lf 13490495621) (lf 819750793317302300) (lf 13490495621) (lf 13490495621)) (node (lf 1080992019110232232) (lf 1130494776941264932) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 900812294115631236) (lf 3252619) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3154485289) (lf 139647641436176) (lf 3154485289) (lf 3154485289)) (node (lf 1744981) (lf 9297942731852075089960) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 17181139024) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161436819) (lf 12080144436) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508503) (lf 16912449564) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 7379508373079091216430) (lf 778323) (lf 778323)) (node (lf 66528440393785) (lf 972854491232206860) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15033958544) (lf 819744752982736926) (lf 15033958544) (lf 15033958544)) (node (lf 2056363) (lf 117659958689846) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 9372026969911710318676) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 140748629082150) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 1135017070347386952) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874249) (lf 1144030862041055260) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177963) (lf 1130522264866586662) (lf 16175177963) (lf 16175177963))) (node (node (lf 11610988683) (lf 3383707) (lf 11610988683) (lf 11610988683)) (node (lf 4362412049) (lf 8264898028930557345808) (lf 4362412049) (lf 4362412049)) (node (lf 119311307415701) (lf 8265042157312772997160) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 5239505895649074839560) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 95668786282536) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369941) (lf 8855256909476329340980) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 828743700665794580) (lf 2089211) (lf 2089211))) (node (node (lf 95119098552453) (lf 774711505823563816) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980123837) (lf 123158724870216) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 698139315229851656) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 9003074058645175894072) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238057828838834188) (lf 1080987066810892384) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14832672909) (lf 7379472335485979164702) (lf 14832672909) (lf 14832672909)) (node (lf 1957999) (lf 13154607172) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 810737552788455440) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 9297969740255699828752) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 1080956277599633448) (lf 135804250415315) (lf 135804250415315)) (node (lf 134705544077493) (lf 91268592222216) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963870386419851410) (lf 17046683683) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 66524279136297) (lf 109962706092076) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101321431) (lf 1080962874669400116) (lf 15101321431) (lf 15101321431)) (node (lf 9335178535360133824700) (lf 91270471270436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120685952419553314) (lf 864785697394393132) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575607) (lf 131956428636256) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 1071941932593037320) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 16375513168) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3424615) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468943) (lf 1144052856904466556) (lf 7449468943) (lf 7449468943)) (node (lf 53331750363153) (lf 9371954882630858309662) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485231) (lf 16846258284) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957193) (lf 548892) (lf 1140957193) (lf 1140957193)) (node (lf 134702322573461) (lf 1134986279257047056) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526963769431) (lf 7822320301741961707564) (lf 66526963769431) (lf 66526963769431)) (node (lf 113038991888536552793096246) (lf 1044909887320621064) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10551960982613777399830) (lf 116561319460892) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1007679) (lf 11677925422) (lf 1007679) (lf 1007679)) (node (lf 15101321433) (lf 1008911877701107776) (lf 15101321433) (lf 15101321433)) (node (lf 141304359002353) (lf 134151425392676) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8486322024707295297670) (lf 1080959579020197934) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17248559293) (lf 1144001175226662940) (lf 17248559293) (lf 17248559293)) (node (lf 108807751488355205487820840) (lf 16845488142) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326247) (lf 1098997064119550032) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 1080963973643788342) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295801989) (lf 864791188308672540) (lf 14295801989) (lf 14295801989)) (node (lf 16040960235) (lf 1130531060825522212) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 4362461225) (lf 1143993478645252112) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610133) (lf 810740299956912168) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347177) (lf 1130538760896692312) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46731190509587) (lf 12886237248) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 95668115193886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 9297978763947629002798) (lf 2056413) (lf 2056413)) (node (lf 66528306077785) (lf 6789140487533087719438) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 352291) (lf 963857187447791646) (lf 352291) (lf 352291)) (node (lf 4362575925) (lf 138550679928886) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 9372026971011221946454) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 107764488110136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 116559172272212) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 1080987063388209180) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726061) (lf 1130537658029604902) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988677) (lf 3539327) (lf 11610988677) (lf 11610988677)) (node (lf 11216124825265393434640) (lf 8855211853688846254096) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 9003002018649834406084) (lf 9371846801737359360040) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329415221) (lf 1152998479547695112) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47830836371463) (lf 15033172035) (lf 47830836371463) (lf 47830836371463)) (node (lf 7010591510958326464662) (lf 109962437656616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843421) (lf 8855337974269622157364) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675347548) (lf 9002983966861419020308) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517413499013) (lf 810740296400142376) (lf 99517413499013) (lf 99517413499013)) (node (lf 1135012671898681516) (lf 139651399532616) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15638241477) (lf 1130494775062216712) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 13153992772) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 1135030264486920288) (lf 130303739076749) (lf 130303739076749)) (node (lf 14765555852) (lf 9371720695450234617886) (lf 14765555852) (lf 14765555852)) (node (lf 13503521126143666995246) (lf 1044942876092203076) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671480971) (lf 963859940119330832) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 9297978747454954586128) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164759) (lf 1144006672785539112) (lf 135804116164759) (lf 135804116164759)) (node (lf 1103514964915290292) (lf 101164197019656) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 253979) (lf 89620801110044) (lf 253979) (lf 253979)) (node (lf 66524816023593) (lf 131952938975276) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 900819989085880374) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902398014) (lf 7231952429390097743908) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100617059377319) (lf 1008900885470511148) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292335) (lf 16107110512) (lf 12819292335) (lf 12819292335)) (node (lf 13208400242012188368934) (lf 698136016963354636) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3408159) (lf 135254426697816) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205152083120300038) (lf 3309929) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 91277957943849737030778894) (lf 94567664025616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513271052884049936) (lf 7822194198753371848744) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16040911023) (lf 16846323828) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 13087522846) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 11274616860) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426865737) (lf 9298059827641410191404) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310323415) (lf 639588118269378572) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14966579351) (lf 10939727900) (lf 14966579351) (lf 14966579351)) (node (lf 1548467) (lf 105565196386356) (lf 1548467) (lf 1548467)) (node (lf 17248821465) (lf 9298122893429356281928) (lf 17248821465) (lf 17248821465)) (node (lf 141304358904001) (lf 1153049058962374692) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 57727112241189) (lf 1135014320159031342) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 819747494782369820) (lf 614467) (lf 614467)) (node (lf 108807751488355205353373736) (lf 1130493676355878932) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211569) (lf 140753998102608) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548871) (lf 3424565) (lf 548871) (lf 548871)) (node (lf 57728185999399) (lf 963869287243235380) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940565910847266882) (lf 92367030124572) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 132506789388457) (lf 1130538756333289492) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92918464454789) (lf 3244399) (lf 92918464454789) (lf 92918464454789)) (node (lf 131404458745999) (lf 109960827043856) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 6641611585233067819048) (lf 14430150867) (lf 14430150867)) (node (lf 7584211053) (lf 2097403) (lf 7584211053) (lf 7584211053))) (node (node (lf 1543675923) (lf 13087637548) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 12885426204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622493385) (lf 8855401020266358947884) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280365750) (lf 8707601870102859120652) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 15101075615) (lf 139651063988252) (lf 15101075615) (lf 15101075615)) (node (lf 1564843) (lf 131953475846196) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 1135017065582624840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303419248833) (lf 107763280150566) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 1144021519950659638) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 1008916274136809500) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930667) (lf 140748495478820) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740957921293) (lf 3375485) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583686673) (lf 711647914015047696) (lf 7583686673) (lf 7583686673)) (node (lf 134704738771155) (lf 8855256902879259574312) (lf 134704738771155) (lf 134704738771155)) (node (lf 140753663541480) (lf 140753058881640) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 117110136283283) (lf 13423370312) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 116558836432926) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056403) (lf 9371846805035894243374) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164280) (lf 127552879132686) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1466531) (lf 107212987891742) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 123158187999296) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 1135030259722158176) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 17181376568) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 11745452171) (lf 117658683899990) (lf 11745452171) (lf 11745452171)) (node (lf 118760746287240) (lf 6641584558137745408030) (lf 118760746287240) (lf 118760746287240)) (node (lf 139104396091565) (lf 16845832248) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961448974183116652550) (lf 107212047613968) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 8855220860888101011472) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834291348) (lf 963862687287787560) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 112434528969722038816768052) (lf 82472499068936) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118209782145171) (lf 16107724912) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 11275272232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 8855392017465150701620) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 90170020102166) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412490009117514285188) (lf 92369916461096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 138552693194836) (lf 8523358271) (lf 8523358271)) (node (lf 16443547845) (lf 16845438984) (lf 16443547845) (lf 16443547845)) (node (lf 3244303) (lf 17181474884) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 1144046257687216240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845455) (lf 8265096195010743402526) (lf 16040845455) (lf 16040845455)) (node (lf 140203907735783) (lf 1269840) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745353871) (lf 1080971122617221136) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 954842293893496848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108004270019068054) (lf 8264952087519248678956) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69827109511271) (lf 118756383326216) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 10478164980977407000588) (lf 95668450738204) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288703145) (lf 100067235512366) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114587295) (lf 9371954895824997842998) (lf 17114587295) (lf 17114587295)) (node (lf 141304358887647) (lf 1153022670682914852) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127004935774343) (lf 1135001675037114412) (lf 127004935774343) (lf 127004935774343)) (node (lf 17114325151) (lf 139654889193596) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 1044920335097200652) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 17181769832) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 98964100112436) (lf 7046766629) (lf 7046766629)) (node (lf 11953940565910645915652) (lf 1008900880973791260) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461608) (lf 1107970730551590934) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 900799099506311300) (lf 3457393) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071961176664260750) (lf 131951059927056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 7822203205952626606120) (lf 14430134419) (lf 14430134419)) (node (lf 7584194665) (lf 138004682096720) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161191059) (lf 13087653934) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 15033171996) (lf 1499191) (lf 1499191)) (node (lf 123159866671304) (lf 9298167914032467279916) (lf 123159866671304) (lf 123159866671304)) (node (lf 9372058511608756486326) (lf 118756651761676) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15033958558) (lf 783713201077731358) (lf 15033958558) (lf 15033958558)) (node (lf 1466523) (lf 105565330604086) (lf 1466523) (lf 1466523)) (node (lf 1876163) (lf 1008922872817385556) (lf 1876163) (lf 1876163)) (node (lf 1157564758318907584) (lf 17181229094) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160329) (lf 1135014321366990912) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 1008922871206674460) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 11141341222) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9887652997286160605188) (lf 3506557) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4362444817) (lf 7084306408210998558736) (lf 4362444817) (lf 4362444817)) (node (lf 134705007239381) (lf 9298023796645367906344) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662547) (lf 140753864188020) (lf 16443662547) (lf 16443662547))) (node (node (lf 116560313360530) (lf 14228676692) (lf 116560313360530) (lf 116560313360530)) (node (lf 135802102669463) (lf 10604183582) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 9371954891426951331886) (lf 6510321749) (lf 6510321749)) (node (lf 1024123) (lf 6789140490831622602772) (lf 1024123) (lf 1024123))) (node (node (lf 88255274378863047984037892) (lf 1144003926154002462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 139650862661696) (lf 8389107741) (lf 8389107741)) (node (lf 7852630117) (lf 1144046255204139120) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 1071957873766563896) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 3020201997) (lf 1144031964036055126) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296242312) (lf 756691606870229022) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906676909) (lf 1130531062167699512) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956875) (lf 878296495001272336) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 7379508356586416799760) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003799) (lf 1008898683561574440) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 8560027915313891016712) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145159) (lf 16912769148) (lf 118209782145159) (lf 118209782145159)) (node (lf 66524279136309) (lf 98967589650476) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523604055) (lf 1008905280631341108) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345131196) (lf 1107967979624726550) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30239724216359) (lf 783720897659125804) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 14362280022) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 1130522262853320712) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 15570108496) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 7449468971) (lf 139648916504696) (lf 7449468971) (lf 7449468971)) (node (lf 15973728398) (lf 8855446048566051340318) (lf 15973728398) (lf 15973728398)) (node (lf 140203907735727) (lf 15570526312) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 44531361898509) (lf 1135014318145765392) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025331) (lf 1080943083460100112) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287348821) (lf 7822284272944942678060) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975260759) (lf 135249057988616) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302559) (lf 109964249595932) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 117659421818926) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 954868682172563520) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099733975230) (lf 127554355527716) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486322024707362447522) (lf 819750800632234030) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575609) (lf 1008893184392282140) (lf 12953575609) (lf 12953575609)) (node (lf 66528037642313) (lf 1130504671069667342) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 17181884534) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 963870386754863158) (lf 7046897705) (lf 7046897705)) (node (lf 125908377215173) (lf 1008901980485435420) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080992018976014504) (lf 1130504672546062372) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1006739467) (lf 3277175) (lf 1006739467) (lf 1006739467)) (node (lf 4362461229) (lf 819734300642738192) (lf 4362461229) (lf 4362461229)) (node (lf 51133264076821) (lf 9371729708147047514152) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192107241) (lf 17181925456) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 12214255651) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 17046683676) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608356753915930) (lf 7896026214343152943150) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440295513) (lf 140746884251660) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1335331) (lf 819741998096760862) (lf 1335331) (lf 1335331)) (node (lf 2056347) (lf 123157516910646) (lf 2056347) (lf 2056347)) (node (lf 1892547) (lf 9372081013107238862932) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 1153040263003439142) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (node (lf 8560118005452542083208) (lf 963886874261880899) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745161) (lf 117655797940252) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057873069) (lf 1044926383417786406) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95117487743109) (lf 3408255) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583834153) (lf 8855193839290336739344) (lf 7583834153) (lf 7583834153)) (node (lf 134704738771093) (lf 8855337967672552390696) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 76974940848136) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238650327059) (lf 14362894422) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015642742935) (lf 98967321215016) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 7822284277342989189172) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 8707691946493453205524) (lf 2056435) (lf 2056435))) (node (node (lf 125905692598437) (lf 878296496611885096) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 131954818023496) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 738675560167014408) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 1153051259327840312) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 1080987068958376032) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906414733) (lf 7895981169550786134046) (lf 15906414733) (lf 15906414733)) (node (lf 69826572574767) (lf 16845930564) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671497359) (lf 819744752043212816) (lf 10671497359) (lf 10671497359)) (node (lf 31339638579221) (lf 9371756716550672252944) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748119) (lf 9298239969427482083368) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980628) (lf 747672310303211528) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 963870385950048390) (lf 17046986878) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953542185) (lf 116559775957036) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 8265006136212335362102) (lf 1843423) (lf 1843423)) (node (lf 2089087) (lf 8560036937906308562980) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 900814494413422636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 15033368672) (lf 12953575599) (lf 12953575599)) (node (lf 7986864231) (lf 1130534357481406472) (lf 7986864231) (lf 7986864231)) (node (lf 3490077) (lf 16509747280) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061023700435124228) (lf 3178857) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 25841409253391) (lf 9663905808) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843385361) (lf 1144001175227400222) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943791) (lf 15973179502) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 1597468) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 1143993478646005776) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882121) (lf 7896107278036934131756) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310421719) (lf 140746615816200) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10551960982613777399822) (lf 117658683621404) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 417835) (lf 138550143057966) (lf 417835) (lf 417835)) (node (lf 17248821471) (lf 9371954901322555981888) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002337) (lf 135250937036836) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1384489) (lf 95668451344430) (lf 1384489) (lf 1384489)) (node (lf 17248559289) (lf 774711497837576220) (lf 17248559289) (lf 17248559289)) (node (lf 108807456308923179341512744) (lf 85221681266702) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391789) (lf 140751984590928) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 100066497855542) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369543813) (lf 100063611633692) (lf 15369543813) (lf 15369543813)) (node (lf 15906726059) (lf 1130533259848810532) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3506553) (lf 11476787339) (lf 11476787339)) (node (lf 3154452497) (lf 6420178585559972954128) (lf 3154452497) (lf 3154452497)) (node (lf 102762974726248130400632900) (lf 9297969753449839362088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837160) (lf 140751984877656) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 29139004465157) (lf 12885450816) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104703966975552176150) (lf 98966650126366) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 9371765740242601426990) (lf 1810587) (lf 1810587)) (node (lf 66528306077753) (lf 90169483231246) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 417827) (lf 963877533244899358) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 139650191573046) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 1144031961552978006) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 12348686392) (lf 3350935) (lf 3350935)))) (node (node (node (lf 78582687194285503361908741) (lf 3244369) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 3154485291) (lf 116556286296131) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 123153356161052) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091621) (lf 1130538757541249062) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 774698310208405636) (lf 1335363) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124835161132302352) (lf 6641611572038928285712) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 8117540287063797563540) (lf 8265096200508301541416) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867093) (lf 78074452492296) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447049751) (lf 15033983072) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 116559507521576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 900818889574252596) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347516) (lf 9003056024455457079316) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125906229502117) (lf 819747502097350696) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 117661971955796) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 828747552714588168) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 118760409858116) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 1543626759) (lf 1543626759)) (node (lf 846771849111306380) (lf 131949449314371) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15839297676) (lf 7379481342685233922078) (lf 15839297676) (lf 15839297676)) (node (lf 13503584177088541540398) (lf 1130534361507938372) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 11745222795) (lf 963877532305375248) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 9371765723749927010320) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804653068439) (lf 9372080988917983051816) (lf 135804653068439) (lf 135804653068439)) (node (lf 9298262528114529304756) (lf 828737103596027912) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1302683) (lf 107212987154460) (lf 1302683) (lf 1302683)) (node (lf 11511308765289750364200) (lf 11543707692) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 17114587351) (lf 9371846809433940754486) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544365527102) (lf 101166076067876) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 96218610196615) (lf 1008913530458210348) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292319) (lf 138554572243056) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 1130493675819008012) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 17181638744) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205152083120300036) (lf 3342697) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 96218744414351) (lf 95667175669776) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078722576) (lf 8264916056523206393896) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718383) (lf 16510050422) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956873) (lf 11275624488) (lf 9731956873) (lf 9731956873)) (node (lf 134702859460757) (lf 11543085084) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526963769417) (lf 9371846803936382615596) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310323383) (lf 1152999579327774732) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12819095695) (lf 13087211548) (lf 12819095695) (lf 12819095695)) (node (lf 1548459) (lf 109963242962996) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 9371954905720602493000) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358772929) (lf 1153055656032239652) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3825541159) (lf 1144009973803499566) (lf 3825541159) (lf 3825541159)) (node (lf 680003) (lf 864783491727163420) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 1130504671472320532) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244337) (lf 1153049062452035672) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p34404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130e261851b098d10862008420a2df44741ee838d051145b6020810101191fee0eb82bf0fdb1fec3f6516b808204040475169862207628b3c4db065e055203fc19b00fd459630c8630a2c716f430751618b2e1664014445588aa14aa19cc55d0a550cce19983390731226640b889883e7068c0f9515f8b7a184a880c19b00ba01fe2ed910080fb01f4000807ea2bb0cb40f951538802454a8adc6ad0e8e1b5a8acc7d30fb9455e1248398a2ab066c2ed831903b1454e028843d084144c62be850c901b0c4438f82e1101a44c28a8c00d003a171c2598420a29f08dc59e514d801a006425a812ca2971c2438585e5216d45262f287632212451e2cd868089b3136426b852aa28b09cc0eb44e987f616cc24c840c89cf139c29084e8a2871ab42e385a4a283126c206513f8b8e12cc87350178802405a89ec03100f544ee18c9130a27305f488d47b590c21ed21a2c06701210d0e1a18385068944c60cd9130a1e7066c189820703b243cc2fd51378fde1f1e44a87c6a26b00440068150a26700340a951318baa018c0ec47f18336041c18881d902821fc43e7c8890f9d0c360dc812906130c341be8308a25f0574398854b07a61d748048174a25b157427050758ac619b43b5415987ca41d20aac15900320552895c1a10096070a370c10b02551b6e370858d0db544a62e581caa24f0cec1978232a24b026c05f51238d5a1b62890c6ad0b8e1b6288fc2b3163544761ee833ca237042c0a951198b12162c340487f902e21fa88bc5c320ad44563569108a227026c074470d8e6a1ccc3c647098e1216543865111834607d62f481f4a21f0f5c83e510d917a20561bc88231029202e44e880aa2171bb43748b9ea21317943b18706a20f1c1c382833b09c5441624486b8a20706941218028a2030c4c0ec48939112224a87fc2c7073143f60d185e70b4943ee41087aea1f3155c23550f78446179c03481f095ab43dc56a86bf15a143de36086c315d143d603c87e58fca22943d847ff912a1ffa879c82110ed210643088408ff7228c3fd50f1886a371a877c2410511381672882dd1c0943b624f90eb915a212644e8848a1d319fc074846aa1cf100421f80470841439621e860ca1c7177c30750df86a62e72454c53921be1e8e45487a321c321942b650df8a721cf286ec3a107d9226e45687290f4b1e9444d50db87461cfa86cc3fb0815435e28f845c835f06640d7473f8e5e1cfa86ac067011d434e119823b03be023a39ec72f0e7943465458a83027e29e2865c7372195433e1fd85ab084e102a866c7bd0fcd432e357852a901b0d7c3f688a310194326120809f01d1431e3698750a18b042c09650c38ace0f9c3b850c18a82104422e50bf8e6a157c380876ea17b1b3c36485a4a1771cc43748758a17321ac436881e8ea71cd41ed85590efe1dbc2f283b50a7e1d4c30e8132a16f156439a877f216b0f6c3b850b389a641943ef50b182b615b424e8168a15f15143a947978e72158c3398771070e188a099c7330ea21d4c35685c10b4904be0978011026502560d080450b920bf411481c88127025400680928f2b002c3cb8794a15b15bc3af90ab9166218a854c3e50ee5429e34485d10bf542962d681aea1470f843b644b9895612e429550a1859e0e6284fc54108c14276163833ea13705ec074801f02a51dce39a8772901f22244075099880206840298028a12f121c29550958a8214aa849c877110b228c442482b90c220aa848c17b02a2007c074508f914a1f923f5c6ad0e1504c6085804f060204c23cfc79f0fd502860b180a0a10706d401447dba1061f6a846c655051d1eb63ed87ad10c615ba845c73503ea179c2f48772a113068c0fa508782160542842c0e7051d420e45a8862a10319fc83fc0e720fb0904147507b8a8212fa83cc18715f541de833856ea0eb1cd42b1867f0ee141ce324845ea0e320a43dec8950f791f2e44487ca91072254441506f8d5a1b5a836c53d08b941ae3998752904f2294413484f916a213a834c7d310c91fde45587f6a0cf403c432485590da2152832c7a510a5418e41588610fd141862a28462a0bf0ecc820505d900e22743ea476d8e6a1db282dc2bb054a2b1282cc6c107521d0282bc61d0ca54156403889d1159414e120828aa0a31784306504f8482193c0db82608c2f162438346158c2a162430b42c184be0e640d482c105cd41363d488aea097028c3129040a0931794383488f8252107426347a78f4e223a814c3ab2051411e45988a6a08b403c81dc3a72075410e0d281a7073141061208264a043408457082af19f540fe15b82b515c140f639983bb0ca21d5280dc72f203540ee39785390d821d0281cd01f07d940de40d87d391561f4a81ac1b3076e097a819c81b100b22ac4025031880614aa817c4f109061282816c0bd037a099a815c1190d761302814c5390c5a1d0a813c2c7204930b61d183a11859409612083b70731408e0ad853902d1408615882bb1575407e807881aa03b0d645bf501b8a721d0280cc5bb0c19405e2e384209043228c3f647ab8f56208280ac3e507ae1e2a3fcc8b50ff1404e0858028a023121c260500f915622a2806c819201722d43ed500991761f8643687e0916722d4459500781460992802c3b704c11f5e45988b510311ea63d487d68ae7056c29983a102d115c62b985110ae1) (ReplayFast.packedGroup 6 0x43960ed81051ed603cc7a3805f03ee2a1c0808f6f1eaa3c142ea90e4a37715941ef8180a13709c40eb41dba136076a407c80f00151e663cc80c6a2e319c423650e5812e0c6256cc5d51edd228e1638304863309c482c41db9ed60c640ed8f1e863322d402380690122089c45141db9ed622d40828ad911463d1c117809301d6040478280970b7a45bc02f8f5504e243947bb831903b545be2f08612a1cb173c3094ad99ed604147a38f5f21ca2b640808f05012e03cc02f8f55062209c48b881d295b303cc7a38f5f1eaa0c441388a8322de29fa562cf5f1e8e3d5418880f304e22b648b78ac4a33b1a6c306519b8bc245d27abcf571ec6080c7a947998f8e1e628c3c4cd1eed45e641f88288bfb21dc2fdc5fd0b0217ea8a1c8a508f91e5604b8794a273170c23051378976405a448c7191121441e2b38180a1e7386470d852aa1cb3d540ff8f5ea0f341e47af50c79ede080c7aa410580ce04140088153214b1594235483d89ea2eca082c067012207dc047810101d620f48528104a177018413885d503ad42c62d585f6a14b088c7af50918e2217d2064c06104e2075c89b80c8a11716e430641059e3e3c1404b8f5504e2018408280c702161f1c0ab87ef061e074a41ec0670122019c41e8227011e0404075909103ee041241ec067212242940338f6b03ee422c04780eb22d620f2798c87b107e11f241ecf6f1e622294782803308fa20f441f882710f6433c7b4913f1eea16a438f85fca14b422c7b78f6d0e462ee2845d08b213714342ba846a8b0b1484235419b87ba0cfa082cf1f1eaa3cc4782819b04e201840198097018e1f143e387ef03a6075c187858502ae04143ca5091a27211aa845c0671ed6228c23688ab116a177c2de808f0202118434b860ca0f3085c7b75059818e44dc0eb48a391463db27abc21703fe3d5a814c5e703e122d67b684251ed122ae28c846a83b745c40ed48a58d263dba3e5c7cb0015228e2188f6e913b14cc8584899a062467244bc5e9220d2256100917891231754879488f8bca466a444c43d230d21d6035909090e701ac84d48718346422a436c313113121ae20091428333066485248618e66431a3a9c753216d217e2a790ba90bb16f4872485ba0f22c1a42cc541111d05a60ad816882e305740b8417782ba05da3a2c72f0e8906b60cc81ac836306640d8416b82b605aa0b6c15b02d905960ad816482cf056c0b3440787f6101a204c3fb0811103e1fd840e82f305740bc417582ba05d20b9c15d02e5076e0cd81da83a7066c0e941d78336075a0eac19b03a91d6e398875a8ec31cc43b0475d8e621d723acc7310eb1215e397902890471cbc82c47418e5e1d023a1c72f0e851d7e398875e807710ac01d47d990461f62419c86d1065205e436886a858b205c162479d902e1e723e0c8170f811ede40b87b68f4321843d047bf90c21efa418c8911061177644e85dc900f227440348139156204a1bcc8ab06f120d645a8834901322d4404479b91121e6a421c889112d200644a8800907f225441f47bb914a1eea3c9c8a30f25177643a85dc8b0f21cc2c3483990e2161a28bc85f0a2d20de42d8516906b215c28b483390ba145a409c8590a2d1216421848488a320e42284803906a1142400c83308a11e8641b845086f3204c1bc42c590060b123cdc801058900fe3d0803e80171e6c00547998f32002a3c9c79300151e763ce800aa373166c32951b780ce45b2894c1a1225143de0d190f6a20b1cdc88250758e6a41d2857c733215d42d639a90b4822f058408b46b98e6e1ae2125c1a504951dae39a876a8edf1cd43b747718e6a1dc20f8c1a303e107be0d181ee839706840e541c9834207220e2c1a10389071e0d081c683db068c0f646238e72188a3a8c7330ea11d3e399874e8e9b1ccc3a642d3834e0b4a249c4030925070e0d081c28303057c0c047558e661d528dac3af2035463e2b1918ea17f0f8485f50c38e6a430a81ec545207946ce1c68387067d46c624384e085eb1f0c41240cb819600a2134c2f50731098e131837f04d1450633886a2807700ec8a051af803e02fa8d6c0470889409e1ee9026a2bb01a4111915ca2d3081c8b451ab8afa1aa28d4c3230731469e2ae846aa33317948cc51a5808e10fc1a2480d8c3a11a237ac207101917ce0b7818c8b071bd42c185f2a347068c19685e903dd46862b28468a2bb068c8ae519f90ca211e4558846a2830fec2d5914088a7114c295519da19614ac0898492a337451c382440b87f616ac205440d87f610320ecc19b03b145a60cd85d522d146663b1870483eb01bc0d1833b03e9456e2e0915aa32f037c014514583364512429c4d10a2e214c44e885aa32b16ac2e886890bed464e07a8078a2bb17a48ae51918822142243fc87f0f6d463e33f90a8895312a429547f180c61fc28c6c54109812266102805d0bb61c5444c50ad8a9642b28c5c4f9178946261f5818aa30f011c04847c391461f0a443c895110d46160b7818a8fdb1fb415e47fb83361fea8c1c3eb031d46060218090911b12cc28547f58fea205c44651538b7a454a8bfc17b02a545f607f808ea2f7158c8185153896a454a408c8b510220de2232c54108c945e60cd80f104e201f487d81d2a2ef155c2bf51758d5a1c128b9c043011d45c689b80c6913301fc35586f511321fd2263c0430119)) (q (ReplayFast.packedGroup 6 0x282943c1e922394a1637c86ff2507190c31b85a4a4af153c92b5281878e1d7293fc8b1245d49f61d486c50e81227e40b889ea43f15441e986e9243e48ba922c3bb248949ce05b9272a4f3090406c867f24f149ee120927987ca0a3a93bc1b3060549d632b875ea4e702c40145271836608c2937c2c7060d49b622e926b8b861082934c1e30679499e2a99224a4cb073418d5239875248e43a0526390161f7a922c53f248949860f7867908d9497e2f381eea4bb22cc3af525b8916045a92cc1e901a20a22426c7d9109922863d588a0a48b1e0492252578dd21d7292ac25f0b8a0722929c3af0a7218943a1525183664934927c74704c149360d98304a497121c27152498d760c1a923c06d005134e635f86c11a714916323906aa487192405d8264a4830364887523f89ea15c291ec3d30eba48ee8048176a47341541745237916e403c4115235871a0982919c38704c148c629a86bf0e8148be35f91b4a45b411c3a0522b9092127a914c3d7051d129e253852aa44f1bcc3ae5225879a488e375875ca4430b0c408416d824605b290fd0470eb9487606a828e90ab215445d521b826a1b8c1a0521983ba0a2290bc5bf242b01140e3521384164752908c5bb1ebd483e0359012a41b042c84c50f5a3aa03d487a520b80da1eea904c02f01ea43d48fc52078d2617da7afc5df1ebd48162ac876e895301b425452038096071a8f5c5cb23d5480635882d2a3ff07c481381f2a3fb01bc19581f2a3f7013c2e48301039147e62d691d4a3ef206c1f651f584960e628f9c621049547c60878492a3df166c2c586dca2bb16b42e8868922ba47528f6c0f500f947ae0298420a3d321f43da807ca26f014489b5071844241c28a2c5d92289479e07e9124a3cb0bec0e451e385be16d40d851e18b6e43628efc2c70681477603c90fb03ad11f6345847ca3b7011c22f47938f261ee405551d981fe024a8ebc0fb011d475601a824f035d018e031831103b1473e2e481c8a3930114048519d876e41028cdc0bb08bd461e0348090a2f316fc0e3515da11e21e42fb5143890e0ce23cfc03d0b6e450c16e882d0f3e06c28a1c49b081943de02291c4a18f010404750938bbe467283cc045011d41c62f185bf205307cc0f881c9204e071a7bbc5cb03913dd614b8a7c9ee3172c0e341c3808a070a7b4c55d08dd3d1e022808c9e6301940474f1f8bee21e441390d89e0b03ec04648a58baa08240eb48438c921a8a3e4c45d0f8b146423447bb850a1ad62f390888197042c065911a89530a14814431989221ad408b4259896212a2063c0c71e3d04161b7827c818f3dac0798319018e04142208f69044e01a48b68f05084611b43dd91d11ee1027612c861f01390bd604b82f48f870f541fc465f8ada204c4324583858e0c0a23fc5e903e1031e18c8069020a108c7b580c709da47243e2847f044645b478280ef237a20a441f914288ff041406384ed0f8a47242d5831908463dac452907901e6197c2fd887910f6209c41f91bd08fe3c142b481011ee9031e7b58f311ede3db44528319044601a48b68f05012e3dac0798105084611b48ae8f770e2e174c11180690bce43dc0f9826b061e0cac7a3805f230e031c3e487c3108621dc2c14f31820a108c7b58f6f1eda229483c91cf01e63cc42fd4f75a14a06327b9c2490b493d7e34d860e95b31494235483b84ea19723fdc5650301197e34985ed20f23d7c38c871f1eee3dd47bc85e90d5a2b14382865f1ee51f1e310809d813a092a32fc7570ba209d432f90930bed1f167b784431ed917f68bc91bc86330c6478f432997ba13d45e643199eaa1f1c0828f6b06520c642fe47bb8b62025c01b8253015641c486c4319820a11047b484431eda09c47b580f308460c647828101236e3d1c5458a7f230e13c423688ab0b0a19fc544919b097917f67b581050f8e0ca42208f6901e6108c18c8f0502022a4218cc27101e6018418c432984e203cc03084231ede431c4528ad90bfa42ec3fd882107d621dc2fb90b10b5247247ba91cf0e2e0db47bb8f7906522b141488b348633025c01b80c70f8a1f0c41387bb10764364055847d0b020ab418c51d38ad2063a8e8c5df0b721a5c30745fda18e17f47b751cf9ede1c8c7af5179a2f211f28e6c54108b5472e1f08398a38f15a40c651c580ce02328b4c06322d1439641a87d08f8f041404587c7088608bc8728f6d1ebe1c8438d91c4a1cb3dac8728f1e8f8f1f1c7b750e581e62a423e3cf1f1ed604143e38f55020a07dc2118f6b0baa471c85d8693104243928e4cf6d087e3da28e3c7170e3a47167bb8f751ef22b1423651c389ea2a2a872cf6d10ee10fc8588f688f8f07dc2118f1f1eaa17f685d8693104217f20edc53d08b5041678f87c700d2041411381da85eb031c17a8408820b1f1c034810503b70244023804111561172082c10503b61f1c7b58f47044643928e0c127022d46fe2d4871f0bf143967b788a521ca3d7a8dec037219d439607981f700be2a1c0808f05012e11f441d883f0f8621ec06385fb04ea1c6438f8f731eee3dd47bc8ac58d5a46623e3cf1f21ca3d5413881051e8e017c7b581db0f8e024c07581011e0a025c06387c3107611f434186148f8f08bc7a38f55158a03cc138805f03ee08bc7af831103a61fbc3e380c7012e040478250e59e3e076c87290c71679) (q (ReplayFast.packedGroup 6 0x370e07e846e857f01cc73982bf1be6115c6e18df3057e39cc22b8e5d08523a3271bc1a1009600a26f9ce6f057e39cc97d8df300621eea6f9ce671b7603e475187b100f2016602b80591c6e03f46f94ea3904e3a8c8678e549d47115c7394e3782c6057c02e80591c5e37cc14280e89bcf47a48ca47bb88ae395215fc05b15b201b47178dbb00b62b6403682bf0f76379c83b805b00ae2af46dd80790f5e208445282731ced379e02d8057157a379c71b8ea3005643ea15fce6f0f76016c02b8abd1b760afc3f987b500f241de0158de0857f36ec56c82bf1ce6016c035806d1c5e382c89d8e7f0bca416474142bf80b601b402b826b01a239bc7178e67114a2af40af87ef0ffe062c34983eb057d416630e87630d321a023ddc7bb1cdd393683b87429c57419c3a14dbb9ce636ec82c8dc49b774c8c10c8e6e843708648664207809646f2102c2051ba236ec1038dbe840b081472682091c55081610d82051c6d46f62e2825d038d4036041900ca2b703ec02d5059a0b243d6006804100b527660b0816313b1416673d81f7011a4036080805a9cf714946fb49b782be26da700c52500b637de032846a9bcb1ef43d94ddd84c2376e28f8163017e013422d4dd980da11aa13dc27b0bb241626eac55302ed36de02792f89b6b14e41d787429b6704fc3798e0e99eb40341f6419182be06423fec15f03151fb68fc87fd05791f2e13987ed228904963e58124981b057c0c64abd957a30349828db2981b2af407b80f51b912af602d8065157a377407b8df6957b03b40798de493b3163c2c88028936f0fdc0c5405b80b626dc0d18c0d21ad26de02d83930712058c0af8ad9136e0a2c98949b795b20e041c9923d04be399c0b1815f136e03a46f08cf50ce203dc55e89d90d2639ba67ac5250a3e14a46f0824f21e530360b081630802011c01449d9a5e6016c2dc930d0d2e435c220860c93af19c414549b780b61f9629285b581fe11aa0d6c4230811016e0b0851f02c606b402d91bd1b6d16ce06c810280b706b4979805b1cde16e40b085b31b6a4bec34b85df21ae014430690c1025916ce292846907020e4c0d4825f1b66093c979805b1cde16e40b081630c3a1a5c2ef865321ae100430690c1087a10546e6802913b212746ed87471bb110262dc85b2835b4bcc02d8e6f0b7206b421184091cee16ce34b8dd48813149432a8468835b378428f845d241247b41068381072606a412f840908020e041c981a904be4bcc02d8e6f0b7205840b181ad0052068c2cf89d70c16194c106802b1c5e3a0c02e874721ea16d473d41ad87020e4c0d4825f041a00ac9828051082a10746068cf51c02048c03e87e5035910260b08163136a26dc63d931d21ad01fe03c87b10f5e209c41090d9081201fc2d9915aa64707dc29291d108d14c862f1860ea63f149428f852921e548f60b0851f02c646f2904c24f23db058428f81631c3246f684c845ca2bb154c91e50fb80f243ec8a250cd842a393272cd0cd015537562ef860c80b737143dd805a9b87370c2178e589b8737242138dc28f7710d4733405b9bc237548de8dd5043217b4292851f0a5243cc904915d00ba016402d8e771c5e37cc70584a90f760cac11d51bd843205840b190991caa399c8f691bc9bab375486b51f9841e47e26eacdb325e60e4c0b0838102c6426412f8db7049e083c8ae8dd5263e1a646ed531f880205840b18dc90d2633ec4f0931d882a00a298dc6990ca54c6602886e0a2b712548ad531782c2013c09653158c3a43f28adce7f1d06456c73d531381fe03a2988c5d30e2e17e2987c1bd04bd01ee102807aa2c305840b19160a61b14942ef8468a3db20b43db91eca617016c03b5309812e03b405553079cce10cc73547fda11e1ff2982c0f901ea3792981c54d25914c0613a80ed05794bfe2f181f0a5fb21fc8f64e59886a396297dc52508d14be60b08163038e06842c78028a5ef0f141f652f5a5ea07e41068dbaa5eb384c1008db6a5e7147c23048618a860ee443052f18c6a19042d252ef8806138a976c53120721d0a975c0e722e14ba6405881ca5cf06940d18288a5cb05140a58028a5c7152c398815b0a66204a970c4e709d6121c28752df848e0a3a96ec40108b518fe31f86330b494b6e36586d10b494b662a5922325af42ac2b652d58b2a162436e52d38a664af2911c3cd24454b4629992bd259f41a42b652cd8a664af4834856ea59717fc22252c982ee4b1e3ed856ca58b22cc80583d3253a05dc32a92c3818211c2960c4870aba140c95fd12d09c61b8c09a912ea57b0eac053816a9dbb10a476e52bb83ba0a320bcc3d302f10a4633f828d85220e1c14652b981b219c414752b78c8a116a95ac1dd06854ace3bd92ab8cde4aaa958d2b11a7e0d4c69852b186b20d2c6ae52af83ba4ab68d9828a8e4b17b439252ab87ca1dc2954c6c10d8635e294dc53f253507be2f481eea54f14c441152a5891e045a951c3b520d54a8603681eca53f195c94ec3d30aa61d7a175c3a503560d6c17552498232492294dc78520d5451e2ca9146a21b1cc437582c3221a1d7294cc6b30925226e44d91b482f340240bc508d8182423294bc563216907162e281c4a52b411c91852938cae1d6a948c1c50b9217143aa52238a96488a91cc6c524714a3e33880d908dd4a363128754a51721242505289819e) (ReplayFast.packedGroup 6 0x4d9a9f0c11927c121c62b383e710e14fa6164810b06054f9e1d18740a7cb1c043b953e38cda1dca9c3d38717ad42163389084a51b147c9468056a7c3028c0b252938dd64a4a13cc2790eb54f7e31a8622a7bb1f448de53db8366098a9ecc67b21514f5e33d867526d54f563248262a7a719cc31153d183720c0a9e7c1a906094df61f2867b051617a499f487190e24df499f53cd8e8e0c229d2c66d27494f2e2b1846ea793191485753c78c9209829e2c64927454f0e2b193c18cda11a29dfd33711794ef6060846ca2ab0e141c69154a77748649dcd00902e9486e90c921b02e9118e28d8462a76f069c9b653b58cde430a846d29d211a37529d9c0a31c5d4ec628c8460a0ff19fc83f53af870a0c0a9d6c739048a0e629d5c655275303047b453538aa64d4a18ac315266d4e9e1658302a74b158c3b8538181c64e029d1c0a3213d0dde29c874284f30ddc13c831aa7430f3c0bb519781ca465a9cfc161059240929cec539075e4e5c0b4537381c24dca9cdc70106814e6606183cf266949869509260a72f41348da4ca5a72e3294667539786ba0d446b2539580de07c29c9c6d7060d4e462b18468a71f2f5c1a98b96994b0d4c652538d871a0a2a9c5c6bb0e514e26208845ea70f0d745a153858c3a09829c1c3b7071a0bc412f538181ba00a2438c1f510e201b441f537f85460aec694537da41621c40378180a6f7028c71b537985762f529bbc38d06fe0e4c7b95375871a0dfc182537381b600a29b8c2cb0d714dbe1828307009e071a83fc3e520fd4db61648028a6d70edc81290430596169270cc3ad0a7238649915369a01605da9b3c6bb06154cee37f933aa6cb091c014536383be0384146536185164d641474ddb8a3e376c230535f87ca1cd437f86f91ee7410c7b98398a6bb1f1c2305179809645e29adc04b224934661e18d18a6b301b40f94d19878234629abc2cb07314d562008444a6a7030c0bb4417882e1b542e653518b1a1624385426784ce0c2a3f3c8830fcd4d3e1cc9043048a16929a1c3b726854d360df8262a697007c0ab53498d6616929a3c5630ed54d1604f824aa68709849a0c2ed07314cfe2b383e70ee54cf633d85a4a6771be42d2532d8a824cb299cc3c120714cde3d583eca66b15440bb5333878a05da998c3df07314cbe0d98e6706054cb6208845aa65704fc994c55102e94c9e0518460a64b06ec11d53238a724af298fc1b30482401298ec4130b994c4e42b8539209a4af2133c38d04cd4c3633186690b494c2e0d9823aa60b0edc0df92fb84820982332c6650cd61692856c731215909ee030827aa5db0e8c976407b80ba01ea44ac05d112949d61e8927488fb16a423e52f9805a4c2a926c3b7249945fe035917e907b13fc41e509b80c2426a242c3ff09090b160cf82c48f37067c3cd480187fa2002228c3fd08a11e861fe87a090070ff440152198aa648628f6c3cd23d94bce2ab846ea537155c8664e37875e38da93ec53d08c141662f29058a49314d493e524780ce446a85dc203217546ee2b291ba9ee3014c7b8523d876a4a6a90bc22d242d44a60299128a46b0f4c80588b30aa648640ba86e3026a1392913c553114e402c459817704ea4a7290cc3d30eb948261d785390fa6403c0b49249236947e60ee911ca3db153c91351e18ab20f843b751bd8a6e4af218ac553201622cc0ba83150eb946ee1f180e70301456e2a5856ca27344e422e5107a20e169439b82cb204945561648e5ca20f07843359052a1f71df485a50f58a9214cc2b650cf829a46ea866c53d0afd42ce8598174824b025c0198124a0c71534398856f215a218c32a900b221e03040bb500d8a8a3a8e32884609cf715b473bd0ab0eb939ce1ee92189cdf159c1f3876e9cd719b48614e67871a0df40d982609cbb0a2c147809b248d39561db9235060939161d192309c6f14e40b54e2f82d638663ec88b10e85382e03691109c0319448574de18ad2064a452c7ad02ed22261f2866f0ed920fe1f391068643170498a431f86420dcc18f47e580ba22923ddc069044e22223d9c54122851ebe0b081631c6d11f62e987110bf10216413840a80af015c6e287e501091026032915a835b39ac73384251ca9021687a8163010a016c05f824d1ce6115c3d78409084636ec23e931e810b102421190f5035a36ec73985250a520214032806709c629ec55e87af08ae031c0b180bf049a36ec23ec2bf1ca9102687a8e7b011d0afe2db8408835b0afc0d685251bee45ac02d41ad835a0afc21f90f51cde11f480687b28f5f058c3d747b39ce6058c70087af84ba02fa23ece01084636ec0808163017e093498f85ad1caa102601e9062857f015c6e241ad80ae10242218dc480ff03f405f4059807a478202bce730a4a0afc02b81ad08d1015e29284691ce60afc02b807f219a38646dd87bb1cce03e402c847c80ff399c07c80571ce60afc6dd8e2f00ba1ebc10387bb045600c403f8e448f5f38bc02e8e6701f2015c7398dbb1c321eec23ec02f1cb9015e733805b00ae2af415f8dbb1ce6378401580790f5e1ecc410883f08fa177c56c806d00d638bc7058e831d46455473f447d88fa39da866c221040d1026739840925f541de07e846aa0c7436483181ae9d47149482c80e508d53a36142846a9cbb01e43d8882723c137ce540812314ed20b641687b700f9)))) (q (q (ReplayFast.packedGroup 6 0x34460be8d1118fe5236a468cd09a230aac5ad4ceb9a223434a1a8ceaa923524463f82b31999524615582b91a1507ce0f9828ea3e7449405f8017048e4b7c0f9c2890bce07ca84bc541212d027e04f91f2a91f1f4c95e548da72e30129cdc3e7029a4e6aa45c4570989522642a84d0a90f123c29554858342069c1825203a8fe480c1815483a01e48c290dc55307a6486aa40c7370731486e80588b3243551fe18185c9060d51f61ef833ea8ab11bc3319454a4d30f7c9345331858e4cc29b7c3050b8a4dbaa3dc233047601a4844547987f20f640c654778a8a19143aa547591664862a39c625213d51c603581509013049c9c04279879222cc4048279102151be032808ca8db1184a35c45b009a4492a34d113001a4492a33d01f236951960be946396e20a645ad54618ac205340c0545f82fa2d6aa2ec3db2749516e3d488baa72f4e5c991545987b61df41fc54438fb2510a63ac3cf07a231d2a28c3db28a1515e62c80a717dd515623786690b4a4bc4a29c5c708b54f7e33093dea8a31df49d2543b81424b92a1bc5672061503e2ef943aa80b40dc1f653bb8dda4e1e24190b38aa242ca9bcc67327754d8624784eaa4670194034828882fb05f49f74d65871a0bcc1304205a70e2e9a0bec17d076e08140d98d65048219441304d6582fa0edc1028367036634a45ea82a716e134a63c1864724660fe2102c2051aca34a29a1c733076e4d0c130851f05fa1d526b2c0eb031a0f5c1b0940526f2179c6b24d299a522d0a949c3c9252534a69b08d28a7eb47149fa808ca6c305f41db8c6f8f064f22102c17d0e6603aca1b8c0d204e2d0c0be83b7286e0f5c1fc87790f0609043998205034e0b2c637941726c20a142f381f3003a01bca288181262a1464a298260a6c30edc1eb8733273e090488793610b2e503aa29c2cb076e06fc17993150ea931be120828901ce31baa07d373037a369605e825e98df31bca0182b91b4911c61db81bd281d08169cf8241076e0e6402b8abd0c4a098405e81a1037e514c10284710435081682990e30409514ea29806922c207caa29c0570c4a147c0b182410512019496e8028a89f0054013812ca86f2d0c0be83b7282e0f64a1b544d8bce1a02a1bc3f90f0634a2a08c5630ee21dbc339933aa77719e496d44718bc611c29dcc01703d94df62a983d3058e0cfca2493598dc604d49dd4d29853e0ae469451ff842a08641008f82a3fb195494e51078dd24572842c3af204505f60be9410a103178c11d417d82fa0f64a0b4efb8c921a92733d2830c4616926dfc3d30aa64ee494e417d82fa504231bcefb041e3b420bed41702fa50dc31b836706c235942f394049acb057c12091fd26b207cc9b08181003a514473385230c3a4d0a31bc637282d35866b286e91ac1086e10d8dd1042e36fa637c2b918dd399e88390fc8c6f0edc0be83f9286e068c1208bd902be42140d98e6704c225e431b90810f1142161db817d07f250dc842815f04821cd49be902723fe4d64037883ea86f50dca27836102fa414c33f944ca89f0edc0be83f9289e414aa28c3b7037e193c130544f8cfe19c43c4544da89a2f6aa01c3d3280551365cb944d165550c60329430a89b0f2ca01544b9db6080c77d5449858e0cf2a1bc17d26f30904a06417da6f205f45d353eb875e4faa0bec17d06ce50da717c3af0a7238baa23d3971c6d510e4588744a8830104046417da6f205f45d35427a7021fea0becbd902fa399c5874dd386de48c20bec17d282d37066e082171ba5505e075818ca82b1464237447188e2183a9d9c69b08d911c61db942682fb4ecca0a82c7282e4ecc037817b02fa07c42f38470a7f31b5c18253b397b203aca1b818d1cce4fe460b4e6783660edc1d78e67249a0c0c35d8119236a41348114e678a720ebc1c68e67206a18949d953f9a86e06cc11893f904660edc1fc815f2882510c9268303275a16eca23801d0032006c032812d107e1b343c486010b49511e075808f0c1651161538bd4a887057c0d3838d07220b2473390350d3a1e242b3883f00ca026c0148459206151060bd943f82fa11aaa1ed0e30c1e50ee2f08772a87343248898264a86f2dc414f8b42a86b1bac8ae543380ce4fd2a18c3b7098e45b404681bd060650be1c6825ea7f306cc1db804300824fe2a16c8b30eb550ae2ae8468a85315843845427837e16ec18254258bd201b40f8542380ca507c04654218bc21c1a93fc3af20461f6493f541f801e03a2a0ec55107a647b409f93b8a8370f3c9a9541987a2495aa0bc3410bd207c403687faa82b07b4950806f0ff5504e2f291470e0d50469bc8ba6a81f010412f540d81ce0a22a05c06b2191500e120828920a6030432a94031ba939560df8e54a813019c0328180a60b01a40f95085848242143c451078e6e4daa804d00924e918de9828637220d501e11d8233222301a488846b580d21ad2a02c0e7221d4d4e32b93532807402494e5269829249a29bcc3eb26f14f5e1f293d6a7ef4b948dd5379a7ee4de2a00c54f24e94ffe0758192a7fb090484253fb87c64092982c64326094fde07593f70482064c842c3e321094fe681a838d06054fde1518b70a7eb01943fd53e38aba0f8438093e2a7e700340f653f18b0a138a9f7c0eb03294fb61ee8241076e06cc1b181dd04c2414c34b8232a7d7408c8da93678232) (ReplayFast.packedGroup 6 0x5f45c28279161d53b605e80b50286509aa75c5890d014f163d98bca84f309e4112878917b22f5c81d88af0f5252bc71b93c5178153a61668340a9cf028c12f42e5874e14e4172902284f32c3c11283b329b60f641fc834917b60e9c0ad8bd7172e0b0c5b88279114e40ec5ec42798e621bac13c54e5878e538e1ac83eca9c319143a654b3903222cc92b52658dd64992112c22516b5359e1e083c71acd0a4e80588b31b464a740608292a63b182c35442938caa0a4a112c22527dd49961e6834f058605742a9921922ba443445c80c1047a202c9328288844b52cc11287832639518e3568706a6cb1ecc96a422581d60634a599463263a0ed4a4e8b430ce24d9411286a6a9bf189495154dd847a073414453e587c24f92a6dc3d506ca0fe2a5ec6bb297953662a2864508c151b62a2864528d9535e3ba8e6aa9ab048c5e054d38d5a4b543834cc383ba39cc146838d19854ab61ee81dd06ca534c3f088bb24324a7437186552559534e1b283d30aa6368c0ba9473818204d49c6d4731ce505ce0b98135256a47e43b1938ca8e70e348fc5263875e498a141c0a328e5027e141809ea9672f645878b5b02fa2e14a599322a9a340ec5eb54cf83ba46cc95a817b1ce553365eb834f172d4ed63be93b4a99707a414454c986620a22a63c2cd07315316120904104c2072602585bf0391530e90d88a72075530680588b324360e3484654bf8482412c45b87dd211952f60d482e6a97740ec8239256a97316fc13154b78d0a1d0aa5ac62508bd52ce5eb94b18fb222c481d54af874e14dc0918168a47314e40919238a95b206ca55c3c107d9412e1d785390fa6403c825508d87a64232172c7d50fb2201c45882e50e8606a43128260a6570f2c99554a98d824e5aa53c6bf272d52961d785390fa2229c825ce3720961d0a91bc539246e499a4e2c24107c62712a51c7d302d13dde0298f76a4c71f4c807902305c246d218ec13f0aa20c749318174a943480408891baa93f16ec36c549d87ae0fe2a4dd05d05d1510e29c83af288638da8e7c26504c236a602591ce9b37083c1068ee09b33012c02483029ac336646b08d669b3336646d486ed1b35366637586f31b3151d6a3a8818a67b19d499e549991664a020bec17d27dd525e006812ca92b0ee49b78754a92743146884ceb860e013c182417d82fa33aaa48c04304615236244852a9f771c247dd54818046005405f54658aa60f4c0ba4dd587721b4c2a187549b470f4c6ea417da8ca0f5c0be87830772368c1fc5461883a04a483d545fa4362062a2bcbd7178213f45da54479166499a9c7d38f174d4e4633f9390a85319c423753f18ace039c9e8c67f08dd32966528ba692f315749f8417d92f205f29b2c0e726c94e9e32a80c1051925e66d18978a6cb19c41464da386ce368a9b1c503090e4aee208907aa50f170432941c183820c220bec17d16b60abc5d3523ba77e1d7a661c763198547ce0d281a30515455e0f4928700d60a32869c55f0ee536ae94e83d30aa648ea6d1c17d16b60aac5a14d11860651fc0e347618de61d82669c73922ad330e140833e997f19dc33e85a4987b042c1834c0f9b46449255ec4870a06295e2a08411097929562c9865293bf22cc8fe87310796057480588b31baa0c5c0608811047a0a3a0a1c149028600a24e2c0e7237607cc037828892f303ac0ca946502fa03ac1d88abd058e25e4a4891f9138a0acc61e8a5714aa1aec1838305009e042c8628c0d031a4dcc9348e73072a303a4e2c3d7058e077419f91f907620fe44ef87890e6a1d8c37c86ff0e020a2c146937702f606eca3f9247046125e655e82c7076251941eb83f90efa517c155897914b629746688dab03ba47e49be8c7321a649a40bd8143060e0c14739804f26c925e61d8946507ae0fe43be82c701d630340c690d3060e0c1402781a112f2344432a866b138a49a40ee91f9067e05ec0a690c51ce61c141ca85a1181d27161638cd3138a30146678cbf2412049c45b937310be51846614d11858e34444e28cbf024e4dcc14692df03d200a24bcc3b1058e0c140d08307009e03ac0c68c0d28ca4e5ca46897924d247e468881bb218a199439b8c0ea1a71aeca4681dd23f2344419f814d158934468fc817b25752af655e8ceba63a517a607c3d70762410c1838399024e4d9218bc3cd0aa6486418b8174957b5194338945f0556303c1d8946507ae0fe43be8d11157a03ac0c680e707ae0ec4973828f051a4b7c1c6839526ea0c1c0278b4326c607840dd893f00523dcc085810f030250a435c4cbf997e1afc6674c0f876251941eb83f90d761df46078bd90d764e5c5874c0fa8ca05f460780ed19d64baca2b4d11876251941eb817d01d6028c688945929224f4486986bb1b46449433f828ea1a7303c1598c3c9a2303ac0be83b128ca0f5c1fc8d111b46449405f91f325ce008c0b1824725be4d5c8698788a63b0acc5ea50d38d361a6433281bb263a434a9abc73726ad368e024804b0611344605183b128ca05f407586bb1a22303c1598c3d27a2368c9d353d1871a091c05f804927a14e9e1d883d707f2511c11d82310d3a1804303869b03460a3c3119125002a01249d385a4a88f0f5c1d881a105e617240dc9125017e0a3c0118163290219926d1c3d70082449405f867125bd30f66d193971879303e6879447181d)) (q (ReplayFast.packedGroup 6 0x35bc27a84fb177d0bde17b9340a3971cd416391caaa3b2cf427f8b469adf2f3c2778bc49adb35bc6b984fb1ad94db635f889a99c316fc8b74c8b80d601b4a244c798efa2b0e2b48194955f14c49f34aad955a2aba55cd04326da0e62557cac315722abc63c4ac399c2322c1558ac2aa3316542c486d6a7f306840d393f8aa2f2cbc27d8b26a7f3168c2c893f8aa1b39141d19038a9cf0f3c9814aaf852a0a645574d6f89ea13bc6b754df96be13d45ac54d1853e2da2a66c83d179e13cc5dc5393860e1ab49c9525b82f64e04164925aa72751fc9c954b185460ad459a53c5902e15c2556d293155a29fa9a5ca9106a62a0a949c2a3055e2d32900c54909a144ae00b934a955b0a5c14e8aaca21b16842cb870a95730a7c14a8ab8a11b22cc805824107ba423282ac0bb213d3ede237852b091232fa60bc5a10b1e1b723cbc5430ac61e5c3a6906b217a0dec33c87708637305c5ea831b02b24a4c5a14c1797b62c3c60b83b3221a2f547db951903060c6c895873320aa4a4c1eb80d904820e640f98019240222ac3a8512ba5262f64a1d8b2aa21b0c6c5a14fb79f6e2e120e2cf71038a44ac22f4fb7aa320f547db8733076a0fe460b831b17aa2d0c82a910d25270a845b8510d81b2545a82ac51f29be36ea7dbcbd52a32305c587818316562f6c7db8b7128762f627dbc55324ea22dc80794d0982f2f5418d8b43055a2d6a52ec1eb0cfa0a3218dc31b02b229741ed834907f20ecca8e8bd494bb29745c24377875e1f4c8078e3706ee028ca664a5daa32060c18d856307b61dbc85a86790ce6056460b8a5d076a2c3c5cb82c3127624fc5eb81330a860b045e04a5d97b22f5452e83b32a3929765ea8b7116562c3c3718b971f6e0b0c18e893b127e2f2c5eb86f7296241542d28a5d047a06dca734fb785362d6a60bc3db17aa0d94a6d83b507662f6449d893f17ae2d6c60b941085831b0c1604c178d8218b47dc85c11f6d0c6e5c28bdb182e54645ea81832a1a4f14a8f831b16e20f5c587950917ad0c6e2a982c3079a0d245878bd7074e1bac949910d22ba22e413b880b0635547e0c18b2aa78b0d945cb4c17982e54649e28b8517b60ed41fc83d7077e060c5ea950d0e622cac2a98b7124ea22dc45c88bb10161f846d18b9705862f5c58786eb069e0e9c18d827706f14f165ea8b8503064f141bd837f076654745ed8bd916561ac44538b0f10ae2d6a9e2c3f907ae2f6c5ec8b2b0aa64f1493a8b70a78b0e2c1c488b71176403c3f08b9724924cac9e28bc0aa3b2d6ca8dc29b16e154661128a8c982f0894a6d83d506fa0dfc1da83b3151a060c60b950b83ba03641444d2da08e1d0a60bcbd51a5a2cac5ad829b1a5e305c90d950a9a5b34b414d8d0e85d31aec174551784820c8e1cc8323051154562dc9056a9fb172436c4d459a8a53f46a84d458d823512a0fc065283e023aa89d4712a23007c00c80e8a69340c49a4852aaa1f069c012801b02a60d1a169c2d307310c761e5831c82db0e9c29b816caa1b056c0ae8beeaa17229c42b5509874e4992112cbd50572089277ac1fd1de91d861e68760a9830f74a604d0b999a06ac6854d458d7e3512a83c14d237554161d18742aa07123429554ff847e0e941bc547b8b121714a3d42e982320ba29acc3dd03ba0f4c2a991f926b20cfaa75d0570c3a53aa700c3bb1c014ba616183c129564ba418d4da5836a3692a4dc3bb073145660db823285830e9ca4d94ae84f345649cc4225a7de505c11282c120fe09e2160c2c104f20894a22c77907663802160cb4304f20894a2282c1161d53f63618d9085830b04a0b54cd8c4a098a910c3c924410b060be8b8529fe2f645b8873507660f6c0af94cd058208f482ac72f074e056c5cb83c905862054a7e42c1874e2f5c36094d120aa0b02a7fc0a329fe2972a80c5630b4a4cec33c8772a88b09e411283b329b62dc43be9444a9ff1f64a7ec8b129a353445ec54d5a096206aa5fc6b7091e0b4a13cc27917b552961a594aaa91b0eec32891cf207950ee1eb83b3297d09e613c8b42a81b0b3c19f53f783ba0f74a01523b85860b9a827c1dd07ba414a811c3c72475352ea79875e9a673cac0788ef684f309e49f74a098e6e0b441cc427984f2505a358d00b11664232172c38f220909e6587817d044a09e417283b302be0f5c12087330732410c827903d0d621b741d9904f28190b961d9824102fa0b946a88a0b1412529445994fd204634cc12f91ed036a352c8dd80e72875408e05a80bd1412282ca7e8d3323da4fdc6a542e58766413c12082e514ba028c12f81a1281a52bc1d394d520463642a06c93f2919297671b8bd885cb4bac1724a5b8caa1d62172c7d5100e0e9c1d982410f12536ca668b970586296ca6a82e505d236443618da694b70ecc1eb878907f21f64458904f281a18941bb8a5b14ba5232a06c3b307ae090497d821d281952362a0815f0aca039c8878cbf0e6e5232a7ec24101ce39caa7dc39d29c91d862a7876084f309e4a0b54f98fa652baa7bd4af209a4922a7ac6490d5153ce1d788b7117a4cde9319336a9e306840d1823284f309e49f754ed87b20dac1fc42799686089413c94f129d9526e091949aa9e30ecc1fb8e00a9df06d405e8262a9db2dc41ec83b307f21e0ca2244ab82be1ccc2b285450a5640c481e8651091612aca76906084f3) (q (ReplayFast.packedGroup 6 0x342e6858d4caabf14ec25e41f1876207c41fc555597862f5427c8bb690130f342a58808a92f150425e40198032525aaa8c0bb04c5548e1da874ea9c71e143a850118a7614048084267876e06cc13354b5814652d2a02c5f106aa1cb29bec3a322b63b64432886f201e1eac38ad3e70e2a0fb28aac2cb197e45523cbc56702be1ccc3cb90c31cde192c31c8679269131be1da8c6ea6bb42ac2b853258a6629da97fc6390c454b2632586cf0ea94b161e99256a4a30e74a7152278ef242fa831c54909ea15b278ac3a702d13b8603692fe9cbb0f4476c4e558726015c312838104c90bd61e9906281df03bc17a4e4da3e6397261ec553258926461db9250819701ac06541178a623932038c0710ad2045c4c880d7259128261d09404932315a40c7807187ee01c231ac161141101c608b80710c6a15a43c180bb1ca918d663c85690f1a01c408b86350d361a6433186690ce231e405d818326160edc60786550206098c13280c101a612a41f881bd037e3b4c6048ee1071a0edc4c895550b4a30f48814e55aa46040a31ac11708da03f431a869d1e2930f684e94490d5a30f231ac84300e108de2dd8e5480e301c43c181170ad2548c03887830ad24b22038c6350d3601c411c8237013e045c06b8569031e482c163811701a61a641d883d501fa016c1cc8a018a3a11824c8c9911402539c4d949918ff60f4c1e889908f8f0f0c91342378c6a045c08180710d364c9411b8c790ad21f1c3c64f9382d630ea3e3c6710f8e1a641d883f1115611ac96e85251f2501c62b48c7900e21e323fdc54b0ff615b2964d0a5031d3b86276844d2a3901c608b83b10c6a1a6c34c856907e201c477080d3013e03f402d935d08993b8603886350d3615a4226844908225542038c3f1022e060c1d886350ce21a6c63c8071018212a4769951d1812558c77092c90ada0b1caaf937d10ca482462840718c6a19c408b81030f8e0fc40c183b10d3222ac05980b908d64b7429185250aba0e6455c82c724be0554038556f977a13cc5e955678aca035c2374635822e11b406b91d3022e554cab3862500ae11b406780d301b21e0c1d880fd07e2410c31a87c9268a10049ab8ab925e2014420e80532a320c228c5c4ff231555b607e8460aad70c1489b8302aad30eb43a0555598124b26ab18ee12aaa0f4c9645567822e11b407e8f14aacb0eac0b555638a961534629556186f60d02aafcc0b26fa2fa2a02d40502d5557607e846caa9716f4aa5555b92ea260c35f897e98db152c2a6854918d955468d38508a6bb198c334935d26ae143c9fc9558aa9f148c2354117822e471aa42c4b523994d763388541239a4d7496e84b308364d5ca42930c9557152c2a68aaaaa8f1f4c71b80a3076e09941c69208a00f482471b838d200d43761e290dca743030c9d05541aa42184a75cc0f101da03cc75c55318aba138a75ac0f901ee3ad29adc017001a02fa7c9d35726193aee5f284ff177939deaa08a869ccf084c0fd8f92982b16941228e6697f3551477348099cee15ba3fdd25d10c5119e2a5928083e30e141bd83048293497c0f883df02921fea08bd0a50ad20634a988699022e2fe41db8c0f0a82473496e841d1011045ea988c790d321a6c33886690cc62fe4561878307ee4c2c25484670ad20fc40c68ed326160edc607856902f629ec08b850f2a3a553c7e64117a89230cc2b4844d08925564276850908021054165848d284e13ac08b86e302323052087c10f0259303e0d0954697f32fe4a9886992aa12fe62b4818d15861e0ca9c83b127f20fc4a98809f08ce198c33486710d361a6463c815f02f64d5caac935b047615a42878c3309523b4ca248a7b20924b84a8e8bf90d76303c75d55598892100420985a4aaaf0f1c8565555989e312496c8c52aaa7148c23455518a8211848e6841d2249553e07c8ee6aa6315a48d0818ca4b7004416481271a212026404925aaa5354c454351c189164702998c2cb2a51393e0af93309b83370410a82191c9d553620185a10b2e1c1c270554b809a1082aa4c3a102d55516aa28fdaaa8f06941305545885e3efa9add1eb26b6117aaa1d1eb08bd55062798a8aaa7f189402b4f158f8a1182779c3d326053aee75d8ef301ea3c52a9ec601211154ee2dd85bf06093aee07c80f71d7554e61fb8ac2aa6f16f421051ff86ce1e326b9c6eb0de635ca73dcbc709de2f4268ed0670e8130568ff854b1cf615b41e883cd10ca34749048c14a3ff2c5c5f38bc924fe2f92770cc9729ce314a6b2c3b71ac932161fb878c952f4b6454b4c0787724b6c3aa4bf9990a152c2b6886310ca22cc8078bf925a246d46414bf997f2301ca0c8c02990b302c66f939719093b662a58e7a9da747fc76c8203042e3b4a76cd1ff1db207fc77055358a8a116aa99c3d307962e7a11bc1a1034608daa90c1a12a4154c627f8a90aa5f06e402a552d817200a28e0c2c9238130262988533181148562e29214aa571b5418255298d9a4412a93c06d24c1470e7b884bf060212f2007c00f001a03a2257d1c31521129e25784a6a69f0edc9a74c338a6214cc2978c32aa4b1f4c0b54c798cda31e4236552381ae063aa90c1a30461547e305844ca4c3158c930847f07c21dcaa06c3e10df2503263ccc7901ae15a43be818e98230e841cf83a318214b1e2a692c702e94d0627d8b0a9adf) (ReplayFast.packedGroup 6 0x7248ca85cb0802000439c83950e6e148c1c5852721fa17a414784eb00de42640a381ec8bab08242ea80f90d261fc250cc27310fd1a163429164912b01947824885842e392a391c68504a6459238ec71d0e46394243fc20101ea01748ee487781f65102436c3d10a623b62416c5df2aa51fce34d95528f6343f4aa946f58406085c71645f5910a1972110c7370e6a17a41968706843b013c8f24079884601e48f581c9800214740e440798002147403c81c988ba081c22d40798392087403c91531b8e39a42198e6c839308742df842300020e0c28e87330e6a0e4429386150c26177c1108207039217d435286f509820c1c2be8c848deb087421180010b7e184c2ef85e10bc6148c1c583910a4e0bf4259833f09c21bd474045f5843a000421186150442081c205c51d08b50886000851d04423dc422e4221872a0e0c3248264843b39c403c81cba1e239a203cc07902f30194aa74079884600048e440319cae39b42128e68800300c403c82210002371c0e58e70806339a450c8079043a08840fb8e471ce203e434980311cae46542f48e810e3247a42fd403180f208847388a1901f207dc2d58031105a4362042c7370e6a17a438240799c62000403c8dc680f7372c2188dce80f301e4410887702f2175403d81f7010a07642d48e7c83b339a421a920680f305e403c81cb886a39a2042c7370e66072a03cc07b0e6e1ccc0e581f702f201e4042840b00f2395a042ce6103ee01748a285d503b20c3c2fb86931d2211f42fa80310fca0a9cab880850f6117d639b87351cc6412472f407983ee01e42fa47f18bee21fcab845f580ba451473c407982f207dc03d91950bca42ec39b87331bea3a04734913b01f2383403c87b510fa11f473e81cb85fa53f203cc06b00ba464c03c8de3005a026c9068e0282f301ec1158e7080f7000403d82388263136c8bf407b9432391c09880010706148c1c583910a4e01ec30085e10c06177c19f81790bea138425a83f9039517d61c1838b0e6a17d41fc87f10fe6357c6ac86e91d651fce39a83531ad635cc75947f18e6a35746c48d7b0de63aca0e5c1cb177117d639987350f121e2c0c3815483972e441a98ba082f30e441c5833f0a46149c0bc91eb1c623a042fa84c909c221b43f84179839612d4743407b834216fc50c8e4702621ce439b91950b4a395c018807b085239a203dce31026a07dc39b873500f61b8c3828707029a0c3c44a895b11fa48642a9817880f738c474091010fe61ed403d4a198002371a3f8c4b31cf9102e02e887d0f6a102a38bc4b30dad102e217913c82630e441c5833d0002148c29382390262102c2ef84eb1d020e2c1c8833d0deb391c2fac39507160a2c39a8e311cf20c4c1398d1b1a2e1ba468f440b83420e441c5833d000208e42df81310e721cdc20585a4896b1ccc39a857d0f11102e1c8838b067a391c71885230a4e13ac70687350622289c50c8a210dd23a02114c6f31ca638fc1888e10839739b472b842d1b8d04c639b8735284100060fb821f0452000409881cb0dea13a421184b52af20e441c5833d0e6e1ccc39a8e471c62383472b91690b56208443b840b09921fc470187170bea1c7c3838e7d0b1212dc36b47178e6e1a2474391091cf11bd60e581310002108c114821f0e2e1c3c25ad1eb227e12d47238e311c1a39f437a8e028e2f148c29384eb07220e2c19e8e6d1c8e38c47068e81081a0c442668d62881b1c5c3918e52839704c40008229043e13a42118045081a1c3c8f590d509b612d40e5470f9cd2109c72b41cb808a0e541c183910b9644fc18381cb24860e0c1c8830707160cfc7238e311d02380c73e8e6906260b843498d34881b103427445b59cda10ac72b44e99cda10c4734440d884614342be8e8688171cd438441d78a4616d40474131845a39c201dc06522f900061168e71237e208411481f70002560c70685d500c6391a000c21f2af246fc000958303ee20840ec830f03ae09ac85d957d1be90006abf800103ee087c11491bf216221e441388212b06560401d813104e639e42f291950816395a098c1f703aa0c3cabe403b872a1cdc1c5873504d60a2c0ea85e5061e46543878e5709b616ac2068e6d092a00ec2748e03026239f2ac1c21f1c6155fe10f8229237e2084abf8e312b0342ec6fa557f9c8e07dcabf826b1c6207541898e80aaff0e441c5833f2afb03fc43a557b8e321c5c72551bf90ee08a410f822d03ee42c473851958e721cdc0d084010b961692858d195237e55e472b957b216155e62ea8e30a37f1ce439b81a10802172c2d285cf0bca46fcabc87230bf655ee3498e68aaf3394c38b85fb0d2639228dfce471cda46fc89f8e7ca32b391c7188e790bb2429c8ca91bf0e46395c73e913f1cd939862d585a91cc1538e1da94e2aaef177c2f382348c23177c34d8610a9930e34a64537d878e14c49be55758cae42b2452c479018622929ebc3ad0c5a045a909c73527ad22962a68531114946061d9904aa1371f4c8078817113b22748da4da986a652aa3f7c2fd1b511f2e03391808f7f1a2c3e54581806a093c98487bd0f7e16043f492128f7b426c98487bd0fdd20ee16e82df1e891fd613a81ff0bb2075c3fa883aaae73f1c7ef84251fb1464e0158201232555c602e820100f1558e2128fc69e6b0b8c79a53bf89de43d26a6d3bf2501))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc211801d002a10047738fdb045e08b41138fa1116a3e2c047894d820203fc78785811e4920b6416893e926f10bc772482d880220b42b848e188023ef4206842308023efc4708fc1086a26cc77148e188023f1c20684230a72165c2c7892f0c1a424c771869d01f224dc0518e370fa62194505894d11c1282e200840d1f8e163c21185970c1a1a7449b80fd08023f1c2c7840d0846165c9d9860c9367229407f840d0846469c286494d8ada151c23449378802117a497c58f0846165c30688df914a03fc9d947b5881a108c00e8015012210343da88de91fb3b8c2128ee491bf3b9421185970b1e237c21386131dd1237e2008ee28f6b103421185970b1e100449f87b510ca0c9c2b88429086a184c7e04327885a0c9a3d8c7b12109232e16383b724ed229600e8015011d22560ce819f06f117de1e788a4881b103449f84978bee125c38ec57d0aea15e474a8e972061125e2fb88df11961c7424b889491bf1c7444a85f711be125e24b892e91bf15ec7fb48cb9d163a242ab90308e3b249c46585070e39232e49f840d912a17dc465857109da125c206892e9197100441648958bee10047de487b94b214e439d858f0b421004470887b02fa53dc41186d9147222bc26187a9023242122fbc5f7124d22462b287ff81ae11aa2fbc5f70f6b10043ff45f790ca21fc3da84ed0a7217dc28c893f0ada15342a588fd12b64684235866d01ae251c23c88c48fdf1fbc2b647b590fe1ed2442c3c707d91ed63da893e90ff14f42fb487b91c205f450547f18aee15ec81847b588021fc43da882d90ca1ffe3e9900f1c6e52d46da47f18a8e15342a587ef0fe24f0c977954d029a26ca3f8c5470fde15342008445088e165c2c787f10ffe022c30747ffa5de232c0bd846a8fe311e44a347ef8a9615242a68547133e294c234846b0cda035c522847911bd1efe4a684f5126d1ed629c856d081a24bc27d894c8f6341346da471d8802100c29d871d097e1cf635d811927391c7620084032abd187e39a8559206117de20092dd08ba189424cc0a31c5d125e24c849b2739103620084030a8212f48e6845d0d7618940519442864f10042198fbc85fb0c9c8d442bd8c3a187c14741d5862609cc0ea421d8b5a17da103c3ad0c5a14c43a141c984163eaa04ad06b0a7e063a02ec53f29c500b6128820b035d00ae0be8ab4800339a40e4800100a6148c015805d087e00b202ec1c9232a01742f2955280f355ec2068e9c80e70ebc81c8db480bb025402e81c9232a01ccaa985e70de901ce02e809500e610341038001039201e42088cb880e7000402e809500e63a6474e957b110a1a4c10e8cd51d361a647504095840e00ac0e485cb0002147429380950fe1087632a9552840f07242e584010e721cdc3d895530392172c01590e700ba01cc8ca80011ee2148c39a85270bca13841038e991c6a3a7432486930406331466c86e919a9081e29181c90b9600ac8738527232a1794270805d00e600047b8838b0e6a0e4410382bd1c0647ec10e871d067e1a4c37a8cd5198e32a466e86490de63fa2103c1c90b96017400084010e6e06849868206857b148c0e485cb0056439c29384e100ba01cc0008f7107160e4424b849d1cfa025419f82bd0c9239d215ec7330e6a1a4c37a8cc5194e336466b91ed208e1cf2103c693198207661018e3080bb00ac0e4805d088239c202ec1c9005600040298523005b37dc048402b80e607242e58001005608746e3805d039246542e78079000239d47388e03040e177c2f1802d1bc639e450c8e3080bb371c00081c90b9600ac10e8f7705fa01cc8ca85cf1ee2093420080790e721cdc73a8e7d1c06081c2d4802d1bc603e410c86930baa0764718887b10fa43f43ff87b51cf20af498092f904d637d4706832b254100ae6e38073000207248ca85cb080201e439c87370056178c87e85e91b8239d47388e471cf23a0410387191bc64bf4853402b81f200040e48f71049a46540158e711c8e38c42ef821500ba1efc73c402b80e607248ca85cf00f2000473a82071bc6391c718802b0d2621fc02e889104e63a042f28e7880e701cc6e3800103923dc43128395070609940e4800100a6148c44a846a8bd7138c38440738c4a01cc0e49195105a07242e584010e6e068498686a280e717ac039862503924654348882d089a07242e580790002147429391eb196e11846e087ef043a46323f8c21d098117ae07c87f10d1a072400082190bd63dc4312839507060994aa780fd156d1fc60e487f1087a39c22f5c1c90fe210f431291ab03921fc42f591908fe3072400086251ee2147423080bb0bd6465403c95530bbe44c435480f90d222b822f5c625039246540008f7100a61004291851d0342118405d80b50bd647aca4284b3202228842f287f0944307240008f710a3a189423080b50bd647ac1c184b31eee0e44a428307202202ec2769195072a0e2c51086e30bc20884351828b144d28860e480530802148c0d087f194424b822f5c00103923dc428e862508c202d405d919500a610042918527034217ac3f89552944f1ccc39a80f90d222bc45798aed10da2b1a3f8c5e509d64b94035867d01d117ae0e48505087a00047b8851d0c4a118405a80bb232a014c20085230a4e06843f885eb0bca13ac510d2e5031917ae291838b0bd6136c0c0818c8fe3) (ReplayFast.packedGroup 6 0x1c7638e8891050e19fc46248c78182028c08148c5850e231449f871d128e1ef427686550b2e163c2b1846b0182231c30680ff1a3e25bc4f989990a66539a463c93f09da15c42b1846b118e03fc6b548c790d21e9c20085ed0d2a18948cd48c58e3a0a1c3de8559003a25fc235471d8f7a1c740ca88c5050e251c33f88c700c6269ca2289fc934f0a9c4a348c792d20a9c463499f850e1ef44cf8579194d267e2ac846b003a34d44bfc0fd0af2016c30f48f7817641b2143c9470b2e16743408e350b1e23dc2ab853d026211ac3128287050a015c81887330ca63314a0187e691ef23dc07585970b3a1a0471a87bd09da195449f897f08f203ac2008dc50ae2218c459929d1b9e33124bfc4011b8a373c3f348f78b2e167434087bd0caa38d42768401118a0364455846b08ba15742ab80a3017624fc47b8a71134e25fc1e985330ff523de47b8a5313da261c87a83ab0a66549443248f7933e0f4c3fd853311ed267e4af899f10be42ac87a4a3180020982513c3d30ff50966200840304b2129c51348db8756094c0b547e78fce29d23dfc001072a0e0c13047bd8f7a38d4448802d08021efc2238a3111b60a9c4f947bf892e24fc20187bd0aca11ac0bd95310f7e224400e80150802023c0468445044e08bc0ca87bd0b2e167471a86811122125c49f8e0d0ef23f340e9806303591ef624b85970b1e10043de8447088a183c045818c9c6b1594708c0e708d538362018d350ac60f6c737846b07f205ec1be9531067a44326e7c6512a6937162ce858f0802520422e845f1ae715143294d6b880211223f7c7ef0ae1358e1e5813f270d357e031897a9ab325a403189fc9a6b158c00e802321d211a2473cd3511ce11d45184d3588f211cc46d41d383a625ea68fc4011a373ef449b8fce9a2f06ac0634cd9a1720fb266bc05722f5335663c93a4994f057c6534a6d92fe018c53641c9841e0722662c95f00c626b20eac36103a9330e9d783f8998300048144ca78e6a50da642c5370d8640ba579c3bb0c8e1d3a3f1c5450fc52bb6a57884d09412b1e3bc831a956f150c3c1864725452ad632392fa94b31e0c4304a39a03e4bda505c3c714151f0e1b087c2925f0ec44974a278a861312510c66d0d49282e1ce94b329c90c76161834f0dda0c724d9c4010ca202ec830494da06e05a2497c2c706c20c1a475c2c706c223861ea833c91bf41a42b848b5916a151445248cf87a21fea45ace8720620e043a888a591ee1ee60318952806300c428387b89103290c031897490f70f1c76c482d90ca1fd68079248892f14f424b47e388024ada24bc4970fc6155c03f869b0afd125e24b929a8fcf018c4c3449780fe155c23587f50b3a165c3f3868101ce125c3c2818a892f01fc2ab846b0b2e16743f3868101ce1954060802d12a6125c4c38dab12bd1fd63f185970b1e1004306860f0116111a3f8c53f0ab21ddc2bf47e78e6a1f8c2cb858f08021dfc3f8860d0c1e057c223808b03151f8e20084450f7b00b449347b9946a018c4b747b5a08e3912391c55509c517664b68063145d00de1eb90ee805b00b42ec84230b2e163c391860d005a108c01b87b50bb2237c391402d8bb200dc211801d002a109401680908f6b1004ab9472388023f042188fbc8d0b14fc2fac5550afd176601b84011f7e17642fa8f8b044e1a122fac4011f7e1c8c7b685d903ee00dc7e684271fb608bc7d0894d0be91c8e2008fbf0bb200dc11686859fb6109c7e6461987c2330a2fac0150846007404780368bb300dc211801d002a02422d8d3c5115d1036aa28437085a3f020eac3b128b100de01b81d4864f15143a8427b91ce23bc31688ce83ab3b9c2008fcd08523efa0e9c4791122231a0d7c20712c906b6532847911dd04c629e92dc80ff155c2344063881a009c018c403006215f42ba85791d063a1c2954031880200c40d6806280631004018406388021fc4ab94027881a108c2cb858f08021ed4013802d084a10c47e0860d08021ed4013840d005a109401b84311f82089c7c3822f1f3a13b4ab986830d361a747e28fc30c32074c79180ff10f613fc23a88ea805b00dc20084ed2ae63ef42158fcf045e08b41138f9f1ed63e2401e85b700c63f4c13985d900fe1a0c34e8fd10c3200b42fa87e280ff10047de842b1f9e108c2cb858f0c19018e2008fbd08563f3c27695730846163c8494037864e100447e40278f6a07dc20684230e76165c2c788e1105a10a421388b5006e3bc4774860d21261a0c34e8eed1dd616c40138ecd007a09440d787e722c9009e2d886190852109c7748dc71b8a07dc013801d002a41c41158ed51dba17640e98ebf00fe2204410806303aa3b1c0988eee80ff005401187230d0a3adc126807e83a701843fa4037884e07dc211859d0b1e0074452916b01d603fc497822d043e3c9c7888fe71f1a025c13d80371fc6074c126825326363f820e9c27100c2165c2d087bd2612176c3dc8fe510421d8c0e9830f0e0d24be2138423114a03fc075801d22d607dc505803d0b6e24bc1138a20925f109c50589b31f1e24bc7c64a0b9ede24bc7bc49b38846229407f80eb003a45ac21381f7007a16dc4d98a0b045e28867938f11012e093c50cce5923a9282e7d1892f1f4d26ce21188a501fe00748b581f7069208cc4978f290b023c4a45ac8e1081a20b421384290f6a)) (q (ReplayFast.packedGroup 6 0x11f623e896e92eb05e42eac51d08b916ae28e85ab08ba05e60bc954f0082475a2d5c51d08ba3a1c4b4840b1cae109c34987390a461cd42d585d512ea375c34c8e8d289925d60008db90ba2018a2eac40b1cae086407c8e8712d216ac21386930c4a0d2439c839507161ccc39a85d5196e2b846c18d8512ea5134a858d5b07ee0f346b48073185125d62918dc28bab03e410c84270d32379c73c45ab884e1a4c0008523046a16ac70a8dbd041e03e465b8ab10d32370a2d5c4270b561a4c00083950716080c65b8699051632341398e211bae00f42ea496f9d260884719496d84a6377a4b4ce870e661cd4aa9869b12d11fce3f9861492d30fdc3c549658b121c124afd2a91a7235024adc01504ca098404d908292a7090473983dd073247e402b806b0c4a23141304947802a0f7412082c7204e4e7c0b18e551b3200a464594ca927f0f6c8694927871a0dfc18147ed841e093c3f6490f8b861172483c015016654b2477cd6d174d239e00a85c52629231600a87af00b522d60089132914b0054a06933c910b2e0c9df8b8480630e846d44015802a00c449f40278a66456c85c8766802b15a400a80270329220623c857090d303541f1907c804f009c03f886890ff0f8c90e4869802a22440c747e78ab21daa3b3c3a111091a561f08770802b21a434a8031127e009c234846d0ac615740608015134a29a44bd8a451b4614cc805886320c6298200ac767004e11b406c80c108d2158c2a38869002a26cc66287e71ab240246d1486983061d9a3f7c5670c3d165e1ea85968fc70d8484e47c98a9649d23e1c4790f7b0f44aba476d87ae414a34ac8a5002a009c32387830d49187e3bc90b48b2f0d848ef458f8d7e55a224bc3f704751166a47886488033d5c105820f03f23e0a016c3db0ed900564838027080200543e44023875a520a00ac0270f8a100422d862508da0304234856323420054a158023006224fc4a38c6f092e13b401689ad0a620eb471587ee805b13b44ad89530a623bca011c0270d06371414d890f003b03642364015924e005401180272aba007400a8031127e165c2c788e70c1a347a00ec015004600748b540238802117434a845e802b249c0168031080200548e6850e802b0054493802d09da00c449f93c318de009c3de802314ea260c0c1853308da26b40608ef280471894018893f0a62008c4578817124e015c01684ed0c3e116481885470ad91ef601384010f91008e3a18db5075a259200ac027002a100401180bf0f911ee63e287508f4f152c9684767804e11a42b280310319187e0139552892f00742009355088e182c8b641af8f461d0a0d6c395146104c621a8ee2806301fc013c1ad004e24fc09886490fc61e9c200853d08ba520431280570c3e1d9c0518655006221fc5218537035d00c601884968f4f1e9c0d68027127e04c432484010a7a1174a40862500ae187c3b387e3092e19544b68983130e257c60883c70aa61d7c45b900f0e8614d401889748f4f009c49f853d035a04c4324840108ba0624a404767804e061449f471d87060e542ecc00104bd16867a982011d95167606a90ce8a5b08ac1fc440387621f0a179c2511e110bbe7be82031eb5009e0d687e30f7206b49e187e70a96009c32a8401130614c4856856f06de219480787410e8618948e6955a850f094415f40638b5600f41078f1e804f06b420087e3004e116c8e6806284f703046d54063835a4f0c3f3852d04f606b432a8a6d00c625d427d8671119e25a213dc1ad0caa290c33889fd07a21fec27d8a6c83a734b494e4027835a1f8c3128649004e06b49e18655130e260c4b2854b0a620eb4338874312d2229c1e8925c804f06b434b86490fc615a40e98027035a4f0c32a8a7513d2152c299840104f628d422284ed25a21fec47783c7030628ba13dc475112223ba0e9c533035a1a5c34c87e32786195420081d314ea26b41e987fb09da558c9aa8a3483a715a401341af998a1f9c94e8063116e27a43e99564835b10041438735035a1514a9a862519ad06b6143899f127e06bc3de84ed03a614cc03181ad0ac619fc235889113fa0304a738cc483a7267c49f81af03a63314143899f127e1cd43de84ed0ac619fc23580c112d20f3c981852d206254fc96e425981fa016a0d7c27b0802076c13d82590e3a1ef4276893f0ae2219480781af05de1004a9a42ef8bb225bc15889e8835f357c03181ae84f70a1c38e86950c4a1cd466b4259850e1cd43de8259080609ec17786250a12157c02b903085df4b7413dc27b04b2163c2d0851905de1b5c45a42ef84b20a1c38e8695289e09ec28f83b52a46305c33f828707b61cd42ce802304960e6417982ef19851a562ce858f1ae5100e0c4871d1b8909ee143877912de0a1c38e82590efe1de42c785a10dae1674329893f0ec61ef42768655080622042b888650fa61a5413d87670c5a23123b3c9e9237a260a34acfe90ae229b443487a70d2a1c6438883f71f69100e0c182870efe24fc12c877918661c742ce858f0ca61d9c3b187bd09da10042018509110215c45368cc509d6219409a845f0fa6403c96380a306de05ac918898284b30a1c38e859d0b1e100412c87790ca647324b7c97b00c62992462c06312c9096646282870e6a1ef44b782590a8654fc951496f8e3a16742c7865308024732462c563050d) (q (ReplayFast.packedGroup 6 0x49471b49878aa6261a4d3c7d1114e267a4d2c53914122664039499f9c6e36d44ccc0a30c4a49f24c3c3d3201622cc6d1875f0182195497949838aaa46c24bfc5630ce611ba4bdc70b23961c1200ac015241d25d600a91548f2f00543cb496f802a4d3a4b6c015182925a600a8c06912f00549db4879802a2ae2413c0151f6d050e00a8142904b0054a804821802a32fa3f9c01526791f9600a93788f970054a2a47af802a4c323a9c015284d1c7e00a94108e2f00548cb4711802a4e02387c01526e51c3600a92128deb00549b54665802a3dca31fc01526ed17e600a933a8bd7005494245d5802a4d7a2e9c0151c99173e00a87ae8b6b005498a4321802a0c822d6c0152505169600a866489d30054972447d802a18fa1c5c01525e10c4e00a92da8453005493940cb802a032a110c0152205084600a90fc83af005485e41cb802a1d4a099c015026505e600a85a48053005401440858456338202cc3b1198500e62e985a9212100be01c81d7005e05e402c85ed000208cc8ec81ca8073075c02c803902f217b40178e8700020e541c58233051202141088e3104e237d2108c6e3005e05e402c86f5007213b4743800107061ccc39a8391192e325464982110e1e0c1464386c104410846017817900b21bd43998c950e6a325c37181d7007213b474382110e3e088610e857d19210876298854b1db215b41b78d1c8423390c2138e48810b0e541c58289000217b411986f509da1ccc39a8391067e021410e82110afa08846488c97192a324c644853125b108861388df1084e37e2108c39507160a2400085ed04661bd427687330e6a38b471f8ded0e3215f46498cdb19ba333c1e88220810b0e441c5833f072a0a2400085ed04661bd41c18305010a324c64e8ca9042238b470a82df1c790846000839107060c1413882111bdd088613a85310ff5084600083131c4a3ab46fd82df04e2321a0ebc05902f217b40178001046600bc0bc80590bd506be298854b035d06c602491e680b305e42f6802f000206c411d805903ae4e542f3955283af05e42f6802f000206c411d80590a460e2c1c88dd903d906c6aa9806922d63a1c39a873900b2513434c8a00810b021438f87191d59021672887111ca501660bc805903960054743802f02f200e42f6800100b208ec6e081a309da1ce439b83830e661cd41c88cb9197632f42be8cb50a62152c96c856d194621940f5900f0b4a208c64d952b0a1d016674381790072016403484b509da00041ca838307161ccc39a857d22d61c3412f808501fe060c14786550d3210bc67c8cfd19fe31542988a26810b01a423e407b808e117202cc069096a1a0c13585ed0002148c28e852703ae011c8b5808f1bc603ac3f690f2807305e4017807b0422016401780010e6e0e0c39983910442005402c802f045200041c88383060a34fc171805100f6068c042803900de404a01cc22900020e441c1802f060a34fc39a8d890072148c1c58527036213941a08d7b1aba1bcc1a68e528363148c39a807b0e6e149c44b4085802a0164017822900020e441c183051a7e0b8c02881190e66361c39a8d89007201ec0d181790a460e2c293801f0362509c63284e9010a48d43e89085185513a61c582290a461cd46c4802f0722149c27283411af650746ae41ed88fe0d040f641b183ee17b43e58dc0807313a400a802f02f201ec10880590452068c00087390e6e0e0c29187350722149c2d685b50b8e44dc2d283030b9e17a42fc84e110f2423c2ea8c9b1a8634ec0d881e5007234c43798e068bab00bc02c85b5226e391c16e8e028b6b05e4017807b042208a4000838307220c142ea8d3e80b339b4114807b02f200bc2748e5700b2391a108c7370a461cd4293889700f1016610885ad0e6e148c39a852700b221e498888971d010166413805889d30004291851d0a4e43ca114c4e902f101ee0bc822900f616d2387d137060644822f5c6f5167916d601781790dea17b4000914f045300bc00081790bda08cc37a822900ce024402385b5167908a6017817907160e4419e80010bda08cc37a85230e6a149c2f5807909ca08a466e8ca9198e1bcc74e84311d2517ae29187350a4e17aa114c735197a0e2c1c8833d1946148c29384e5045232ca373c7370a3a1ccc29386d90db6171c25f45d59cfa0b7c72341799ce205e4743802f0a3a17542fdc5bd0b72116a2eac01500021ce439b85d50b4a178c2fd82310c2917ee30087f28bab1664aa042e380020b8c70b8e2305c237f2171ce0505be0b8c6ff45d18d3618522d5c69b08d105e60bc954f00ca03fc23ec08f008e1752205c69d0ca5088689b85c706061b6210ec7370e66171c38b407b80f610d421b8e8a83af1c3c73841998a722822031c20f03f238e2017c02f0a4637dc031802f008e075a017c063081625a4000847d1c36000439a8e710396083c67f8c7b046a087443c908f033200bc6e3421d9cd2083c34985fb043a1b9c1108e8088fb000423e84571c36093c6f1447d9cea00041288e1a885f0004217896d1c3d10be128824f1bd1102e00083950706097c22b81ac80c725a4738840b1d0e00042d58f6b1cb6083c2178e8f0ba21a243878062885f396c0008f6b0e721ccc39a869912ea372c217896f049a53ac943826b1d2201644128827104221e43f2847c92df10bc00082bf1ed5) (ReplayFast.packedGroup 6 0x126c1f983b12a42168447f449b893601842c881a3034a168c0d381a107320fe497a88ff06ce1b640d08e271d5e0944311449b834a069c1fa839907ee06840d192f52a4223fa1a6c0ef14d628443618a4081df22a450286bf1419018602b90430a460182048c0d5051101861d881a30026006c0d0879f03ee0fcc1fa8401122628f41a680ff02020244211844308822354012801302562fdc0d181a11ed63c747978f531e063d747b0827100c200cc24d80ee869b07dc00981a1119a47140d588e111ae0d347b34a3d87621e7c2d0c91307e6168246ac35b129116860d181a117ee16840ff82151d9122a636086c514791e7e3cf88ff076216442d183f50db223cc4a788d5115224ea46ac189118122a60d088a9119a2354a21824f1efd22a60458183124625242e988f909fe15344544c4d9e6e3d0c16f8f328f3f068c0d08c4d11fd148e02b90430a4623fc3cf81a3034231361f982308f3f03ac009801b011a1e7c1f994f08f3f0ec40d0879f01ee3dac12789028f3f08bc0fb8013004203ac05f859f0b22006c01281a1011e04ac211860b088611043298f0d1e0e3c2c78c879f1e013126009801b004202fc02d4c2b834a069c1d98c0f2a7e0e6246ac8e911da1b0446a4c298ca20eec6074c0387b20ed48214c019226048c4794bfd8346006c01281a702a651f40ab4bf9855e0aec4f0419b8346069c0cd4bf78356240a4e6c3772959267e3e9900f133d25d61e083c313dd23860d181a711c125761e283c7135d23f62a7928106ee22da2fac53b0be91c3600980211c0202fa37ac91306962472319c5990346168c0d3833d06860f84382462393c6274436089e68ba7252448986c1129d173e380918e8a470aac0d181a5056a0a7c15c89d5139a27841eb89d6860318cc18087710a3241ac1bf862286030e1c311428f8bf2428a0d8c66f0ee506b60ee909c82173ae475a8ec101ea3bf2024c16102c600a412c92e6805700ac2928e5520ee00ac72a810b07ae4e7c12083b1071e36642e983f900920c1c18181b32422173c91981a1128e445473f821b28fe097433f91150caa1494294815f035a06c46568ccb0dda337212ec5250a5213842be8c0c836344540af81b118921bac62741b18caa14942948dbf287604d4275825d1b6606c4655425d999206c63658820835b302c5f48bfd1b7e507409a84eb180500ae08583d704820ec48219025035a06c41eb83b1009206b412e830904824d5c2e0802b03e6039c07e91c683e70a3c2da8288805706b402483d707620fe401581f304ba4f320f9c3d70056042c8128d65207900ae0d683d7021640941d89043048200ac0d8d005037e012c4ba402b835a0f5c12083b126ae042c8218049273e0fe412e83090b8202ec05a80bd08ae18f443c85d30dea48cc2da870d0bbe55dc224803708021c3c01581b10afa10320d6c10b204e0f5c8128241076240d412f81bd035a225c06f81f285e3460443241ad8762090412f83d7021646742e2935720862084887806d0ed90126120810b07620f5c02493831caa0e62024c10b07ae4e7c12083b107f201242e981ad200a06fc0d98f5f048206b480283b107ae042c17883990b9e147c22d914d017648cc0d98301251a0fe42268c0d0efe148c9838dc91b9a10c46e8452387ae0904919815f043606c60d88c4c835b193c0d6440d881a23f45fc42178a46257410b82151d9d25762918f6304323b2a291c20b1b3506c665e8cbb287630020d6c3d70216189402b90250762410c024897482170ec41c887330e6e0004182810b035a170436b83b10722000418183d7072a042c12f8d99060a06b42e081190d760fe401787390e6e1ccc39a84b70976049c2e98c2b04221e240c381b10a464e744d4940314e5148e4ae9403130906c60bc85df0889042e1d8839100020c0c18287390e6e1ccc1eb83f902161e1c94381b10dae12ec8e641b18e720e441d88001060a1ccc1eb83f902161e1c943851d28a5042e1d8839100020c0c1828739072a1cdc28e83d7021606c4147828904220c84a29410b87621ccc39a83d707f21e241d8839100020c0c08c83050e6e1ccc085804302521b5ca9d85c11b8208ec63e410b87ae0ec4614839100020c0c08c83050e6e148c3998c65024e042c0c686d7030254ec2e0842f17ee0a143514bf7846610045fb4c6587ae0ec41fc8c29072a32040c68c830d3210bc6324c83851e47cc3874c8187620e440008303060a1b540964c7d885e2fde6408c8318fa49fc5fb4c6580021ce439b82110b4a1a6c1198401136930ae0008395035a097c34c85d298530f5c1d883f90312148c3998735251e1e2260bc2c7128e1cdc00081ad06420c1260ac4f12775301e67a817495db1cbc29a88129573092497f4a7592f211b409a86551b7d29c62dd906e94db04cc3b74a698a9227a2532c6c309412986247814509c9294e37e86f702f1291692b87d70ecd290e299915a946b15349d047a38a9614bc3d192489463090483e82892082239c12f4a2f8ab21dfc1ed876e929b0e844a68766897b130498c84bc94031f4c807908520561d024fec77707721d424f9c5590a7e1dbc099877084b714dc0918aec84af19e433981788137095c12d8398802b026c024801493db3dc490a845e82671794835861d026527a6297856c936722dc45d87d30fc226b60bb8125a10a)))) (q (q (ReplayFast.packedGroup 6 0x287a2d0c77b1cd515ee2ac92b28ae7206480588b30f3d148e1a583a326721d0228fc53109370e8c1ac8a3910450fa6833906286d313d49634095812a25221a6d46707d902561a686bb08160d2403085910b46025436c8363123a253c48c88f31822519ca5542f382be168204ac51f08160da41b180950ae601840c789331226282c4ab83e10eee4e941794369812a147c2b9834d0816018449183690da623e448c893312560be609f8c14812b147c2b98733069a102c1a48061031e148c2bd836305f202543128057208601841f483e509350fa649181a307d1148e030857308160d340c785550a3e1ccc1a485990346006c01285a30e961ddc2be895d0a460d8c0a8870709ca14a482183e987d223cc1d083ed1032402c459895711f21e7e6d193a72539148e2b9851f00c2102c1a6818f0eee25742be85550a7e1ccc35d83490b22068c00d85a3034222a436e83ed090e20743d2879f046a148c02d852a8f3f17b439386e3130515ee2c885a30bea1b722b9c061123a20ec466849b8936240a1dec98710310d36311857b069a23040c2893a869b0d34399857b02be0ef41dc9043077e069c0d0830b0232168420583631292147c1a4879f073e0fb440d87d30ae623ca1dec40b00c20da428f88a9129215a42bd840b069201840ca88cd077a235440f80d7219d23562998963052e259a40fd06312650ef643787ab07da0f0c485434d8ad215ec0af840b00c2004c012881f06d204ac1de83df0b42410c3c6834d1205207e2bd80610ad2065446689490a3e102c1a4836312ea30440af83ed1032207c459881712e225ac4c088d5244614c44c290630e6a1ecc4bb497192060fb440d87d312e201cc4a749718a66236a4b0c4fb13d1248e1e283c1132915ee28f840b0692018448188f9073e0f1497b881910361f4c491818f11e615ec4b0894f00e6238c71b49618eee261c4ab492392060e7c47c92f710361f4c1e28061031e23cc29e8923129e14e446d8072924701843a6864505e5238e31293268beb14042fa48e18a6215b246cd08511af046480848d592e254344c048cd834606941f1809091530e741cf89d09143152c3af483b8c4623020b2c0a702c91e7e4e9896313d60f041d086eb07da253440c851129311d7629f878122ed1bd601787b28c47147c15789028b431cd41f390428a3f018448e451d980224aa25dc3e5034606944eb440b88165484a7880611246022c3058294896f12dc1f6440baa42102ca7844b791421caa24dc2971215102e009801b0846023c07f81010b321644306846d11561a5c23042f3928624741588902852b0a545fc88cd0562238a14ac8d9145a0acc4ea41d98dea2462030c06107b6255c03081d907ae0bcc1b388ff12160a544814355834606844fb89b90dd60d547c281f91ec90bce0d0806106f607640d3830302320c1435d82f307b20efc20588f90aa6126c535939d12f9126e375875d116e403c4a7890311e60eb480d440b83b20684030837b034e0c0c1828013004a1b4c09642f380c20f5448c4275875a18b4239811683b301841ec88f903b201841ed895683b3018413a806107aa0bcc48c83bf12261cc40ae81d885e7154c03083bf034622dc3ee817701820efc3af83f104e509d61eb890a84e709d41398f2083b30b0ca7f890280f3141c8bb406180c201e4012801302560764179834d8b22168c39986d90a3a149c0d08e291d62093c128834d1bd6522c75542f3804a004c09585910b461ccc36c83f705c6244a0ecc0790b22168c03087330db2167c3118eb103b21e1c32989e11d521a4474841d9834201e42c885a300c21ccc36c86231c46068c71e81f9136a278c4f3873513d63ac401789d113ba1e24298854b0c16208ca7888a706ca22cc91289d280f301e403083830e66167c2c881a7034207641b3952107f20c14181840b0d760464291842f13ce4e744b141d980f201841c1851d0e66167c2c881a7034207641fc830506064fe420584bb08b5076603c85990b22183c030836103b20bcc4f181a3034a0aac14a88e913ee0a24145869701fa10ba179c06105e61cd44ab42f38b461cd42cc87070b22183c0d181a105e639040fc8e2885e71ccc2cf8591034606940d0869b08160a2c1798e211c2a389413986eb13dd0bce0d181f91c7e38ec375825113a507661b081d9138d01e603083830e66018c179849b06c201e224dc9c9034e068418283030d7604649ce896085e70d9ca784079938e1cd44e583830e6616642d181a703421c1c4df86eb03b23a94182830327f212dc03c41d9937e168c39a85990e0e272c37583f71d65018e0d181a103b2018c70e4061834a069c03083b50732147c02b8c490c4a48f43aa8c6f05e6375424d85a10036016c051815f0346068497a8235138e25844c489c1138626d42a684fb0a6e15b48349564893716642c8860f20320d9c045952085e701840d281a7076a0e64637851f00ae18943aa85990b22168c36e82f320321044a9a42f3834a069c03083b50732015c312801b00b642bc0d083f70a46125c10b88fe80c3018424d81a50036069c1f982f280c3126c2d080610762279c2c885a30db2188c1d889d112c606841fa939d1f723dfc08c883a80c3126c03085a1834a006c0d382f38732148c02d406187ea126c03085230342094c17945238026008408080be8937) (ReplayFast.packedGroup 6 0xf749738241051207a42d185db017639541cc839b20fa167c2d08e730c461ae46288be9188e1b041ac834d078e49e462946b987ba4b9c120828903d2168c2ed80bb1caa0e641cd907d0b3e19542d08e73078a49e435c870d194226ec4de8bfb0aa61d7c6df921b0a7222ec3e888a702d21f8472281071b46017c4d9470d878a1b041ac92f7069a2064a608c0a8d73327c66f945f29f518fe13186339eee117a311c3dd25ce090414481e90b46176c05d8e5507320ecc83e859f0b4239cc6258caf19322ffca619279196107260e48f6a8c3f050c8dd45db87ba1cdc3df873920fa0904144864f0421168e1ee837d059a0b3c1148a308b430f74120828903d21ccc1dd85a104520584a6345a187761ccc1ee82411caa4284518459f876e305a2ccc35900c50d461ce83508137000404d42f987960be22c8c123190915ce0af93fa8a3b109c49b44df870a53220a4c4a9029101e629d807886031dd418044bb8d2e5452255c5011305102e2b08a6088130ecca4e41b187ca06c21f7c3d50fc50d562a292c884f70e1c13d432387ba0c8a1a8c34b25d10bde1ef84aa8293179c0a442f38f5e25b216ec3e110490b5e2dc947a846f16e411b42bf80020bda14ac3e10e3d09ee1ca863e84df2b643d9426d8abe294c3b7420b8abe07661da83db0335069e16786b8834b11d423c8cb68347121c0d0c5032a61066e3bc8a6d0c3d065e2ae942882ff48fc85592c482571dd49e440e9902e48fa031ccd90ad900863bb89f2803702ec9ea40139206167c2cc81a3034a069c0d0801300360ecc607825f0c4a015c095806301d2191c077868107de0f541f8817f032e03f4010419784e63cb41388f9a82ff0ecc607862500ae04ac0d281a104be16642d189ff11a227bc08095210e0e0d52095c1a5034e1cd41ed839880c7253c0d281a10766097c0518c0f0c4a38bc479401b8026240c0d281a10036303c13190050776247448980a300c60a8c1e180bb11e623b429c8a0906b223a2031c8f313f614e471b87d91162208c4fb401b8026240c48e801b00c503be399949a80c7242c15289428037242c323894f078623cc1d0815b0c4a068c0d0872f1b6a01cc45388af06921ea428e908512260b5c16e881104da09bc7ad86991eb1004e0098903123a06940d0817f07661efc017825f0846115c03181a11c360afc72b40139206004c1f581a100360eec55a82948037004c1f581970329004e47981a10742004c00d80ef25ee206c1bb8c29129d03be466898918520e840d081a5119a26a44e68995004b0f74a85401b874223340d082b7041626840c884bb135225741bb91f68027233400988ff041623e2009c3490342069446683eb0b22068c009801b004a069ca90808b005e09ec0ec812b1ce6254c0cd911d077603bc07d84092246054c26d84c3090e098c26f845284f70d240d383b712a618ca105d27904f60adc0d0820b14ce261497b819110360ddc539420b834606841a881ff04160d5c5128e151c26409c509427b856e068c0d0827b05e60dec1ee834906a207fc1058c0f0802286c34e8f5a85e715cc97b427b8346069414582890caa09ea01ac035143103262ed80c8841f07e41078f9883230eec55a417f87ae30aa074c5a101d61ccc31183bb01d2410c615819081d305fc31183bb03420efc074840b07de0f5c694870c81d322fc1f182f301d228b415189f485e7188c1dd8647181d05fe31183bb05e61684a0b40e985760a9c4f84021803600840bf80e891ab01c40be48c18a6e048c1ac894c917f16849ff483b8a0a139a386c94312ae242c9a988f88b43168492286228b4303ac41d870d0b410a566148294907703ac3c085a10026008461480be8b4306940d085a1052a0eec12f45a1834a06841da825f00c1102e0af8733180507f676a81fd1dd1018e1d981f703461db41eb8c0f1856474403140ef81de23ca0cbc5a1032e102a319c94906a62462205c40b11b9065e4a7819711e6164400980250b4618cc4a785a10a3a23ca36cc0a320d916860cb88f30b22004c01285a30b421b64095901101df03bc4a745a191e6065c1a483a11076253c47c8949078a4bdca86834d103624ac35d85a0907723cc1a4894f030a23041578903076e20ec17989568e971aec46b46338db204ac80880ee8ba714dc4a645a18fa6236228ec3b711a9065e4a788f30e96065c2d081971286061415d88c0832f009400d81530742065c4a488bf126623e41e285510ba6147497b950d180e0b5440c881b027204f480587d31359174e4a4834906a618cc48c451d8a720e8428e88b10ba61d0228ec3a10f564bdc47c40ef81de14749ce41ad86c606b246ec903055223fa46ac1a7034222a6182873d060520ee1e383a1034e068429c834d26ce25323a5c8f30e9625242d185990e0a068c41d834917fa0d0a41dc957078e20ec5228a4a9077255c1e385a30b321c141d081a3034e068429c881f069a253435d86c10232281c185837b076e543c4ed82af030a237240fc3c714891d2e47983a1034e06843a58a73149e2894537881f078200c41a6881910361aec360900b0fa6284c9959085135e046418583b713d64c8c0c288f08e970f1c41d87671032206c45987d30e96495c5258073133238da41dc949069206841a9835d1446285c4df86e911fa102a40fca2506a629ba3a5ca4723da)) (q (ReplayFast.packedGroup 6 0xee448a825b8d86096a4abc3ff0a9e1ba4a4492569027204c28384ed12a624b44a6c967129524063e9937a906f255c4a9481391ea12644a988c31026127447d894b12b2057c39a892d1c8a1afca7b88b1272e245448287ab054600c44b14499a65a189424c90c09027254c41b88f5126a14e44094837893a23ec3ab895307d61cec41b85f50f16121c47a894b0a720abc4a6890506ba0d4c1ac89011236245420c912d0c1606cc893483791ea25cc4a983c70eae1274409894b12fa20dc49a497d878e0abc4cd898d29ee54344c9835d06a60aec151898b132e268c9f6898e906f1cec4a983eb106e1e2c20c814d125a246c1a9950c883354c4a158979091a123c34d84450f5e10643884813878e0abc0ad83a30e5e0ffc1fe854f106a204c3e88819114e22dc8428e3707da0a8c3a0950524ae028c17089f90c4a27948ce8a0e92e714e429a8972929b0f1c1d1894d0e960d324bbc7430c4a4cb24bac53907f60ffc24f86bf1295254e48f818712a5256e4a5853907f60ffc91786bf21d9254e24e88fa906f156c2bf851b115605ec271449d893a254c3f889591296256c4a98577106e24d4374915d12e303042354963921a409c48d495b893a14fc4a99176906f154c1e9874594ea1c5606081770fc222ec8fe942a8b3f0e8c97b449d8e2a254424e83eb0b3e24b43a28551126a258c03c474592a21c5424e894b12b620da2cfc72f02ba0ffc1fe85350b3e20d44538e451295167e1e285530aa2256449a894b2a1a0d4c48d85cf27c624341528944893b254c4b8891f0312230c47a849d0a8e154c2a88959126a25b48bb8159217e146c2cf449d875e14d4397815d07fe0ff457688350fba1f4445393a1210a4af471b890d093a241405187450c4a417a4b8c92d12d601e448f896d8efe25624b5c5530e5e05741ff83fd11ea14e441a89a6906f0e8c397815d07fe0ff441a8819114e4bdc39093e68e2b254c7ef8715126a25444a58837123e259c4b1892c92cf0fec1ff86bf0a6a43b47224963923e15544a9848712ce25643bd894512c60ac44b4c905054a49e4486496792a2247c1d1894b0eae48d43c5881925ee36a4a7d834906ba246c48a8901058e182c9ac890d05460a5c461890501164c2a41bc5551296254c0ae877f0f0e25644a28553106e24b424392350fa2062446188f528364c8c486943b1209258e15d88c292bb146c8bb47159296254438a895b8a7223d24abc2bb1289215633f92f28a23144442a92c48e2b05742a8872f07fe0ff440988331036214445784d10dc61ba44ac8a2f123e0e8c1e2871492a7057427685050a0e24d44a5892d0aa20be448d895312a220de29a883692a715440ae83ff12ae134442889530a6e23d24abc6e30dd225643bb91e0906f0fec1ff83fd0e5e1afc915883692a70ff41ff8aed12a214fc42383fb126e127c39886bb0d8625644fe8914929f0ec487f423b836e181c11d49498d9a05e24a3c70f0301250e8e08752809709041be82cd04c241040258028927706cca03493787fa0ffc409493387ba4aba288c5130a2224ae37484d092470ebc08b491d8c7205e248cc353069e2df2489cb8906962eaa485cd451a9e363c3628da6920f0f741b292ae92070f548fc92b503ba0e343718a5b05151c6e1e383a326fa14c41f6871b0e4248b4233419b87b60ed42a2819a91ff14c4a66856c91fb035414648f988f24b321afcb7f1612048c5d8401380260d7a0cdc0130335076600981d88417004c105426d802609b230fc0130c3d00560098014851f004c14742578026095a479c01314a504ce00981328043004c01048f18026251a476c01312b523a60098906914b004c452479780261e5a179c01305e52376009896891b3004caac48d780264d22413c013104d050e009814285bb004c16e42f780260bda410c01310411fce00987f28fcb004c3f247cb80261f2a3d7c0130f5d1d4e0098752852b004c14a471780261c5a388c0130e211c3e009870e8bf3004c2fc45eb802617aa2d6c0130b59169600985a489d3004c274447d802611f21c5c01307150c4e00983128453004c11440cb8026032a435c01310d5075e00981d68397004c0e54179802605e2014c013005123465c78b51052e2d9a04ac0d7032901862a294e08027004c46880608027247404a82a90025025647f809511a3093400948cd98f239aa292c6251c5d025e1c485250ee100d604b8034917f15343f1489787d62b0a412d00b134d203e33693ca8fc711e49eb4799a45a4b12272c4870a0213923b5c3e301dd1c7e2a2875483df497c0f7876a8b931a9c30e86a8866f06f444b404580d201142e48cc086630cdc19883988e1b017c04b87988d730b3495240ab9bca02aa311c52121824f8495d45a3891242522d0c51b25d6167e455887509c50d7e0b082291ca90c3e1ee92e704820a240f485db20fa167c2d186550b4239cc05d8e5507320ecc187818506be2d2c57e8b4916762cdc5a1839b878e152c6a5435fa0fe0c3e1ee92e704820a240f485a30bb602ec72a8399076639cc59d839b07ba4b9c12085a11ce6188c5a49279048239cc57e83dd25ce0904144907d0b3e07a42d186551ce61ae41e2830f1b7e4a7490d88bb29e61f4440c87e1137626f471b90850ece368c04b810700660d7c02f880e8d7309047398b4a8c4709047398b188737) (q (ReplayFast.packedGroup 6 0x95c99f881d0dc6480451547499346145c46485490e9228ac40e8a29132a280c3f2942a903b268c39a84c302be1d7e2a191428e9323242a487490ebe24d23a4c8f507421aec4d184c3119214cc6d483530782207450487a501461ca43718e6f0e921d1c230475f9236130c28b8005012b02548674547923e145e3af89591186249447a854712a20ebc39788c90a66056c1ff83fd1102145c41987d9115e38dc141874291031cd446188811249230e46184c3898623ea461c90d119223d42a389510ebe060c461892d126e11e42b8919f12e9243646488f50a660ffc1fe854712a21cbc0ad865f09861d7c48689b1133a057c3d98499005d243646488f50a660ffc1fe854712a21cbc0ad865f0e6a22064648549098624d447d815f0f65151e4d1854713461de444088f5119214cc0ad83ff07fa3a1432f45478a8e066a440c75f12b2249426181d90ace23ea261c8f5119214cc48684c30e962202469c7010b2d130e26189248e971cbc4a844c389861cbc46944c391ea056c1fe83ff119214cc2a68833115e1d2c26186bb236a234e48689508e9723242a6890d02321d2c4a844c391ea243446984ed098623d40ad83fd07fe2324299854d106622bc48689930c4a36d4208918d1466121c2798a4c932723d446485330a9a0ff41ff815b0a2e1f649d1816a921b268448689930a86268c105891e93471d7c4ac4993934605bc3af80051325268e46488f50a6624947428880934305bc0029182924b24f4464490d929623d44648533121a2494440816f0ebe00142848e9f1327063c3bc8958921b05bc3af88f5119214cc002894d1102063c4868958929b2534464490d8a860fec3bc89931cca12cc74f48d3875e25423afc8f5119214cc1ff83fd25c6219445b894b20c6488c49a891b0ebe0f4c1e888fb11a646ec486475f91ea232429983ff07fa152c4a592e310ca418c49a88b70ebd267646485490a9629424cdc67304d9266630286a88e9b150c0eb874c932f028ca6c474b91ea056c1ff83fd0e95265647a83ff04b5264e1da87790ea1263e1d0813f0aa2301a160c2c3069e0b02180c6610601262604a883e930b121c2b384ea92e7106c20e825709ca11ba389c7130e811dbe2b1876e92db22cc3af496b8a9e408a4b4c56109d2060200ac487234e4aec00a90c08ebf1d7c4adc6552855255e3b18132929b13d449a493d925a13ec4a5493792b251444a24925924a292427d8a36924b13d42778a3e922b1aec49749058a0644b2469c14d11f51a7e39a85310e760aec469881b103a403c3d295050c4a1a7c3d989528d3f24143368c790dc61a7c2f6872a920b31e483a48d387460fac2af873b1b520fb41df88d30e02335450e48d3800a1dbe3b787730cda1e42464c005127922061ff83fd02ba153432f485381b209ba425c65501b23da2409ce6f09b63f7a1f4c53107d2208a272c4e52129144640b888089cb122c38841d98a860762268c563033510e62b181d8800b001421c891e893b1ddc0ac443989ca25640c388fb0396254421c89350e5e057451786e3093a0ffc2a8892511ea14e449b885112e61342272c8f51296204c429849d030e212c47d815b0a221392429c4391269212e27b892489cb1cc41ff83fd0a9e1ba442944398872139446148318f0a3802272c189102510e62728501125a139427688f512b6252c47a88c912a2212c418881309ca13b424e8c6f07f624944a284770871232629b881309ca13b41fd83ff093e1aec02e8950887317bc21c482f890e09bc4c4909489cb1394409c005123d1396272929a8e97421429c90e489cb25b40c3878512a225ac47d40aba81e183203bd00f0fa642143a591b4800b12744928813000a15f40c2898100ee0014276849d09ca261405544e5800a057c2be85790aae12741fd802f0a5612947e34077928a3f6423b82a511a5001694d800511f623244a584e500ee20bc3c080aa905f01dc4a284771f99204e00288fa89cb0fac24e802f01d61394002894b0546204c4ce898f09ee255c4d8867f00fd204e4c0890c89cb1ff43d9443b8aaa1392055c94d125901de27e892c800b00144a280ab0a7a155c24e802f00ee433447a843b102617d44c289509027142c4a893c90c8a0e04253874c887705744a583ff07fa1cbc29c89a712ce20d449685510a0224d203bc77b0f0201dc47a40ab800a13b494d88f5128a1dec3c0807792b22544003c987134d001647a8007000a0e8424e894b005e0f140048819130e204c4ac40099b520ac41f6834906b20a944a8891b120a245448683bb11e1001e4a586830bde15f41fd807f1fce3f1c2ef885c800b252c2f783c507f600240038005056225a494d84ed134a267c1ae882f057610e421d869100ee02ac71749698d060fac39d878b056205bc4b4818a931b00bc4c5c7b304de26260698258930b14f4322878129b254d43a6804d202d260e26692189303155c708497da53a368c32a93bc92e713dc4a5494d929a25424b1c5c70e99254e52f8a3b12ce298a464c185118520de1c483810041204e3f88950893b127447d818512c6204c24e8837119226ac29f917712a612743c082bb134520de461855b12c625cc29f857f0f0220da4b9c81312a1255e1e3895692c7204c4a984ed0a0a141c47a894b12c60f1c4ab893492c712741ff895112b224b447d83e70042) (ReplayFast.packedGroup 6 0x4eb40bc4a358c0e4562519c3a9074e3092518c3af116e426c45d4a2d876e40b2515ca97153528a64fd8716944b146c22d4a238aba4f0250fc55d143b1ebc2344417837e181420b4a1b80e246b45014a19817a27f250bc3b7265d270636a89c0942b14544b04a138cf2095c4ea934c9423151446e4a0fa45e13ec2d84a0d883a02f422f4a078e02139a4d8c3bb0a3612343a889b120d528162df860c8ed709043b546a38c0e1a8a4bac86510de1eac4ba49ff93fe2baa31fc0bd29de18fa501c55d083213a406e846a93ff2a7456b94f715f127f638889be93f70584a4349f988d244e412b49bf937e02d401449f79be62a22188cf9106223ea24fac24504c927ce1e2925093e33b7c1008f8093df2b5454849eba6962a124f1c9e3122627924f3c14f028e00a24f2cb9b06b22dea4ebc4a913ad26e61328263048606fc0de817909d226e24f1c913171d27861538ba893bb1bac5484315878e218c18a886e93b72b5480049d393a62a2248ccaf515a61e8c57349139232244a4ebc2c7068d2756327863d02f126fe4df802893a713ec54849d18a6214bc57449cf81e603b478b496f858e1c0c4b749cd8d7e12824e5c2bf04bd27269248bc89387270c38849c785762f824a3c3e3128d270e24795309383106ca4b49bf844202824dec2a305762dca4ddd3610e2125e627689789373123427549b5891a44b24d9c39d294926c632686dc935f2f9427d8bc8935b157495f49ab85462de2362c6c10d8a2f124d4c96d114d268e1b394789153221c70087a78282221c3c28bcb1516050444387790f0622a45868b59134611e46ce83290f4d268e96689a18a962f4a454c14107ee22a401583f1110e1e141da818d181a09043998399134224b4a4694cf2332413a4d0d4a1207922a65458141110e1e0c454499d924e493c184410d836640d4131874726e9007e00f810d23e926566b78bca926f169435248c38bfe1a9a0a0cba5110e24dc0ca924502811f3e5e783591705044608882888f97432c3e5414191862a2a005c1410f9e002a4c9c6b30226124a49bca8b126e2e9231dc64d0c7605e24c4d475006125ee1a989cc92eb0e8c93192f692e70e9c0b549678b1a46e24acc62508c5254e35b849292a31cd42b385a312e525363be92aa92970f9466a49458fa6401a49ec47525991cb62f8835b0e5924d61d687928f5b15343d68a34910f221c5e8491f8e124412443ca8b1102247c1d1888717a60f1c1518b6f126a2ca44c387d110320fb415d82b5179a2d04461864927ee2c345ca8e370696028c8ce8b82926b230c15d8934910f2a2c443857b126f0aec5e6488795160a8c5b746ab8d56221a49ad3fd1799224e29a9504910f197444388388d8f16bc36388930b0d24b639b90a0910706cc80246318c62220c41c470d8bf239ba002c0050e190496002812480170014005479d800a1e7241cc0051071161e0028586924b367c35f8d8c923f22045458ba5123e24345e68b0d124a2c340c38b292876145c5e94925a6262d6248fcba511022a2c5b78b0d123e061c59480c328a22f4c4128da2923f2a2c454c8a916dd054e8d781529237129484a491586ca536c1be91f8921b19c403f48fba4fa23ec83648ff81ee3bfa47dc00f24d523d63bd93a4815716e405548e5880a127a440c881031a2a2c5d282bb179a0a8c5b793fd11870abc5ac4881979606345458bd11186220458693b5179a4c4c83f8b589187230c44048e190ca236e3e9900f050738dc1418db491934d5c4bd48c395162dbca2888a9854e2f32440cbd317a22c342a58bcf0a620ebc3c98bbf1102126447f488190c6219445987d3201e48948428823236a2e5408c89151705216624c94cc909f14cc61c482f8182203a40ed04b10c912de1b084b682e707740b948138caa1db20b9c619018205ca3f2c29916dd1f361dd80208f2b1b4c42c87112149055e1db81b3058e22a2088c11102ad1e4e918906712c11dbe088803709be055e03781568b8f191c2b2815f207a1514a9a90cb0b8e1ebc8d0474b92461d2634395568d9f126473b469f80be0314261c7d30985151e40c8863114e0fb44708721155d145e3bf8158898700141d78539210a05ac08380330f250c5e1e9873102ba402c4598317102112de1d882c7241200221ffc2c706c64d621fec3a3244a1f5c6d443758a721f4445388db1b690dc600286c100be40ec9ce88af020e047c3d481411c6e1e543e640098fba22dc90c94650dc604d42cb4005800a252c4a684c302be00244d187350f650026464893d000b252c26189a307ce232466a88c906ea152428b8371145600244d184c3000a1e44409898886e323241ba8549126a23d446480051346002428b84c307ce1dbc1fe89670e020ffc2b8886f0f5600c41b843ff800a268c004851709860f9c3b7870111ea232437183fd12ce0e842b3873502be0dc41a983c119aa4bb434f84b70d1a2394417895287fb00244a84375801223d4464853302b60ffc1fe874b0cbd00264d184c329ae25142a380091346130c9f8903d06e90fee0518a0886eb0a9415889ce86e3268c39a84c302be1ecc50a400991ea232429983ff0e9215b41fe815b0cbe0dc443787ab06ea1cec4d187350986535c1fd800912890fee4d184c30d7623d4464853307fe0fec3a4856d10ca211c24f8863109e145c51486cf0d92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe560f4803686631ccc3af4311864a28da168c70107dd09f657e8b49245e2cfa10dc5b9297107fe28c845a83db131c7a38308834b157c9f240f18b7a438a046c1a504fa2b0c1d9856903fe02348d3806528823d1c078839504bd03c603283f107ee0ecc606887704363d1c205844304be10041c681ec811b07fc13e91a700ca023443b8f4727a9023613e82d101e207fc8d38ac3034a09f42b487890e660234221821b80ca0fc4606840b10ee3d1ca1584e720b2098a046c1ff234e069413e806515860fc4046800f0622297a078c1ff234e019456183f107ee15740d2827d0e6a1de4078940f0c1e16e42df887704c503c603284c715860ecc2b48c0d081621dc0468f470346003c12f8a5f124e2d1427680f10ae107fe56181a504fa15a40ff821b11aa0cc434d942a881705ec293433187ee11247bb821684370cc40ff91a715860fc41fb81a50aba09f42b4877d0832086c769940f087a183c2dc942b08b61d8c524851b09d507fe0d2855d04fa15a40ff88d50c9250ac3df86630d3619a422488d91eee12341318c0d08a907fe0ff8331a34e15a43c487330aba40342a280bd13f61c440c6431189da102a0ffcac304fa1df40ff82d188f22d120ffc27d15861de460481ff147d086e2ae844d088e503c8b141ff95861de43be91a707e20fdc0d2855d04fa05ec0d18b4503fe50ac20a8763137507fe223844909da503c3078571046e03c6432900f01e106962ae8ac304fa024c01782d10f0618540ff81a50ca2403481e854508b602f480b84b9136e086a0ffc27d06622b0c168878306220fdc049855d0a2a07fc25a4527801e0ecc43a940b00d6253ca1c911324a912d6a8e840b8ae2218c4598b45166a1f245a542d18ad209f4198809306221e248e3856911aa00bc0af817b0c9218fc3d98711025e143c25a86b9254a0b4430b840a8a2b12a423444a1a84a4b82188cac304fa024c3bc827d06621064561877d0c2a0c440d283f71da50c4613e833108322b0c1fb831103fe291a20cc4a92a4d0c461fb817b01c60c440ff84a924c10c462b4951d0832281c07a83108833057c01787b30a1d0c465038f4d06222ce219ed0cf27e625a2198c27d0126042c5618569148909f62b4818d0ad2469c29380c115860fc4a9c856102f60cc449d81b5020b022456187830efa15841d987530832123c16686b909da140c21f84eb067a04640978c330dc61bec38181cd043e493417985ad04c21aec351845f047a195405181050a964b5c3ac41059866190c13e85150ada218c43287f90fa6059c61a8c45183204143c9427d84fa059c9ce87d52516365a13ecc35188a3064250884510921fe44568dd304f9190e6d8939d188506d6032808f036a01041318643149d24ee5618331234e05ec2b085690a4e01941f89539149a182c04485610ea61064247850309d6444449d8a35025e0c6450f4a4d811e06d402082630d3a501c9704331a34e05ec5618569181a149c1f8953907660cc44b7c64d0ea60b349cd93ad067a51348d0464d836a010412f8263071a4e6c19e878903ca193454b43318a4e15a45619539234e15840bd82d701122fa216bc065011e06d4020826305ae0cc488892e08663293482892e08477157411d8c0d005e0cc452745278ad2469c4b78526949f4b8437d870305e525be0c681a1981a121c0bd81a10de9149e8d38ac32a7215a429342d3aa2229b488990c90b2a40d416945278766303424b86490f7e53bc2938331031a25bc3058a4f261629ac09786b892df143c1d984970c921efc6068527066253bc11d84b48a4f125c293850f0c16210c90582388a4f21d424b864929de08ec60683f1076612d42934707891a1c1a25ac0e313fa235450f840b025e0c6224bc18d12de125c25a496f896a143c0c6814d140e1e2432888eda9de270a25ac18d14e6143c59b4497981a05342b083f101c6125c3a9848f0d7254c4275812f096a1bec985823712dd125e0a6856107e20ecc00881b5092e08c43018609152e23b4496863b0b6a4f943c44a7390ea15845398be987e21d4c24784eb229211a2198c06b02f64324a1c83310d3a08e25bdc1b3124e40d2293c23b11aa54c451c85270c02293c8644b3790ea139c70582390bc2281257cc487097e2bb40474af5890e54c225fc047008612fa576c06724952ba65808e3716ed2b9e00681b5092e54f41184ab58ac214aa557c00d036a29b424b85e304612a6e11c940f140929ce00681b514e52a5e1c6824506821bec0bc41a7891a069a539c4970462180c8444a45817a02d45224a6f8caa11b20a3c1470d7129b68448a04834f1bec0d34a05847228141184a6b844223b2533c4e7091a44224f8c48f0442149a0ffc9f1042a07fa531c9cf1e55298639b89d50f7d297e222844d008e4fd252dc5df2855294e5e18bdf170e53dc5884a5193aa28b24e2d507138903c615380f0949f01b40328238949b06d41194a4ba19e063244ec7dd20161f4c8078863113929260bd818c948f302451f4a45831a0fc44b44a4183664dd481a44f98ad213e4153955481eb4a8492f8f6881e3323c64a9249190d03b60768ec301ea3bfa076c0f101da3af227ccb6d09f22daa0ffc1ff1dad28fe59a87ad1631099613285c504bd28f67ca82011ded28ee49689d493eb451c34089d513e9149e29394bf073128e624694bf146f) (ReplayFast.packedGroup 6 0x2b0c036807105ae140c16742d787b2024c0d9836708e2250c0a5808e859f121c0388a1b14061a6c17e41b5820a02340368ac3036a1df454a9325059e0b4e9608a78859f02340368ac32a52041455b877d036a2a54555856d10c62194459900f0a36195411d83d327524c0a12ecac915964a9c55f423b954e2a849538aa8843b2aac2b68a9510ca397480789dd15b62b349538adc836b041412e814d034615a456183b300da04142b0825d07ee06d4867814d011a2adc3be8a95264a54a425083430dc6397410e8ac915961b0455f41b5829a068c867814d0ac206d411d425d958601b408283d904ba0a1c28181a310ea4ecc52f4287820a057c37a425d84ba0234561806d0efa2a5410a93250ff63b643718105090e241432a85690ac211b40bd92e084bb2b0c0369539011a13b4a948a0301122b9a0f6d3030ff603041394105811a2b0c082932503da100c4e984bf152a08544ad87fa842b0f3414341ed8ad206342b48105097e2b0c036808d0ac204bc4fb89d303da191c4d882150a1e09740a684e284bb02342b48ac300da041409789d313ee12fc0f6864715e6085428789b10ac2534c270421587660f641fc8c0d263a0dac0a68a4b059e102c35441ed93fe1b6c12e891883032a9c96c8aa2820b0604561808d00da274c3c189d1097e2aac2b68863116604140f69423152a29bc28d41ed842a01c4036418195860f642b0815f042a04140368783011a0ecc1fb8a7b03021a7411b87bf03da54645388d650dae4eb41cc848d048613ac4dc8d9909d107b6561806d020a08541fb83d90ac207b4038418195860fdc1ec806d00e250c42b0818105ae0b4a0f6d40903d90856561806d0f0602345488ad50db6041425f856907ee29ec27c89f7025e0bcc2878f39088608547624105820a471a28dc7fb253a0f4454f42f393a6274454a86db152227dc0978ad51e723cfc38c821d9cba08745654105958601b43c1856905e6143c30585ad0ac202341fb851b00e2022408286b5222211b443a89ba820b2b0c1ec806d029a433c06081048b5b2b0c04683f7046606cc28dc6db152227dc0978ad51e750bce5618783011a0fdc27c81b300e20bcc03482271436023c238c043124e11c2179c08d15861e0c27c807107ee146c51a869d0c020bcc24693db142e0104862953089f3274c27c451b93a60fdc11981b309f31b6c54889f7025e2b5479e44bf9586514403644978abe42fc0f7433d87f203d42ae91a3065613aa036c08d00da29fc1508a8e85fb1f1425f42fba4a6251216bd0cf27720cf2169d0f7080101b6046806d14f50a1e1e88ac08343195c467406da34e2b0c1d9806d29b60a1c43a81a303410a1e1698569158601b40468223234e04bc4fb8287136215741d994db10ea13aca0994d30f710b4e2b48ac300da088c0468735181a51143d9812f13ee0a1e36d8a9104bb2b547a241a180da3804046802f158615a460682230f6654a42b4850f0341088e1d989a283432a4436d89da80db2b0c2b491a700da06341d983d506ca0684606817b12dd06860d0818c80db01b48d38ac30ad20634111957d01121584a15871122924d82111c3f72856482c8a4825d0462000414341a187ee0682036d1a7158615a40368223001e3cc40178365181a0a1e3d9849684470ecc1ea836502f60684032864d011d06860d0849680db469c0368ac30ad20fdcabe941f0ac20b5a036c02f234e2b0c1d9856907ee0fc4557822300da382c53691610bc60b4c307856102f627c4275422387e20fdc0178223046208e450287890366178481e825d26c9088e2af8a9a840308641008f98829308641068f7c81db09040f58a6105f90236076808d01ce471a046c0ed011a27148e3408d958603b401b808d0812088c26340f98cc2185a076c4f9011a2b0c2b480ed01f2508c8d340f98766158404980f900ca51bc524942b10ee3d1c20a845d04c6146c32784eb0a32179483989f481f30f642b08181236e12d2076d1c709f2023456185690b5a19243df83b307b20fe42b0815f01da3bec33487b30d5205ec0a485cd0846102c30294ed143e0bec246826308aa03e451e828681f303e477842879ff63dac1438fca8b9b143c30984e30b7a28922d6c08d09f250ac0a485ad147a03e4a258edb21c607e42df8ed08b5b2d1423c8fd881db15840c080ed028a052c50c44f9a34e2b0c046856909f20634a15855d0766536c70083d9134621d40d1812f0db616b428c85cd09d641248a383190c9253bc38845cd82be50ac2478a390e22177c0448415089116b6209864f036e18242e644f9a34e2b0c046856909f23bec0c68a490aba16b497085e514c113e62b4802f0aba02345618c0d212e0ecc70089a309f211e452944f98ad2143c27c8ff68b5b157460690970a1e0ecca6d88750c86146432788ec86231a9c35285b906224b82167c3b307b20fe4a7686a70d4a3b842dc85ff06220b3c2d643118df61c0c18846a38e0e139a17dc1bd05da0bec95287108c3b18742ef86970d01102e1ea84a923a218143df87af08161bec167c2cf068d190e43a86430a1e1234a9846438aba412443a92e08c2f0f6c136460f86ce4c2a293c245270914661ed899a8a2b0f5449644c79a6603e40798ec2896b273c47f8a6285bf0b7c79a408d9586023420cc241076615a40c689c52376052c0a28da513f9)) (q (ReplayFast.packedGroup 6 0x277c5e588bb0fa21f84a328137127209ac0758853178214dc3cb425584aa0c4c9e7494f929e2f6a519c94d129e546c5ed92ad055a2d0a4a7cb2b1466253451a877910c22e5c5e085450416253c5eb4a35946621144a64a33958e063a510ca1b10f1287e3698abc9437151450b495781ae255a50cc0d52149285e20e845c8b0b15940af80d70b0a14aa005c11d0015255e2af846a85cb0d542b1854508de25fc33c895704ae075c17283d8942303649e8496392c6116a503cab902f1281631c864b0bf128063258a108eab20141bc823d0ea927fe1c682cb03e5213606980288e8f1d1c9b7459182da21342c849fd848a4f4a3b9c34b24751d561dd87548b030f8484e91df0b021dca4fac2432511067e24184f104b506760ce819f102113061e984c093e31b041d4879893bb2bec09f8b0493b71bcc5cd49d7875e0eb457f49b98cae26e24e8c3a9075e2c0a4e6c48313991ed61e387b524ad273e3758b948467195c0e94223844608cc5d44223854a088a010c3b9004126ee5af86e916b126e65ba86e916dd26de58986e9161926c65f186e917a10d5e57e83571605167ea6a859e935b0ebc50047718ab21dec1f091e10ee217ac37c86ff0cc21aa410d8178821f33ac087499b836640d4520873d124d263e1578a94931353ec597498594162e2a4bcc625144125be5d58b5f052e2dd2323c7830c8d25b6917812492d32e9c50580951795254614b8b708ec34cac32b8760929f0be45e5494d974e2f541588b5a928b0a9c58e494385362d8a49dc29716e524661a58b04920b1bac4c4490381b2208423648ff85762cea47ec2bb150d23c65838ba302462df2476c8ed16d226f453f48ed854a0a9c54248d9830e2cb246ac187166523261538a9491870ae45a447ef820e049217dc6c106b20bea333c185165910ee09a843a8c432f442eacbe7283a2e7219ac3350ba917162989504851f162414742158e6a0ee472787790fde0d8473786210dfe17e418982150b8a4dd2147c667051d22ae2a186d3292922a62a587d10fa61f64459886511624a74a5b856e902b0f2c37690b28b0f1cc41e88e5d102a1bbc378858686ff0dfc1fc47618fc222ec3b048a386c651220d8c567036219bc06a88fd067620fa3aac261297a1d5243bc3b71c9d027e464809f049644ac41f41bd876606f41b0858290d70ecc0de8361114521163bc84028ff30ec40aa88b5058e0d84a6d9492852303640ee8290841b08347bd41bfa01e1f4c9f541bd83661cd41db8e4f04860f84163815f275a06fc0de85f902864cfc4eb883e8bb3091c37a4573876e09042ec85728b0f1e6c2c347c58f4a4e2a3dcc59707de22d4037911b1a2103be077876f81ce1dbc8dd408381a6020c081471b8dd23972389c3610439119e1d183c70a964df438d8547103622cc807871308cd1e5eab280a900090dc681d88a7201651941b88da288b311642b842ab85562bf23afc2b117c11d4e1b289028e9f022c081401d8caa007238ccbe1152a0acc5b1470786ce527237ac3dd21fd19ae33588c28daf03440ef828c8d730e8c1d08bf28d6b19fc00e4647876a52741eb824115e6064432386b5239e08ac35446b58c8e4d0a326c37f2571190e2af894c8c2f03648b8460f86c200aa11ac087046918166bc94af1a8116c623c85b1040d17fe4b687d08bcf05342cb45cd8a9a0f3c0bb81750ada03042e645e396be13ec5ab45cd826a25e22d6c6070d51168e0c18b308b432cbc27f8b248b03179c9ca41c18daa04a40e042d187b61c040d282d106c2477c33c93948ac305340a387528a372dac27f8b748a332cb4281c55d187913e6189937089c30a645b144c187a22c7225fd18b177213ec5d844bd96da13ec5ba40158a060052250c3cb131d085e1fb821681f31df407c44718a324a5a20cc15f12a1105e2778a6888170f544a74045843e01121ecc7370b450d361ce8a32867b01a4454431180ca21da17ec2411ce506b61ee81ac85f70e841a642f3878a301a024c38900910b5e1db88f085a7150c3cb41f983f21602167cbdd1cd62f92143c5310746018a139c8b70fba09c694e93ab1b4509762e186a884770a8c7ba4233852e2d72111c29b16a508761db82d6842b0ee4368874e83db09c47cb4181854a2c42082cb5f24462d4207ad29316a60a645b4408d846641e411c406995861064034406d829a1c044c240698ad22b0c0368105050e0874034840304462adc243808d28ba03d453f8a930a6206042768a95135a29e20c0ca95042a07b40c0421d850e01a4561806d020a0234a2e8a95043a0b4ca94421d811a01b45618105156e01a4a2e8287152a4c945558487076615b443188651166403c28d823b04ba0f4c981821d01820f54a6d833d04e50a1e5618069059e100c2b08105050e068c43a846a859f01a4561806d0ac20414243945d059e140c0d1912d029a21d42d0846d097a19a4a3142cf958601b4034945d011a1584082932507660f641fc815f156e15a4167814d152a54a42a5856d10ca403c12e83d10ff6195418842cf958601b4034945d011a4c9454a9529036b2a4496c8a8280d30b3c0da8105090e2b0c03683b30aba01c40348503034644b457684690d321a6c3348663082e50e42228179115621ac37d9087098101a6a0f809303660d9c238808f00d24ecc11942d7a01e0bea167c1b5020a) (q (ReplayFast.packedGroup 6 0x1cd40af8267212a10642c3829f17ba418c3ca8864853f14c423c89230ade1894432890108c5099e39d8531067a15240348d6f0ada21943e9900f0b0e38dc84291b51b6a028c08c86bb0c4a099c14f827c8b0f233432d409f80e2233404f86f3151d027e3768071013e1de4466858716c20acc5ef45878ace1cd40af85690a621d0c2c381a3212a1064440906309ea21942d887958fa6403c16745878e86161c2f184fb0f2a4d02339c1bb2a550b3e71b8db50146256204fc0710dda23341d885670e6a057c8618e6f0ce61b8c3cb834906c20d9c04f87b303360b3c4e9879b15222a4c9b68a768f372acc1508ae4859f1d5c153879b059e13ec2c3479b8532340a3cbc0710dda0ec41f383f88b0f1e5c5b08b150b0e2f7a3cbc7430b621e5c35f8a0f272e11e45ae479796ae1e569898bc28b632bfc2d88b108e872f745af931316251c662768a572999027e2f283e702be027a379c29b14f91bbe58892d116b91bb603888e5119a2784542458f975a2e8c5a9858f17551b9627a8baa8da31bb456f465989ea1b42038c8e500e219640c18b068d8f152c3c9465980e22394583865914ee31bc32dc2a7162119660af8b170a9619640348aff16262c541d681a30f262c2a32ccb13162a26dc51a886c8bff1ba43798ada890b2e6c9178b9284fb09f45a34071912201c2162d1ed171d04260af85651472559a038c071058a042454a82a717c1042629983d1021212146b787fb1cba195c2ff833d1a0d18c63fd8e5d0cae17fe3748bdc890b04241e88533090a1b4c430903d0f4e537c3fd8e5d0cae1ba46894485892a0f442a587310a66056c44385ff0ff639742b686590cb6195c37486ef10ca403c6d683af035e1d0444a86c682130f442a58533021235bc242410987a2152c299810910c21e9c31887fb1cba4b4432b86e915dd18c62b2815f0e66425424584ed0f2904261e8854b0a66221c2ff87fb02124b4432b8af08bff221c27985ff1cee126454945ff8a661f0c5ef8499176d0b160af81a300d20b1438c458788f2237c96942c580d214cc1e882c50bc61fec32b8b5c858b0f442a58533090a0b144e94485a5a21fec32b8a8e858b0f442a585fe83471ecc0178015802a068a038c0710a660b142c388870c6215245f383af090a43d443287d3201e38dc3a180a30c4a427c5e4879317c901c62b2815f0b8e01c2318c3d10e621a0c299815b110e1b941d7848521ea1fec72e81af10ca196432d86ef0c61121627784f30f2e35bc324856502be28e424c8a0d090a11ba3cbc85316ad1b9644385330dca39743748be28dcb13d45f145878aca057c1268071110e15242c38be70dca294c2778bc88dcb0eac29985410c5e43d443287d3201e559447187428c5f13cc24c8bbc8b0f057c2b2824d00e2221c32f86e51ade04261e88731047e0eac299815b21ea1fec72e81af10c6219443786590de618bc40887d3112a161c08481688dcb221c2a48e7b148d197e0af85650bcf28e42344485805e1392162c56511ca057c03480711496293c16285e316c614cc2a58e5d25b21b8c24283af0f2633a42f38cee890b33cc2f38cec858b293c0af8565149601a403882c517ce2a54a538bc8858b08fc1d584c90a66056c398854b07a229343fd8e5d25b215b496886590dca218c43288110fa605ac0b480a50f2e1e6c16288030cbe12143c98a92949f293c5f24a53a5a22a52527c15f0aca292c03483d116be152c52692d1152129362a589d30bff17fc9694a4b947250aa318d00f112a1d042d78630948f4b44549471b89ea1c6a522c2a5170d290605d86492a86006a3a6c3b90e9928fe27a8b6e947b47040938113231928e633483d90f5e0e2c20d91cc946b13d45864a3386a62e623ffc5670ffd26760d9801a932f13d441e8d6f132312645e8496981ae469a4a8c2b115fd253e39a85410b0925362398bba8487090c05048e59122225a429c49916a91e5e0ad810910221cc43978be688cb028c20c84648e9b1b4c43094770f1d1b463748ed880e315141dc93c929b251dc03887cb0c770104892463381761924319801a88fb19bc35342c9a0aa0f644ea42458a82427c88b845c83cf494c82a410d8836116a040c3bb03660d9c086899d016e079c164808083cf0d9c08681b3249a264436586d1048a05e4080908124e102060968dd50da6043492682290596020431d81e724e1026e1dd86d31baa0c14312805701350f0606c88210519035606a83518176403212ac0bb1d45035612a8c6f174e11f41e08b0f078e095406a83b928ee1aec2a286451baa31bc5eb8bc10a6e1d345e58797271e0d423cbd56d219d1d36278848324ae22dc42388e52a6911f612a8c6f031d0f0612a80d5077204ac5ed4351932e2822180c0cd25bd0aa62ae89fb11d1035612a8c6f16b62e145d3818f055209545878bd7172e0b0c1e0815b0c8a0e941608bc106022f6c39894fb0dd6254440c835101aa0f8ca6e881086031dd41808e6f218617943a642a984aa31bc5d38b5b08fa0aa45a145ad91d2118223ec18f08fa2e144b48bd688fb09545ed877506020a3c0c78e6f0df217e423e85ac84ab2f5412a818312990bae3618123295e417417542558f2e2d6a124c057076a1ccc37a82c706c2297411e824904a91e5e595894d2a360f5c519894f0e662e5c5eb8b0f0dd60eaca0e921922ba) (ReplayFast.packedGroup 6 0x14c424284950e7a507409f836917c908565978b2116622ccc1e482148e371c6c264856914b21e0c2848d6f1fbd1c6e3d6871b0a66205427a8847973650745f24815879e15242b692c710c604fc4598b9928022e7a3d6cb2d165e2ccc57d84f50f59200e2a484c90a6643d42b7832908f212ba2b5cb2d165e29e4599847909ea4d74a00421f88ca134407c813b00e20a0c1e78485092a1cf4995813f2016218c10f824b0a2614c42b5881517c51cf648b8b9b173a2c1427a85310f2d12162648d6f03ca30cc963886513ba04fc807848517390a0e2a48b2f0e7a2cc457d9063075e21943c987d3201e0a0c593424b8a921324831856d17c62164589421f8a9248fc2b7853117c5079620b8549099235bc2b68531178d078e2a080d3019e23a450b8028813b1cd42b1852a802f0d84163854107621ccc6ea86d306aa52543128639125e0c1404e88eb2236005c1258057081502761ea83b103c6087c0f28179118a4d5c0c6809d268a040a3cdc5330ec314bc585472b8a662c5238dcb1716221d8458240f980e2119407c871b165231bca2888030a9a1cac24b856d10c621943e9900f17a21e6c71b8db5236a028c3128925276230f2401c0f916191e6e24b88db21c11c6e09d807101f21c6c5e6879b1652200c586872b092e06845e948038e560f3c586849726061fbe060856308d51e6e1a8833c8e3704ec07c8b5905362f3224bc569132a2644a66420ba01e09ca0cdc6410d5103e610587ef08ca066c09d83cf01f20e5c38a8c6f186615742a6856d10c6219461e81eda01e2f9c5e48b17245e2f9207ccc6f0efa157c16890fb092e03e432089990d5216f48e683cf0ad230cc25f850f03d9066e09d819b072e0f3c38d87158a9a1c544d7471b8e3616c61e7854d02ee4c0c3f085330a5e22ec61a929f1861066e1e7854d04aa16c40cd84ed234e50ac06081770fba402c807879b0bc602ec50986f713691e6e10383751621066e2ae819b04aa30cc3cd45b184aa15740cd83cf0a9a469c06081772016218c2d88bc68ff322a40b447ef80e2471a38ac715234d1e6e981871b8182469a0f6c1ed260516c64b08be28417119409d807104161c6c2d845a189da545c0e185a08e37082ca2883971666545c637873d0f3516c6637813b00e215a4a28855d181a292c38d95170b6231dc3cdc95b119d16c6038855d18de51442b48069181a292c133cb1b16622c9c1338b3285a30ec42d8420ba38e2cb43cd820b0e7a2bec5978b1b166202ec72a87ef03462c64a8b8b2703421afc9178b33115a0b443d2940516411fbe1b3899a84ab1cd44c5420b8a8a1e6c105825518b5082e3cd854504161ccc2ae91a713f6034c06788e90052118450d86512a2e2fac62e87ad8a6606823cdc29b16591e5e1d7854d26064b1c2b6906902551e561d7889c8e9b028c86047438caa3bea39ec5310a662fca395c531109d1c6e298852f18d108ce31683ad04651bce23c87ac8ddb28d461b465b8a660f3c2a692c7260615b402f80c510ca403c32d439783460e5c4c5465b90ae130a28dc5330a5e30c225ec68b0d22074a095c05f0fde05a2052c12b0e99002e1d59565014a05a4019800a82772d940388b75163a04ec5bc84c1160214cc32c8b6f0dda289c9d5930282772c045ba813b0a3612f451f8499143e2dda09dcb010a6601c458e854d16ea11941d8856d10ca04ec5b382c706c248245bb8779288a489c43090af0ff2196a09dc53300e22c742a6856d10ca403c3e98863201624241e5932b258e4c0c5b781370276157c0cd896d16ed1bb628d92c109791b1e23985ef1fe1196e50285968b630d9ca2c446580e2474a231c3b92791070e2a08411157a4b2c366838b08b501c647280710386060c5b44401913e1caa0e1c07103862d920ecc3b329b5070e0e181d900e210041d88a7f16f22dcc5ba854b08f22c0429992cd0ade2d344318865067a22cc3e9865924460dbc5b3816b058e0d840519209201a2dda200cb7316ea29fc23c856703362ddc5808a0f26262db45a6833d0a9248fc49188650c4a1f4c2328ae883b323340ec81830385076603881c316ca31bc5bb856918de100444085490a622dd45bc8a3f1602076432490f525b221945b383612a8d1006637815f16ee01a45ba8b7913ae152c0d1879316d9099e1d686c683b329fc58092d11699070e03888e516d101c60e1818300e223945be41c380e22a0403888e503b22df4a2881c283b301c44728267067a076456b93250e362b4a0ecc33d03b22e341e884010f8614cc58144019aaa118c60d41d9867a10040ec44638a661962133c07104ce2e34540854b170e2d3c47c8b0284cf01c44728267080331bc5be42679502057c2b48b8d169e2c0c0ec854b07a2220496881a314990856298865883b32e245c68b8b039f13d4374886c83870a9c5c3408d8472019c04641bd8802070c769409f90ca105a038c0710ffe027c03886ed04ce29dc0e78215037a21ac39e8a92839f29dc992833d0a9201a41d885670ad221c454184af152215b443287d3201e118c54981d90ef214244d18f97039e29ea231c5670e6a057c9178e371b6a2a240518625212a10642314267813e1bb413380708b0f15246b78c330ada2194423858724122f8c8178bc68b0f2c4c8178b0a84cf099c466856703360a9c5ef4267919a14c419e85490ace)))) (q (q (ReplayFast.packedGroup 6 0x2c4c200856c824b1df423e405f8ad20af40c7810f0ad2009400580a5092a0b5409b81250c4214c402f8847179d04962b480a5024a2f8c5f28531024d04de1e48361058e0b5400b83b10a9a15b4431886529822f9c9048b16824b15a405283c90ad2029424a82d500bf15342b688650fa654cc963930300be059c96c813717ce25540928b1682cf245c5ce87971609043e2b480250016029415e82d5002e2cbc087894b16650526337864305a207543be88890d424cb49a8916e821f0af459885310a964b64043856d16420ec443282c706c2087a052c3b918de0292005c0250d060af416a801704d6043c005894b18660524636815d0ada059c432873107a6403c3fd8ed90bae26c44dd83ad035e1d0444a86290b5e1aaa005c02505aa005c4a584c9021e30cc15e82d5002e05242a6856d10ca403c0b381a50b1e30cc2a6856d10c6402ca328da300be0f4c43287d31822018c18a83492982002a0d2c10f057a05242a681671866049a0b3cbe517ce2d8c49a8bc8824f0b5409380168293099c59741278a9a15b443188b320160f5c358879f050209fc7b4400b960a2e4c48b800b16a1043e0128c6f010d03e61e98714819b19c4a1540cb8a620ebc3fc4087857a474a012c025057a0b5400b8569010e15040c781ed0196185406684ed299a547407c8487238605248c3820e819b0b5400b80250ad20af4301818f03da032c30a80eb04d61a8c2868fff019a3be407f810113da031c78d8ff70d261fb2066c219167a10d47fb40cb8c06021c15e82d5002e00942b4818f07ae218486080fd082215040f240b38a664b3c0b34087804a0b5400b82bd0ad2021c0c783dd07620d841fc40878ad20af40c7860305aa005c35a86a3004a35bc2b48509057a180c16a8017076207b405980d908da19f406580871ffe438c25d856b0b7a117c080820c819731b46b78c33042a15b2059c0250c060b5400b85450ea2162c3658902810f080c10c8f97260a3be2012c603004a15a412582bd05aa005c0c783d707ee043c16380b3019a1e2406586d3115613b438c81ad147a12248cc8086819b0b1c1fb83d7076203340ee81ad11461864339833501a3034412c40cd858e0f5c1d880a124b61bd43b186f90dfe455c474805b0052070433240cb8ad20b5400b8603004a0af40c7810f01660b1c1fb83d707621e246368dd50da60d54455862524de0c340ee81ad11460464065924704720a343719051026a1d3c32a80a3019a4d6409385130a6630ec60984d3216621441b787f70491049e2b692c710ca0dbc3e987f702d2092460940cd98da033409385130a66134c5f88bf520ca22e442f41278ada218c43288b30fa61d640b38bf4819b31b45f68c570a660eac27140b3858e0fdc1eb83b10142049c0d288d30cf619d413e89e68143091c06680b30141043e3018025057a0b5400b8569031e0ec41eb83f70d461ad4087408786021b5c4748029083a04a4043952e821f092c3c4870906aa043c99881e11155049e12587891baa1b4c3128057021e33ac1838399024e091c01480d1234d043e6ea862500ae0d541c689ff019a034407e8a20804b180c16a80170d6a1a8c30182bd05aa005c2b4878f0f120ec41eb83f70a8a0364087870714ba00940ee81ad114645d40dc90c524dd043e06c858b0a8a1c241ea81e10b2a166c08741e1878220840f08a0687ab0f54236828110422b649ab4707858e0ec4a4a86cb0dea1c140f588eb116a524a37ac2c707621ee227cc8b51a21043e18982cb09f2043c183467b8cf61bf449f46a38c060b5400b867781b2469a2c5c5890b162802335cc0d034518de17791a687ab0a34144867d0cee0e341ea4603857a471a177c55d1451083e10782ee8bf30b1c37a80010609175600093e88b0f528c432456ba2f2485c0814149829218da100c2012895138e2b6886310ca22cc3e987591f2502e6080926d00f702e403d42c5858a2eba242d10b13b62f92106c20d1df111fe335838b133224da1eac74711b90da61d5853302d10af616a801701ce0b5400b943f23750a0e301860902f109f667581c1129106ee39981ba837306e4a48892684971cd4399878882230e34088421590ca403c13e41ff8d46138a0f6c3b10e0d079623581ff08ba040415e84490b72194a0e7c241076e4c3a0ddc5450b0904b69a08b1281f3121ca304081a83a2e4200bc46501f2152409d8071042a0f5416383610376005c201878301020f3c09684950136218c432900b24361f4c0ba933512aa2c5c5f3813d02720492096c1e510c6219490d81ec81370f241254081965e2cc40e78b32802f15a400b87890805007e27a865a802f13242b4801f002e0d8416383d50135007e26483d506c20a0c3d683cf0a9235bc2d880c1003e218c20b90f51615007e3998361058e0f541d884c9201605d409a88eb0b2e17a444791750e0a24bc1828ceb0b36006498b812d282a11fc00f80810ea10a0e163856b0506218c4018b1714ee506c5884283a016486c9cc8a94837701c407c8465042a211409d83c9050606ec1b487db04950f26298872a86d304ec07c8465042a01c44228283079e1fbc99a41bb879e0d8416383b1099235bc61992c7260604d406088eb0b2e4e4c08c80190b0e11fc35d8305037625fc2fc421f9662482457d421588ca03e409d8071043e1c6c10a83cf0baa) (ReplayFast.packedGroup 6 0x2d841598183152517dea2886730bee04ec5b98b0116ee2d3429088bf29ee29fc12a8b6c8ce7002c5978b1f16622c6c5968afb0cf60fa49898b2904aa29e22fbc3c9001615341e7867313a217dc5818b4f17122e1c42b8793029117de005867313a21a845ae8aff16be17dca7b83e914fa2d5c12a8b588d43153414d8bdd16221e4c1f486c117862f349cb8255151d19ce1e4856300162f7c5c586750de62a4c0d2825503c619cc237467b965e2bec0e18b268ceb2c545f181c3178d19ce1e48b1517a22f8c0e19063178e219412287d303c1197654983e91521190e58a83e91625180e3018a808c5315244d04621a8da1f2a30dd35b218d186695e94af1a0917b63e98972847f08fc91045d98da22bda0cdc6070335175e33286a50b721a9a2e2c0ff018d16be0918b3e8553151439994d906d20aa20cbc0d9032d16b62c2818e8b472f740cf8bc28b430df4ab0459387161a922afc5130016157c289807100162c0c0dd8b8b03ca2e1c2a486b52ace2e3432a83c7061a228434888b7201e17122afc18316f9144e28983e90e76085423245138ffe144a2a3c0bb0ca20eec8204513830606ec0f285690f1e144c5d6451f98de535c8e941e583ca31bc1e4854700162c0c5c589d10016152428f8b888a8f0794a28854703ca31bc5f381e518de0f245f1865907a6168a2a3c1e518de146e10a83e908cb2c4c5e288e10135092627a8b8883cb0924005851b171a2df42a48b030a660e84232866f03ca2e245c5851f8f26418c4708b808a37002c1248b7d078e2c0c2998592897b146c25e821507d22f145978975013512f65f18b31078a12f228dcafb162a147c58942498ad2063c97582488a27163c2648513078e282c5f184bf01361682289cb1714162c4a124c51329ae0d3426485210a8e535c1e4851b0492105c04d8bc48a27132428985af0b5a0a5c2af45af97562c1c5d786e50dd214cc72e45ad8ad20f0c2d68a0b06a22c4c5f1878d0e860e6a2d6cb17097a2f922afc55f16a5168616a85690db635bc28486c52001166e1f48bdc8b330b3c5e745938cb22e222c7cbe707d22f922c5c4ef0341161e1588b4e8ad708545e145618cb22cba0c0c1811601157e5ac8b6314162d7a2a3cbad07d22eaa290cb6f16ee0fa45ba451b8a360924589451b90de1eac1e184bf24a22f8a289cb6f09cb2da45bc8a0b16e9138e27a8b1289a7005c0388b1e85ff4da417f44bf874e219499b886e84930f0c12444bd874e14cc1244137826e206a24bc3c30917494480f92a688ff192482a8a40843302c44264117874614c42a682190e92045a0dec1f7037911f62a085ac88cf14d44e644018d0623b2056c56501590f561ce8772877301048ed438d8c6607121b8c3df0ac10dbe25f9456834b15040d241cf816e073a1b4c0d3234d0a3e2c9828e866b057c3b5401785aa005a121c0b5048502c605889f482e70f940b9430d8a661d2a17fc3a30a8d02be2b189f8815b057c2724003815e000c05642d193e20b3a15ec7d3201e0af2167d23706e10af616789ac84cf081c13380a884071f4c10141218822111a08ec54d14621e541d7852f019649d44548da328ca047409080051c6d09a61d3826884fb35243f18d4684d314bc091825a84cf07b4453425b8a9a161c2b6424b87a64c0c266915c80c7152c03142498a9213d42cc420b8416492210fc61b0cba1e8444542198a6212f210ac82d082d083e94c907480c70f1c03141e58c8a1dd43524107916e1f7443281e50ad902a62a685330ada0684431900b28ca21943e9853307560da4ab280a9020e0676805815d024b1cc41e9819d024908361c083d904ae106c325953484071d34ab241eda01622cc0f2c98328c90786051897283ab282c0e08c1e838752bc3e9886509f6285412d41c1a3da1f5c4d941bf89e62e920dcc6bf0f3106960b0848b013905de23c8c4082cf030c8834149914e22bc80587a9029104de3e98136829305d409bd00b0e5e05740bb819d0255049e312805708a503e606c80f8824b51940028da2821f15c42b684790a3503e633f94148167129422940a582c61762043c2ff04d1017e5e789cf17a5002e043800b05aa005c15e8569076e09041eb802b031a02ec72a89ca804b2ca42798b248017002c01285690166029402f94cd01f22f8c24c8b1281f3265c51a405f8166002c276802505aa005c24381c31382017c75d866f0abe42a437b86fd11e609ec9ef405f804a002c27680b3038615a4052805f079203e427f8ba108ce2eea02fc0b30016009416a801700be19bc32190fb0efa5334290847f0d9a1c6202fc569004a02cc052800b09da0af402f8b2f17c62d7c5f28531075a03e4a668bcf12ee50748078009173503e62b480a517c614c415e8b2f0a82121c13989ad1625017e2b480250166029400584f500be125c586405f857a009400584f501f213fc16a801707ae0ec42b480b3014a1504276848703863aec5dd805f17220b1c1ff8009238606fc584405f8a62248424a82d5002e017c58440f98b422ca2059c02505aa005c4a5800b057a545c6b780f9135d017e1d786eb13be44bc8ae87d10255002e2b482bd031e009416a801700be19bc087854d0ad2002c05285410762190c16890fb03aa51643be81490a420d2444486410dc604942f685e122de43043f584110146131408c80b30792)) (q (ReplayFast.packedGroup 6 0x144c06b91a71749027e01780ac80fb006c4d7857108f2365462081c31b5d007e00d801f162e006c001807129ee2f2439d815f0b1e068c5e9401f800601c40af801b17ce1ccc04f807d175e007c5b182af152a144c3d98bd280fb027c00d8be70e662c5c001815f18de2f840838b6300fa006c47c87b30c51041e001818300362f9c5f28b170a66000c038833d20c60b94432409f80362c5c00180711792070c5f2407d83062a5200fc003003615a470085c70f1d005e04f94ae8007000c58e801f0006471c00b807d15f614cc083813b872e2ca2083c3d10ac101f658f83d10a962c9c03e8b31034249244d48b2880fb2c9c58f8afb295e1f443e988b310ca1f2420b8b2d05522ca200fc07d0007471c001801f04162c04101853101d60e5c09d8b6f16e6099c0838b4d201e079a09dc1e516de04ec1cb82730fea2db2105c01f0006471c5bb8b01040614cc09d80eb06a20e5c5a68b6f03ca041c5b987d3015225cc27980a321822daa101c13b16da0b9ca578b6f0a061f4200fc01f0007471c10182150006005c105839704de07944988599170509be24a85310e760f3c137865908c909be2988bcd0f7a11cc28d420b8a9a005c13781e504162e045c18a310f2a09c2105c1e529ee082a137c01701d609bc5c38b8112220472137d4f704de082e49482cf1789000e10a8203238e005c00181e504ee082c15ec397161909de00b8b02800714c4581827700062c4458687bd002a11cc584400381d6000c588427784de082e585820b161909be07580030ad5085610191c7002e08540f2803f00362e345e994f71792150424c802f0aba09bc4fd81e2842b080c8e38017007e03ac00d8b8d17c22554a7b865b179218bc24c898d17a5080e8e3821504ee080c15e81e505b22f44960898c85b30794637835105522d6414b8ba4857b471c10a82770406005c0f282db05522efc5c181c3179d080e15e82d90a66080c5e88bdf258225343de42038a660e5c1a88bcd16b21f243de8473116e080c5d942d9879e14cc32c8017171214cc08387d3099225cc05190c1299a0f3c2998630857b005c15e82d905b72f445e38b8b29f209ca16cc5450e66005c00d856905b20da42ae91a713f6030406788e9005216c46d1845d0fc2105445d929f2aa90b665e68bbf17061f24a2d94ae857b14cc15e8b870b162e0215ec533079e19641738bc484ef471c00d827717ce471c0f282a900362f4a13bc01b17c22f9c1a88942842b471c10a81e504972c541548b0c842b471c5888b1506a20a6c57f41d1857a2c7a0d0cb27042a2c7a083c54d020d04f600d858e827351b47b440c5803614cc2978c3480fb006c599403f80362c5a001c531042a0ea439883cf0a9a057493a865704661ef40d088b7117222ec4598dbf03a611cc26684cb201e225409e8139049618ac313868d10661d04062845110021af426187b70f821e7441488390006101c2ee827703a20de403e82db05b200fa17fc6591521007e5bc801b8016006c00f93f100e1007e1a686b5003604ec269801f077e15341e1837300362e2441782fe877f0efc00d8b8a877f147c1b9c00b06e61ad400d8b87003e006c15d8a80803f007c00d8b7c86e7005c00d813b148a006c00f801716f90b9e2778268857b53dc593426d90ca104415e401b84da152400d835116be007c5d582970d6a2dd204fc7d3013d09b627d826d129e1522172c7d312e6028c806426d89f615242af826d0386255c5df426d92ae2c32131cb1103862f0a106c563034a098c0f1820d08dd098e0d281e305c908fe5a992d1160d006e2b3854907d2125c00d8bcf162653dc12a8bc4803715242b383e9092e08fc05d83a90a62007c2b486c1254e126c24583590a4622b41df8373100e0b9c0d4801b04c61e44327863d04da2ca43868b94892f157c25e43e9803e2eac58383e929ee2e9412a8ba2869b007c6f0423f847e1ad42a4423f803e08fc5838b011626125c58a423f89f6007c1a685490abe159c2cd896f0e5e056c95388a711621eac2e6823f16a5173601888d08b3753dc00f859b0b9a0bec1e1852100da2db22e6cbc500da2f3a2cdcba300da2e922b3c4fb0a92253c33a4549803e2b0a27dc01f23a508fe5b4823f171d007e9c8801e853f09041d9905f1caa28ea00fc4d1003e060c14f8069003e13ec2a48071054e14822a4c01f00e20a7c034865d110d13ee14f8069110e007c03894510b362f7a00fc5690a92007c09d8b0129ee2db40c6829f0e6a02ec72a813b0f66148200fc569282e159c2a48017053e0f2400f833d017639542e68b03163e24445c18b890cb613ec0d18b808b9b17345898bcf29ee068c5e245cd8e6a4a9c45388af2016205c2e6867b0f662ca22e6c54d0ade15b423985f70b9a35ba2fbc7350f66146e58684991765007e28d8b03163e244400f8b888acf152400b829f28a21cd45c38b11151e53dc05d8bc31caa2f741f487b3179915261e48017053e51441ed8bdf16ee2cc45c586f3152602ec72a80bb0ac615a433a8be303464304164883d17761434a0786c6853f17dca288673053e2dcc5808b4d2626060c53f429f8bee060c2fb80710ce61a842b3815f0e6a1a8c57f8a7d29ee2d5c20c81a3212a221c2a4829e8d4717dc038867305361a86a288b5d16221a840c18a8e8d4351449cb86c117b919ce2fb945117be) (q (ReplayFast.packedGroup 6 0x49443787ab027a144c2ce8ba50f9e009a09ec989164504968058124820b02ec82f40638066041400b803300c62c2c15e80030a8e2bfc0f2855f16222bec09e8b07255a0ab457e413d83ca2c44001854712a1018e019854b002e000c29789e900c6219c58387a518de2c4458986c30e5a2bf495680ef83062bea019c017007e03bc019801b17ce043c09cc5330006006c0f290f50abe2f844328b330fa6403c4ba89731b6a215c5d780a30c4a417c5b14033807e00cc00b40ef81de005c01f80330036043e1cb8bd281df005c01f85450006151c29990f510ca1f4c4b980a300362d8c264800301b21174081824f22521712019c00302ee006c5e48bd304d216745994017802e04e4087854b01de14cc2b68865201e00cc09e8181104605fc548413d8a9614cc2b6886311662a4c5ce92d123da0cf45b040338a9614cc2b6886510de1eac43188b3003600cc09e9263004e08fc162833c827b2eb45ce834b004d04162a58b150a620412087c017007e04f40874139802e2b0c09c80ee8303000c19e83b3103a43d209cc3a70a66000c09c813d0a9606bc2b6862510ca1f4c80789731046028c548905f02ff4b445af413d827a0cf400d8a9517ca52a45b141398a66000c1ee810f0a9615b4431886511661f4c4b98a9317c6028c0538b61067a0a7c42f81eb1025043e00d8be681df03bc298803f0a9604162b68865201e208c58940ef802e2c5203ec07d01ce00da03ec241076614540f589d50f7e01f200bc10f0a96005c56180ef0a6615b4431886511661f4c4b980a3036a4b4408280030ca2417a077c13901de152c5828b13244631bc45d85110ddd03be00183d70ad201a41208c0d01de063209cd325145500ce54289b31505005e087854b002e2b0c0bf8533074e15b443287d312e63c54019811b033a31bc2a592d10ad203143778479027219ac5ac4139830204e20cec54b0ada218c001826b033a060453c417f95860ed40018a7702fe191c3c18aff29b60aaa0c0ce35000505fe53b810f00062c4c58884790ae2218c459817f161a541c8e3417f88f2000c0bf885f05722bec32a8afd03ba039c146410f807e0604561810f00360cf487a8485173e2f94433903d069e1f120c0c03f15860314087c53300362a545b18c6f08b211e45f040c5800615a405ac7330ca201f605a818c802f005c619800300fa152c2b6886510de1f4c3d580c5074e25cc78a94af014606044fb81af24c64c8c312876716ae417c47840c5802e01f40628b0a816b057c1ee82410766417c1cc80bd016a0b34387839500510316619854b0ada21943e987a3030101f600b803f02ee03143ec88b1003627245f3401780fa152c105801704761d8403e820b002e152c11d8b0525b22c4a00bc10f0382075400b8b92821f043c00b90f510c622cc8f68b92821f152c0878863116647b4582410f882e308c54c8c6f021d082e03e854b0416085411dc33d0a6615b443287d31e2a52bc4fb92d116ad0856105807d14ee2b0c637833d0429082e44b820a80c70f1c1ce800310f6018c3fd86e306920d5c32a89328417132403e854b0476005c5448ba325a2082c5ab423b958613241058c6f00fa29dc10ac54b0dde0acc57f420b8006006c2b48241207a4b54a468e7322ea0d9452492b482ef006c105407d958631bc10a87d310ca15c40bb807d00362bac0e18af682ef006c0bb8a9c842b085401f80c5867a031400d86191529085600d8b170417005c5e442038ede0cd20f3c80526c60ba455e41a180160aec5c34139963605fc5af410786ca4e32074cbbb022e2eda04ac2b116a901c61cb8bd0803f0aa40ca4003812a000c0af8107003e068c5b7401f8006025403884c901d21484637801e813f150451c809f08dd041e00f8095000601c40f3810716022db4a7b8c6f16ed041e04a810701d60cf40d040e9800601c404a801b09c9007e00f854b000602540388139030603a4101833d00d2079c5b98b0108f214cc2b78863116647b45b382f70a41080e5a68b7311f22c020f3c095000601c4580801716d903a6001818301d104e604a813916e60aec5b441a1969a0abc5b44139812a000c083855f14fd041e04a800301d2035c8d38b6e81d3025453f409f88b64cb420e809e815b2d8449e8bba812b02b40758095003e0f44001807102be03a408381a3027206846378886834314cc32c8c6f013623845f14139961a31bc321410781d6041c09c833d18de19d436294f7272e2d5a09cc5330cb2005c5e2410796162c4c29793410cb21e8c3fd833d161a19d432a813881d302b400f83d1000601c40af810701d214cc3e18bdd034619645e640e9800601c400f80ad020e057c5888b130f9211e40d188bb01d22c32083c1070f361f0a0c0cb15295e2f1a083c26317b902b604a801f07a2000c038815f03064c9405681a305fe2a2a056ca77074e4c9416a89f7151205a4a7b87d1152622cc3e48c6f151d02562b493ef003e0f44001807102be025405685132ace195445088b7201e4924083839b030204245854107974a068c5d140ad800601c400f809507a2057c53b8a8529ee12fc5218a8903461b3a04ac01f07a2152c00180710ad202b41ce82a5020e144cab386551142408c45b835906961f4c04a824b021252bc5e24095979a02545cc410780060a945498a8f0b8e08ea056c071150a) (ReplayFast.packedGroup 6 0xc666412d800632d2092c00308f504860018a8c823f000c690411d800634aa08dc0031b41045e0018c72821f000c6bb40ef800634ba074c0031afd03361d5816481970f4c2a98077116e1f7490c81750dc610ea062c5530e8902b606c818a8153179418c81470fe61c1204dc3c70331026637e93d880e31cdc39c817880d3153c398815b0a720dd480588b328ca368c90c929d0de2133c41a8099043d018e05d927c807f0f1429c83a121ba0bcc09b88188067000c9bf402780060892012c5570a5500761e39256803713c48758466802f000c0be40158bfe1762005c0031ac1001612083b70ae60cdc12f40038016007400a81e5000a000c0cb8b82802b005400e80050006157c33b8b82802b00542a58017003614cc00e80eb000a000c5c38911163e0f4c0128b8b075e0474a1d8149040e2d3a012c01d000a006c07580030a8e2d3c054867704922e0a00bc025000a005c5be8b87022e2c7a012c005003a000c5c58b7d170e151c2c3401d802a006c01980270a96009400e8005000615a45a792d3127a38643e98b7f0c4a2194338932d285622145c04033958600740028c6f171500965618005067a006c012818109de13cc5c0849916fd00960028ac3003a000c3238b8a803b00145c3802500360074013800526262d3a012c015003600740138ac3004a125419e80330301009e0028602804b001400180150a96007439d85310036018c01f8ad11a8e009413e8479004e3392031c01b003a14c400a854b000a15b443287d3210a018c0c089f725a22d3a031c0050c0606845be403f800a13bc19e8b870c0623e45a7402595a234dc15d8d46803b006c29980150a9600140018b871716180c23c88f905762d3c5be806905ea080c58f401b800a2c0a00bc01b1719005600d8b8d000b005400286170005001601f8017002a0074002806309320e5c001801b0c5201c401284f3179a11cc13a8923061a2d643128105037d009603880eb00062edc5d9855f004a03a41338ba128762d52038c01b2add018e01f801729ee00540018bc300c619dc5df4063802a006c01f801729ee2f2407580030abe07440658267022e23c4a1d8b56802f00fc00a801d000a018c00b8bbb09e601c200bc06300e214cc031801b17ce157c00b8b3080c7000c33b8e7a807f001401f8014806713cc299854b000600cc24c8bb7057611e40138ba080671324299854b000615a45e182bb08f223bc013c2f10add005e0f680172181005600e800509da000c01385330066152c00a8063067a221c04d8541090e2f8c24c89ad2a5221942b7847508f203346c0409b8006274c2f192d30aba469c3e88c3d01ce545a031c53309da13246b794cd17c61504136809a802b009c019854b038613d427f833d110e018c00a84990d8254a49cb8b54802b2a4c00a80ac80c719d45448b570d8a4e5a019c027003626bc75d849917cd009e58984e3110e04b427f80ee803b001401980c5072e00140198003003a018c1d380c5004e0f5c00d8bd3179e043c5ca81832a122ca2087c033000a5334001801d00c60e9c062802700362f4c2a394df0a8a0ed4276818316524ab409092911682036468b4027800613b426484f50abe009ca668b2f03da1f4406c862308d5031600186771add018e0198005007f04b427182bc80670074002806318de1ccc01f85330066152c062833d023e151427680030036157431b942b234e27ec006867d01ce05440ff40c58036132427a8485095e0ca45cd8479101100ce001801b135e3aec013833d006500fe271833d15fe0e9427186ed007e04b45828b130586488c1a784ff116e079c5844063803a31bc399800500c6152c062833d0236151408f810f0a96000c4e985e325a623e4a8385190fa1047e545832911f2537a08dc0c50e66001409685430dda043e24391c702be2ad2077c01516110316031854b003a00140018569099213d42578329162623e405a8b5e80c700740028003003600fc4d78ebb018a009c019c0330a9a38d45994033802a006c5458d0911f20ca2013c01b09ea2f9200ecac30a8a1ccc2b485ac802f1f440f0400581de14cc031854b0ada21943e994af10c622cc1d3815b0e62001401980170006009c08783cd05861fec4088655047a21fc00e410f83062c82013c0ef0a66018c2a5856d10de1eac019802725b226cc5d54027971e278c01340ef800a005c077801700660014031810f0a96047c1e68b1502362c1a08fc54b184230741e3811b92320a1a087c5450e66161457d4063807e018c00b801b17ce53dc09c810f1791018e00b80050a8a1ccc00d858516650016019801701d6001408d806301d6046c1e9854d00062c141e48b150ada1fec98183a910c60c5432a80c1062e2c1c11e9228823715340ae800304d614cc1d3825b0ada047c08d886310ca04942f64063802e001401980030a8e2c1457f83a500c62c1c1eb92651625018ea0e8b0d0006151c57f83a50a9a0c541cb89e91615001601980170a9a03ac001826b003600fc29983a704b615b408f811b10ca2554a9987d326064b1c00289728067005c001826b01d600cc2a5806302b614cc1d3856d10c621943e98973295e3c5408f811b024a22cc09e8183003b2c9c597813b003a217a09ec00304d6005c07580330a96018c0ad8533074e15b443188650fa625cc78a811f0236))))) (q (q (q (ReplayFast.packedGroup 6 0x602481890006060c32a83dd00860cfc1a081dd050a0a0409a86e1073224b439a80010bb6013c171949f008a45b410b8176809f08546df81e0808b0c84217826a80870f7430783b1058e0d8420181890006013c08c805107de165c0d681e9008a0a0409486bb23f648441a582170202010c02d90c519a624b436a8210808b01441f781eb008a165a028c04f023206240018361058e0ec430783dd00a207a419d808706020c540cc8aff273a1aec675802905b647040bf408780a207740f4804f02320624001840306c20ec430783dd0ec60a0409486bb23f61ab4908834b06421e2410b85a50202010c4ec8087085e06649ce8afe825307740f482c7060a36dc2fc4051809e0624001818308060d8416383b10c1e0f74a24805102521d8c0968ac5248e22d418287890ec61a6c38282390b1a071a096c76307ba512400182c70df6136c3c485a50d3604b407f80430512091c4f3412d889a04b42e5956a82530b1c1b08183009e0144022c045080501462f2870322ae446a027c18306c20ec430783dd009e04a42f285e9051a03fc2f0805082530ec4163804f06c20c1c356947f05ca062400183dd0cca09ec19880d12995014616387030bd2512411c84f8809f0ec41b0858305ca100c1f7859703d207ac462840b050201160c48003058e0d848ab83b10c1e013c1728583060e0cc446283ef120e102c022920304fe040a027c18900060b1c1b0915703060ec41ee83010232446c4f38d99025233ac027804300a2016c35d833907de241c1a582172a76040c038827f010d0d2e0a8939d02710ce619d84db14e204b6225812c862b185c18a4331858e0f741728583060e51fc9c988c50d9a199218ac361058e47e40c481bf055a05da175c1890425090e0028116847f52bc11f41cf803e05020a5c95f1e89051603f801e81df03bc08f83d1021d03be1e383c301dd035e81d81a0803f007c06b815f028a068c1254145a9ee06d2084c6411439035e0e781ec803f06d406b8109003e0ecc8dd80e7048227140a2814b04863694014401f835e073c0af801f288a40f419892d523de1a04a1540d784d606bc0af87330a8a0ce424081cf01ae068c09781ed049614dc8de81230faa21240d082c10d86299417581c3094613b41b7817706e210140448446803f31bc00f4109a7de035e16481af0242060c10380d7219e073c0f68005036a070c0df810906960b0c91c824a8593000c090427780060c0a0e7c969060502de325891c816300140ca409186c6232a002c00503060c52002c21302be1ad413b856506ae21a433e81b50a720014164806f83da53dc1254005a3760f8c120809100de02c40af8005039e0edc05b83490baa00a21abc26b056209de0c182068427000c0d74005a3760f8c120809100de02c40e780050c3e028c13b8a088413195c94f8dbf1b561a7c45b41fb84123e340fd8f6e8413084c1048f54869b3dac7338ef51dad0cf618d833708623ba219bc43508663f6a18dcee51f9a10dc7e741318636346c28e81308637346c7e084291dd105ce93590170e3d05a608c87b080430c6c0df802117c21ba48ae80c121f1008618d8b1102d204641d080210846132428585590aa20f141f58bc30b4614f417c8b870afe1fc45cc8bdf24625434453834906ba402c5a2817311960cd61118b7280432c4418d8bb717860e842a883c505f214dc0cf8b99170e0f840108bdf2462543445388af06ba402c3d48b452666552404588c682d30e845e185a305f213c429b8b87173205a41f087d5004221242338bde86530f1c92b88b920ca13c42a7848312550c6e33381be86331ba41e38d4c862f1dfc85f4315840e0a941344143828653a4014430d84d20a6c13541e7830a0672062c505018905960be81ab03cd04de09b81650c5a1c7c0a84303802e048217fc9870fa10bde29e946b24f90bd62c48a54801b05840688717001a0ba2179c05704022d14178c68f1d4d0ba602d88c505cf0e4c1c080570c4a3772172c39100020c0a16dc1990d7e05f213ac1a109e2092a102c3b3278d06c610282c5040e0d240d0835903da06d413a818f000606bc16c826b05b606fc1ba88b303620a5c13441b185ca06c42ce81c124ae0742172c3c3078e09a40d881c085b7000c0d782d9056209aa16cc0bb13350b1610381a102420d640f1c01703d906960d281e3101d0aae001879084bb16f412e412d881a08e4769812c816f0edc1cc8879066e02dc15542bd8a7227c2155c37d285d035622080470841000e00180d48553000c48542878006342a13ec003063509de0018d6684eb000c9c7427380063292102c003040909c60018c7484df000c68c426d80062caa135c00316b509a60018b7084cf000c6d342638006355a12dc00318cd092e0018bc08493000c6c7423f8006364211ec0031b2508ee0018c6a844b000c6b8421f80062fba10ac00318c1082e0018c70840f000c5d34203800635d20ffc00319cd07b60018b8483cf000c6a741e5800635420f0c0031aa50756001893883a3000c5e541c380062e5a0e0c00317b506fe0018bd4836b000c58741af80062f620d0c00317ad06760018bb48333000c6874197800631620c0c00319e105fe0018d0082fb000c686417780062d0a0b2c00318fd05460018cd08293000c613413d800630ba09dc003187d04e60018c04826f) (ReplayFast.packedGroup 6 0x1dc414791e10d2a028c2f586f90cc228243548179069208da03bc19d161214e403b8b9102ae1dc480e83fa80ef0674584877b06a625e40394061977200c40308d271b160f0c14b829d074633fc65e8b0905f601dc6a14099813200c4052829716d502960ce924516a902660188061033a348c6c282970eee380467d407b814a01de0ab81b312f62e42018c19d010215ec018824d204206740408559142100c65aa8b0900f62c940ce808107ca1f342bd813b01d60fac1e280310282026403b881920164cd40608854814b360c17d8d3c81330edc04c87dd0576412c6c14099878a4cd499580c11722029417e8b3c806306741f287cd006200bc2ac8099048214f433f918f25e61bdc52882ee806306745dc857b00ee206c3e9900f0062257c8da860480ef0aec0b68b86806306745dc85cf172200c440d8077177504ee040819d093a04ea0b6c9f3177104ee584819d0af601ec0b6881b02e6064455d8a8f04820adc558813b159e40d40d980a30a4a401209dc9b3027506460ce857b24f2025467d416d961205b40b9cae324f233f20b6c99f033901ee03d907f010301845de407b80c24fc467f406180c22d54157808080c301ec0308bba80f72c2403d8b9117720674018899f103501ee03d8081056a2cf203dcbb902ae01ec80e876680f701ec1e3819d07d6206440d88b3201e495c8da814100ee34e20abc36302ad020603d8a8680c305b40ce807b16122ee404092450c8a376c3c080610a7e155c3104081810201ec0ce8ae118c624141518b911a46261c40c82b529f632dc1ff8b8682db067429f815f0ab605944c0808100f605a43228d23052e33ea0b4c2f721f10596399816481030adc0404165a07a19441dd900d08b602f425c81728173495c5dc408180f6020415d8ab08143107427440819612020403d819d0576416c4c08aa4810301ec04080a10fa2206445382bb056243745718abb069238dc84291b501460b844cd8ace8143261c0ce4081833a0ef4040807b05760ac486e8abb077619449fb824104c206cc9584081a0b601ee0b48165005e079c0ce853d0aae01ec62a80630176193c72a82a518be03642d98827017101ee0ce85570a7a05a458483a102ca00bc1e38987000e0a9440c83ed06920adc0b680d901424bcc32a8dbf026a02041b489fb11d200a403d85b282db34941a88ce2810305b463d8cf7271a02020b6c547061e02046be4169856205965db816502d22ee40ce87811766118c5058b7e82d32edc0b2819d0f0217d45848bb1177206743c088c108c62dfa0b2c16517762c24003819c82cb06740c28b2482b7229c917415196fe1b045dd40e984f246f2052cb91005e02941a482d6814b05445c88b0921ba20640528303211a49e407440a5972200bc8138b0902a2437440c8dbb0c4a0edc05283dd273e0904516802903d20a4c5de857b24f240fa0a8cb91005e090443b8b2482934ca4a399334827b06d40f68123049504ee5c88b25161223f41588539005e2d5405d8e55054a2dac8138b7f09362ee203ec13904d609b4075815f00fa09a209cc0eb0be500de1d994c523a216e401b41378e2e26fa096c21f02da096a08dc1c30242078c0e083cd024206340da82c305820d3c00f83a70e62056c12581d10a8252ec92b8017035e22dc159826b0ca21d5206bc2bd059d034629c82330411021e3c0868480a3098c08786eb0405005e0df8049035e005c6378207038607b415782a304d609a481e81910d7606a41ea90331365012616481ae80870d4c2508b10806f4c843b6402d86360cf419b8ee68003062400040138b1a2592000c087030609b401681c10086004c01b8633071a084c1d4804900021b8c90c88b71172403c3d2924900a22bfc09c813b027a06ac3608f6b0e7e1ca439384310c4a4cb40a4405180021b8c90c88b7201e035c1094013805a004c109402d806e0344016840900a2034400086ff0df219bc2c9402d87ae034400086ff0df21cd4192802d0cde0fcc04b85d6805b0004196802d006e0142068c0010eca1d8c3be87010e6a00dc024804307ae0fd408d812d0482414c93d80d1066504b60e2817707ee085c2e281c9050e05942f881298d163eca08dd43d0b7253140284045808a07fa02ac17d0c5a046a024c043006e07b40bb835b034100de0c1826d05224ab40e0402d80020f5c01b905301fa179414f40018312000c0d780010252010c0c18539034207540f6826d05a20702009c0430e761e2413e400180020fdc00083651112014412083b307ba0124009892d00021cd401683230fe603f4132400180aa0624000890724820142094c189036901560c481b500aa1df40c481c103060624001812904da530445380d7035d04a60c48087808607b202ac3dd0c9a0fe2000c001008619c40c4827c808b07943168b868003011402483f50001009629e802480930f7492c40018002011614091b28003000400888e900b601141ee892d009239cc0c4810307721a64028c177037e013e156826a8093000400888e9008a062400181830caa010c07f8285068604d4024823100a211f422f812f082a107c30888a50b4a1b7c0de81370272013c2d78c4c80a308c431286990976445c0de805502a205a409c4049838a44a411c84bb08bd01161ee8241002608a4496904104be099447383c08003000416680a10051)) (q (ReplayFast.packedGroup 6 0x48e0318b330382156c235410580c62ccc0c281c080c700ac5d781c1020a2d8c09180eb00c62f841528130824700ac5d78a95138e00ac0e0816f020a048c5b1413184662de2091c063031504160158baf0ebe00ac5d7898f00562ebc082829716f1041609881c0816f155c83b927c8057070458b81d707ae02dc1d98831031209045f38151020a189471780570f62028c0d1812304be2e3415f802a816f07040eb890d17c202dc5b141d783822de40eb8a9503e62f8427082378a7a1e1c8bb85570766192477d94f524fa116c33186690b7a10f405e817908420f641c482e70a5a184a0f9cb791192075e0c481c0816f070411b81c10aae2c5c29e931317ce48f402e87850c72090c05b831303ae432c5c6812f024638220a8cbd302a22ccc2a881c1162e0ecc4188be7048e0f5c1208239020a267c06086250c9e1f740f98057265624b45cf424797ce2a5459981c116f220949d04239838205445998bd30472090e33e807e847309041eb81c110622f9c1d98b17020a267c31289d50fba015c4969533266908de0c48a9482a3061c0e04105838220c45f38b170766417c82580a30fba38dc3ec88b1236a08dc46a8b9f20be02f408287bf038214f4995863702a108de0e0883117ce183c5f286c1171908ce87c80d91529048e5e48123162d08c67eb8fcd099a3d22114c229056a0ae45d4422991fe2d12070c717004a038403f4225a962534459d411f8afa00b206dc4570d3a036a019c033037e0a9c08f421f92ba1c8a02fc48500bd06e629a81b882a722d49ad8152843b51a447d4217860607b210acc6f035d083ea888a23041e0272108c6992855021e282808680c71924031420d8006090c00b401b803648c2101c203044a495c08742098b7a424a0ffd0cb016d07ae2a78318824b108c0924031885a00c20f4c42b006101d603a803083cf13f401841e588ee00c20f1c42900610786213803083bb10cc01841cd89ee00c20e4c4350061071e2188030838b17bc0184069856201a20a1c3df028504461c2811080f7072c03d41098aba04220dec4270bf906ce13b91fe835703ec31d41a989ba264a06ac5bd01a906760c2800482570ebc095411189be04420c8c07111ad05ce0a081cb110d05b6212803082a31e9c0a092a3110d052e0138120827709041d983d7073104a60b0802481c3124441040db881a113c01840a9815204a47d540a98d261a247d7404b8b86439a009c3e303ba413c17e80e101b605ec32494ef00960d1c4a392a5002602a200ac015151504c62ab928e817319041c580712a0500b6226802d0061029612e84208017002c7dd4099889204c4018409587e20fd41cc40818a720ebc35f9231090622b445788490f52127c0b584050db101ee3bb820d05a6062a03bc4a5144901864cf88b6806300c45d0819d030e2ee40ce8b2500ee2dfc5848061010201ec5de81cb17762a1c9918b55076628bc37183db0efe05441fc8349113613b494d407b81022a1c5848061295e2ec40ce807b176e1e1c6378bbb0bea221c15e8bb880f70674584807b000e2eea03dc19d0e661e1491e805d0d9202dca0d8b6b0aae4a6c33e84a7001a4bca03bc08100ee01840ce807b0f0a2c245d88a871c0246f45aa407b80ee2c9458480611776421408c83b1033a01ec5c882c706c212dc9c98a2f177901ee5dc8b0917760ebc03d9267252a2ec203dcbb9161201845dd8e37014606745de8bb1150e28bc85b91bd05f217945aa8bb30dee026203bcb2500ee01ec4308bbb00ee2c9403d8361058e0ec40308b09210a0464a3f84b7052a2ef203dc19d16121dfc03d84b7177901ee04a819c80ef01840ce8b0900ee0464842807b012b1e145dd407b9612018403b8119210a21845dd4077964a2e441e58095014a2ef403b886100f64cac3f088bb01722ef203bcb91033a1e14a0e8076814b0254592819d161240443698bbb01962ef204acb91033a2c943bf809520221b5423840958312072c443932b027e1f7c4058189145e1b8c3bf85590e6a14ec1d8914b0d9a0b2c359830b060e1314042834906ce3dc418f94f5012602540e682f308a902664ea927c812b28bc29d86b31caa0272030c19d012a01845bf819d0132072c3e888b30fa62ee45de921900121bac5c84099833a2eec0c387d1033a2c9404c877f130e2ef204ccb250fa2402c58483af00c22dfc5dc87d91162067404c8bb3253614049188bb081334cac2018b90812b061c5924061833a01845dc80951776072c5de87d11166061c59292c5176502563ec88b120762c22030c7d91162067458480610f0a2ee481d8bba80c30674584806117222ee416085f5176101860ce8187164a067416a8095062e01843e88bbd176e04bc0ce835f1772026436d814a813322cc94e923d00ba4b542e0860d0d123d0204ac5f5033902060c4819c80f7067403bc189110d018658480610fb222c481d8bb880c331bc5dd4031833a020401888370a7e01dc3f8820d013a142c246848f06d223a4057403180c20a94584806100ee079c018819d18be34941e28095133e269440d834902da0adc68a82d9191901de47e8061806202645dc80611a46360c1e18297053a0e8c67d8cb700f62c22030c03116d601841e18297053a2eec5aa8bb9033a2c2417d8539185a0fac03b8c9b014a2e446d4881b06da0872052c77b0ab2) (q (ReplayFast.packedGroup 6 0x2c8432a87530c1e4bcc3b6803716322c7c00680ed06b602a2008c0110f0a1e9c2a7807b012a4bcc32a8dbf0eb22bec0308b30812b00443c287a700f61d5c02180c105ee18944b382f50e0a45747a78afb14f22cc407b8e2e80231d5c0218011110e43e417b896705ea1c147a8807b936226dc3748007165d004687c923d0c961ccc03d816100220384a88407b80ba1ccc94d85570a7a01ec8369469001a009486584a7092501ee91e864b076a0174399929b0a7a010c259850b082a01fc38b8133228e16d436e849311d6009402f8e0e8087025429e81870312010c399805d0f0a20c40a98557253641b4259807b1131010e04a8189030e14f404b887322fe010c08982f702a604a448787390ca5025e87c80958042025c13b8545000610e413e81210382025413488732836429413640958342000c606827703da0ed42a284390e6607440da818d1492046c0cf856502222974125809506aa0f6413d4097804206bc04b80ab833a052a04bc1d1026a05541368551031a00040da8269079e05d40d087dd201e236c917824a810b4e843ee90450341010e021824314c1010e2ab807b004a044c021407b8aae0584021d17f08d500fea9f8dda804300843ab807b007e1e2c01f8ba900420f1c0df85570a7a1ccc5ee8b1100862d74328903d08b649f4051804d010a057c0b284b9178614dc504832906a62f345cc814d219e14144e1408580862d741a8803f031501ee03d803f004206fc0868185130204c203dce0116ba010e01f8ba9008624ec07380ac808743e40df4021837e155c01f853d00c600843bb8837008648143f3837b0cf241ac0ff8326808706fc031803f0042010c39a8837004a1fc4276807b0eee1b8c26a81a902a202fc41f40438eee14f48f08a0512c60a5201fc1bf007e1e140428187021900fe0df929b037e15d404b8b2d007e2f340df8b11008601e45e185a317ba0be45c384031731010e04b81bf010a04340df80970312037c01f873300ba142c25984a720da4d6c174403f837e010c0df8b110eae02ac0c48097007e2a3c03a8b2d02322d7417f80cc815706fc46c81bf16221e145ef83af17ba250406580d717862e1c91884b7114e511c5cc403f807e2f0c04281bf162214dc0c48a8f012e2cb406f8b5d05fe4af204bc187037d02160df804380c6061c0df8189151e1dfc06f8b5d0532145c5b9403f837e140401f804300c61dfc94d403f837e14042aa853d0afe00fc010878a807f06fc80886d3007d010e0df80430f0a17d2021c1bf16222f7c06588d8807f06fc280848720221554373803f00c642544c5929b02be062c3c2810c807f06fc280848720f6404401f8021224228ba01fc7770be900860108b2d007e4fc4098403f830a06fa010cbdf17522f741e2808516220bec5c38021092a09545e68551008600fc5cc834906ba2d140ab8b5d04460dd45b9900b029100865d48bdd05f62e1c5e180212a1a2f341a9835d17322d143808157035a0cd2042cb11151e2ea41e28bdd05f60abc5c38b5d076e04c4114859f02ae28ca007c53d010a038c9e1800f01ba0272007d3c3001e00ec2ac8389106e025c05580df222e0262071c0850ab21cd429e850701c6039406e852b106e025ca34911721ad039629e88f50712083a071c64901bd02162ac87350a7a4f0c042850502e603742958ddb01ca062a042c757010a0bda06ec0bf01ba28bc09840dd8a52544400785590e6a1acc26a84930a0e246c03b803b08d21da407940bf8ab21cd429e815f0a56430c73784d50bca1acc38581850ab214f414a80dd01c602bc0db850708264a6422d801113aa02fa0dbc3e70a1645ac20c807701e702ac04c40df80ea156439a853d03160f6c85b8a2f0766179406f90cd0a0e14140b980e50a5603cc35989d481e7156439a853d0a56076c94c86b30826045451b40e58ab24334282850709da28bc37183b307b60fe402b862503b610f40eb8b1102a2168c1b08b8681bf01d40c590b7145e17943ab85590a7a0214312863d0c9e015c0c8407581be01d4031929b00f214140c58e01021a090c53080e500ae1a4474a40e58276009408a895281bf01d4120802f21f2037c072818b07660f5c0068399004a045438b80bd04be4264836407580c638042ab929b036e03cc086807512e207ba03ac09314f22c640f280751ded07be6d58da30cae1f745bb899f160106de27680630a0e141444390f9018206dc596910717b906de0db8b2f16622c9c3da808110b506de6d589b922b903ce2ab80631c02062c1d994db01e617d408681ef12e206da0f7c94514f106de6d589870cae229c5ba8b77160248bc5b6410d965a2f7c0038b1081e7018c02f81550e123d447fe90d101e607948ae8b2c810b018c2ac853d010a42fc2bf850b021a0a52042c18b00c60f6c1d983f900c642dc1d981f30ab214f40db857f010a08e48024085945e14f42ac857f06ce07bc04983b307b6021417694f505e64eb411941b780c60ecc85b85590a7a15fc0db82610473149c1c98233a16e28bc2f285590a7a02740c884d526a106de0318a2f0a7a15641b590b70bca02140db94f513fa11c40c8817303ae2f745cc8b2d063a2e1a0f9c15900c5075e178805682a32e645968bcd1ac62f0a098c401151e26f45d4412382420acc0df40638246018c59980e7020a2a5401589ab175d) (ReplayFast.packedGroup 6 0x6c400f80050015007e03d8121030601841b68094800b006c03d8121143203bc1a4801f00c205bc10681b3036a0ebc054822b000a22dc45e88b306ee1eac1ba83ed0301001603d812100c205bc10681b50a720ebc002801b143203bc0df80730c4a1a9432a805107da282440d825306ee09aa028c10f00a21d6a039c1b500f6006c0908a1901de01840b7820d00e6025a054c1b500f6006c0908a1901de00140df806102de083435386a90caa18946da8073114e043c028942c812b01ec09081830036018416482730015007e03d8121030606d4030807b02422864164820704de0252005c78d003e002a03dc13904da01ec9f740a783ba05b477140858c2a000c828408181023f6200cc01922e501be36d81a680db14148bb4061810a0184037806d001d0186030808580f6021204fc15f0aca027a04bc01f040502560d081af05f607b2042c195003e060c0d881b5040e07040e8881f034101be03d806f016206fa03dc01f001d01be03d81b500de025407582150109025609081bb035d01a68838be317562c4c5af829700d1021618181ed040e0c0c02a808503820b140da813d0ba502160c98055039e08f4505824880ab514403040378552142401b82751329011612b869b0eee415c05d88f7082a00940818491043100f62e88003212500ce25691f0804f089c14540038b72009c2df8085000602542dd86071f6206c40f8827c804f16f40ed40038b7216f40ed80030242181c01340038bf6025430380a7006602142de85b90b76182407c80030176086a001c1bf007a000c0df805504264734316817f05b6079c7fa403d9f5a3fe47f9872102fa0a6c08e4033814e025404285b90c0e00f41558121058a3eb40df8687006619fc7d7403d810a16ec7ea803d014e1de42df80851ed6181c04a85b90b761824287809706120b7c02283b304c214341c981a2812f16f42dc84b108b500f62df80851ed602542de85b90b7618242d381f71f5a3f247fc803d23c61fa4415850f092a025a053c5b90b7a076c2dc85bb0c0e1e243c783b50e3d015602a8266812f00f42074095812a021411785bd0c1200c67de8ee500623f3204ac5bd0b7247342dc85bd0c12076c2874085810a181c01040858b7a16e404a845f014602140da86911c5d025630481e50b7a16e404a81db02410256175860903ca16fc2dc80850242000c5d6955105620662042c5bd0b72076a040cef103c63f1a03ec3a1073e2bfa03dc8910605018600d818e80870e5c01f81a2806f1b6c09e812f1e79006e1f393f100360084a2888f50cda081c13495670546048200dc68301564fc4341801b001e0614200401b803e006c94d91a702f6139c3b181448037007c8d3857d017d004629b8bc6801f00441d9800f03a2068401b8003030602ec0da81af04da39541d7804304960be40cf921f0036070c0f68063023200040ab8361125e0b1c2b1947f20de1602021c003035e02ec0d081d10a82415446d91390c7a22dc3ee92c52656018c0e1856307b20b7201bc00f0342074418181ed006e09b4030824b0086514463781c1036a0af40d74061833e06d2021c00f03420c0c0f681d1006e09b418e81c30aa200442a081b500420c0c090824d008610e405a81c1283609a2021c1ed035e021403e4037801e0c0c0f681a103a2057c2b281b5033e092c2f3814a8023003c01b801100c6514418680208023003c0d08011000606bc0da826b0756060c13681d1258a06e445b88db049500de0078011030609b40e880010d6a070ca0e81c08023003c13581d10022068401b945118de07040d786e9075a197c13692c5116e22e480787a5008609a403086c1042d018639f8625265a45040e687248087003c01b9451038206840e880110242197c0b3826c806f003c01b4011801e00441354037824609aa008c00f049604840e881b5014e06842c88216801f00dc0c4804302d218940078b1315222d7c05380111c5e2f8a008c0370312010c008816925361ccc040400f806e06240218011030e4a6c03d800f00ba12cc03090f8801f00dc0c4804302d2003c2ca858905ea1ebc03f400f8aae00dc0c48043002205a4007838b007e0f62007c037031201ec0218169030e4a6c04a800f21f10256a75807e80f700dc0c48043002201e40b481872536145c4868063004207140178081110e01ec4b382f50e0a422c80140818c4a155c02e8057094d0186a34906c802300dc021929b09da061c0c4801102d2018404a8a7d15fe2d6458d8b57169a02040618b61220e072c0314095830e062404b809514f20a6458e40978fca2a2a04ac6250312025453b8a89033e0be454084031505025614c8b0116da38648de8b770fa2072c4c3806280c32f3c5978b1315222dd45e280e916bd010e0c38189046e037a008c90d006e061c28b8063031201d40088043004243e4060809500c22454868805f22ba447a04acb2f16262a445af8bc5130e4f72030c061012a261c8ae91070fa226dc4dd8a8b237a2efa04ac021055a2c6a030cb19168e441c5a040378efe018c0c487a70a9e1e1c021818700421e1403d803707a6457490c80c1116e22ec3f0817500c2267c53b89dd28362c0408382b915f90186060941d15262e74a0d8b77020e230a01bc54f030e1e1c010878515f629e45978b31134e4c4c4598b1b24ae489442f83b30982)))) (q (q (ReplayFast.packedGroup 6 0x7dc065811700ca012403b804d23a201ac02591eb0271013606581f7022e01dc28580dd00ca02ac022846101da013407e83110056552c8f5834d027a27ec388818a80ef03740658065008a07dc03b846101da0c4421e820080ef032c024806503ee4744035843f040101ae06e804508ba0c4404c406583ee019202dc16100b623a4174406581ba12a4024402b80f6013c015804900d601940d591130cfa0572035c0490056115c04c85df0d2e00c4005815b002d00c62238030805702ac234807b009e039c076804d022a444c03580650f7e00ac2948077001654c4007407787120e3c1d980ed009a032c03b85bd087a177ca9b9151006e457c06b94db01c6247c3d74077801e01140008120805701ec02780e701da013408a911300ca02ac012807700561acc0699147012a056c3544077809a02ec005891b0a16135403b86a90842034c88c40bb805a0824074402b804a195403d804f01ce03b40268115222601aca8880bb01820fac99684130926095c06c86e3005636ac260875b016a2cc406f88b6822b00343df871702760454012415d87ae01ec02783b3017a43244ea86350e2d056e0558045019a10f4076880d08d218942dc91d105061a5c2ef80570e6e432c0c8852b00ba034c35b865302761872013d41f07ae19c40134151810a00dc9a3414d870e0dfa0a5c48d0912142a087c0b1021d05262858112828f3c3c07b8fcc825714e41d7872f0aa2057437483d3057a487c962915d116e22ec3e988950fc204ac0ba413983f604e20a2c0ab0bcd04f66e381c91ce104e60fe8ecc82673cc406e412d80ca0372091c12300163f62020c041234a002c090404180820262094c1170a150106022834500821172091c00b1f8e07847f341178016045c05781230126020208bc00b022e048c0578093024304847ec41238252048c2a0845c824704a405780fd0016010c0968123003504b630a8617034a11bc30e80ec8253045c094801a822f106c05781170c2504a6005804302471aa4353862500ae28e203bc04d2a6e01dc22a41219fce0724778411d8742408a089c113023a029e02380a6823f3f7c77881dd1fb10476089802d00920824065411b8b6e093c01a411380120404018410f8166150457c406d821e01b2053c03b01b900c601880a702263b9a08bc5df0091044e01881e31f7d04465339530821f04440e3810e82233f3c0b68fc0821f01b40f48fbc821b01140b1852a820f296c00b406d9f7e3f340f08fda800301b400040fb843e0002043c087000103e610e800081e71d74000407580ea0002077c831000103b60ed800081d325740004025804a0002073c2f700010316062800081cb0c5c0004007800e0002071c8f50001038628b800081bf267c00040dda1f2000206cc83b0001035e2fa800080f301e400040d3945e0002068c4ab0001033e4d3800080bb017400040cda19a0002065d29b000102fe93e8000817748f400040b7a48a000205ac85b000102ce2aa80008163140400040af8a0e0002056c505000102ae2ab800081531e04000409d8ef6000204bc55b000102563c3800081071e14000407f8efe000203dc187000101ce2bf800080df15e400040618aee0002029c53f0001011629e80008037006c01040438aea000200dc00100fe006c014c0b70001006e00086550a7a189402b804308ba061403085b30206013c06080cf01a6006c20a8029008a018c04e8491015d01166d58b1d054a2c8a00dc0010086189402b853d22721174030801b020600b42be80c1030a19542ab8045083a014c285802f004a123412b85b5020a08d41008dab16310116017804480c3000407f90f88087006c22b80430131015686f8be2806f177c00b401b80361a0c02485df006e000442e906d01fa43e201bc0010092155c86685df0a7a014487c80d301fe03f412c913908c201c401b4051800201242ab803d2199013e0c48000809301fc0004045816649aa021c0010a7a117407d90f8806f011430e401b8002036487c400b8afa0002004d06d0001001608f800180f60b240d781b5001600040f6800f024253dc1cb824a8003001413681d500f60b240d781b5000206fc090800f001204140688269003650ec1354009836a01ec16481af024200241b382d904d600dc35a8268806f000414d81be801305dc0048001037e01ec0909279009d00260048176803701ec16481af0a720ebc002826d000206fc090862d0536074c4258268802f1854001860c801309a400082a1037d000602a81c1000a09b4000800b0d06005c03d8121001e06841cb855d036a092c61e815a800301ec16481af009200040da836107620b1c002920900120142000c0010c4a012403d80570592003c08481a300dd000603d812100aa04140f681b500aa001403d82c900920484000826904e2006c01b81170416065c36094bb207608ec45787a900861b6c09e812f025a094c7a140378092003c0f6801b00f60b24021855d055206d403d82c9187a04f43e8939d047d006e02a8005031e00dc0da800500361c4c0158009801209b201bc049076601ec09082c90c9202ec23f92430c7e427c0418221006e04bc0a34049840e0124028c055038101261f5801b07460f1c0d883ed1032402c459897d000a09b200fc55d0171006e03d80488017063c002c07b0242018400d81830592) (q (ReplayFast.packedGroup 6 0x9c00a809516d1007e00f800500960054005844c803f004400a80950316001400c808901310056002804b012600640cd862500ae172435380cb00de00547f780ab000a012c7f38fd90032066c049862500ae1a9c065806f03ee1a0c3d78125219621047f6887d0071005605585e50321001600880ab0032001404a804500ee005400f81d901160d9401f83830046168426a852a8047011426c401f8022001404a801501ae01ec0019135014a016200ac0ab0022001400c8015012a076401f8077028a142a00ac0110156001403b8015110e01ec04a801f007500566378005802200d400a89eb000a02ac011802f00a2002c066806901c5005601a80150052002c0018011031605ec0b7801903ee3ca47d3832b065e3e3c0648fee80530054002c0ab002201442a0807303160f7c0029433218e023c0238008800b02ac2d58004802b004405593c300a200d4017818b00be0054384810f249600a4018401580a203440088051006a4f0c02f80190282005401e82311f4a3f7403281c7045e3f9201ec01100a2062c011817b007901967eb8fdd03ba3bba02fc011001602c438480151fdd01460088035003e2a2201ac011031600d40548011031600d404e801f0032018c028806500ce05042a7806b039a2f8c5898bab11b622dc40d92810ece0a8c371805f0692533c5ba406b8016051a033c0110316043c085817b00d501965d18bc5178e2c2c1e382fb055e2e045ab864901010146008818b006a0274031801f0032028c0288ba3178a2f1c58583c701360bec157835317022d5c0ab8b9280a300440c580350016014406d809e80a3004409690c6807b02ac51c846e806b0044001817b096a131c03390c6803f00f400f806d00ca014403780ab01da189401a405180a201b201ec06d092a142c028401f8156004403684952a6e0184032806900e2007c03b803f01c5007e24a806d008a03540328023003e00f2036c0af014e01b2057c0050241007e025801e8053121c01440a1808a0bba04cc0ad1405025e025884281274c7400c408b812a536a043c883003102169f6801881034f6c00c407d815a44b201bc161006d00ce357803280d702c457a40698c0e0062032c6010031018632494ef0031016686a8080809f0044542404b8c160062021c011230900f6024850b019600f40164017815a012404c85df01da02640848016807705547a58003015e2c9c09f8b9280330064013c67100910066013807b044a0062014c097021a0282013c0110156009c022864908b611a401486a9012a062a014c6690d36457c21e80ca804f009c3348048804f00440138095007e0124331802900e205e4012848d001d00a6022864104ba116a013c0111559008e00887fc803700440c540198022013453d40118022013c4488b23004e00440278019175a008c00d8ba5278604140958baa804f00a401380b30422006a011c011009e2c1a00ec3d30189004601486250022006c9e18645003a22440828afb162a2c4c58583c70aa60ff4449950d160a229c3e3834929822c0200ec01b004e00ec00e90c08023004400cc0290c8a006a008c0112786006a008c1050022002c00c80270036224403e83c70189007600580290202036a00cc89100360044005807d00521a640308649020a013c00c92c300d10066082889100360044005807d000e2f42008c0290036192401381050c4a011402788910032000404380cb015e0044051802280230e840088e2f0fa22f8c00e8bd08047040c0608da322ba01a43ee89bb13622efc0118bce807701e401340119c6e00440b540378e6e1244012403580ae02e2013c113001600da00ec8b300390066065808b087e110c7ec8fc71fce03640808f12800700d4036805101ce00dc049822f000608b40178043007601ec007814d01ae006402c804b010a31bc013820520de186c7f684b513dd012e0078093000613ac29480e28077039c01b8093000600bc0c5815f01c500de01a80e7006e01b403580ff03ee08b408080c701d63f1c794811b1e2500de089803501ce048c08080ff006e11b434b845e806f039c07f80350226048c01b8f68806b039c05b8113227e03ac023802f1d063fb40328fe70b5202ec06b91eb00963de47f5803b020201341288f29006a3c4a05dc1130292129402180bb08a61aa2032c0d50f76019406b80ff1f1e08b41178101018e3ca47d381f91e2502de05b80e78242020408f802f0b7a3a0c071c049004a00dc0a587ae81b31a4c07b81bc819b01b435484a5024d02ce05980ad0199007eaa5801f08c102ee00d806d0016048405bc047026501b6091806c811703fc089804308d5021e597806301162c9c04387b51651022e04583c700fa045c5988b292976007458f88b3133a0dd458d408b8e76021a03ec0f3009e2c8c59880b701762c9c5978e45115e1ea43da83c7022654341ae8afb16522c6471b808b014601f408140bb8226126457d40b7a786018a043cb310c8a00a203ec891010e2cc44488b2f015a03fc448807d06ba547c58c407d912201f407e83c707da543440d8b27201e02dc35d8abc816f436c312938880fb01f405b86b880ef0254066406b8252044c0494065888203540498117022501360fb8049009a03b48e8806a809b013400580dd03ee019407f804728dd0196024804d03ee00b434d80f0809b) (ReplayFast.packedGroup 5 0x18c003802716c10046058800d0021005601780450106032c0018019002a13640a7805a8033032c285803d006900160218005009e003a002c0e1001e02b48d3807f01ca00a407d40018086000402283b301de01fc026800f00c6007c00e8007003200bc5a48b770066008412094031b4a077c09b4001807201140b780cb02b2006c00080d3000a000c020916703ea00da000c001001d00e60b78038806b01e406580d7001200d4446805c806b02fc00484a5008e00d402440478e3a011a009c04b002601ec5d5404f803a018a016c0a70059012e012801e808f02ac0934005800a054201fc005020d004600880f8807b00440a9403b802200140984039800a004403a40378022023201ac005048900ce05589fa8033506c00c4031a6260062014c01110e9009e1598018804b0aec00c4023854e0062010c0052029007e0028020802700140108011000a006c00f801309a2020c03a4013965e006c5898be3000e004c5ba80e100c5004e0088019019e402c00380c3079e4e640b88887026a004c03f8062803f006c00f8b1317c600649898b5e803f2cbc00c808309a21ccc029800f00c6007400980cb03ca3a5426c4019803e0044002801907d62a3c71a8400803f00448c4801980220064542801f01ca003a00fc00f0022007c056802f0016000c0a784d705d2009200fc0cb002201ec031808314ee2a4c0038a7880330064027806300fe007c059800e803f01fc065800f01a601fc26d800280330044542875700f6003c00b80130092002c0884017802244d402480dd2a2651c4050848f006e00bc824807c802b02ac0228733010627ec009947108d5004e0598002801b02ac008804513f61c5c0068025091a01244109139083e02f430d8016800b004400293c3002a007c3d380230062018c00987b500322a2424c8a768033004401193c300c6005400f87a70026282c04a82a30032009c07a8b650052062a00cc0110046005400f87a700620e8c9e1806300260a8c15781eb0a9e0ff400c8b5116ce2794324931e8027004400293c300c6008c01883a3002a007c3d3809515220abc1518b5f16ea025c3248013048219545cd8087122625aa018c0110062008c00a801f0f4e02a49e18063130a2f8a018c0110046005400f87a70152025400293c300c62a4c2a782af16c2025c32a818b162a047402a802981560064163836324d2007c00a8005249a024404b864900c200cc56287bf021a050a011c015012a2eac0088023002a007c3d380a9012a4f0c0318a85175a506445b88bb0fc2037c9cc80b480270044055801500160254002804b2786006404284450316104409780128047))) (q (ReplayFast.packedGroup 2 0x12640188b27163653dc93f8b1f02322dec0268b18800700ac06e4001803e00040b78005000e000c070801a8007004c002816f00c6013400e8afd00364ab45828017286a000c060800b14e9001e0b7800f003500160118b00800300040b78005003605bc003873500fe032c007801101b9001e0b78015003e) (q (ReplayFast.packedGroup 1 0xea001c07b0002003c00180ad003e00bc06e800d00462c72001c0050006003c004803f0059001600980010006007c1f580cb01060fdc03d80b51662) (ReplayFast.packedGroup 0 0x8003000900060008003003e009459140059c6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34404 : (runProg 6 (evenMask 217) (s34404,get4 s34404 0) p34404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h35 h64 h76 h78 h80 h88 h99 h102 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s34404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,(R Z7831 u64 64),(R u1 Z3 1)⟩,⟨(R u24 Z995 24),Z4420,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5078 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2661,(R (R Z6198 u35 35) u99 99),Z2661,Z2661⟩⟩,⟨⟨Z173,Z3810,Z173,Z173⟩,⟨Z1187,(R (R Z4738 u12 12) u76 76),Z1187,Z1187⟩,⟨Z2083,(R Z5324 u124 124),Z2083,Z2083⟩,⟨Z2835,(R (R Z6596 u35 35) u99 99),Z2835,Z2835⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4059 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1353,(R (R (R Z4907 u12 12) u76 76) u78 78),Z1353,Z1353⟩,⟨Z2269,Z5489,Z2269,Z2269⟩,⟨Z3044,Z6912,Z3044,Z3044⟩⟩,⟨⟨Z776,(R Z4182 u78 78),Z776,Z776⟩,⟨(R u93 Z1487 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),(R Z5783 u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3304,(R Z7580 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1019,(R Z4504 u124 124),Z1019,Z1019⟩,⟨Z1762,(R Z5136 u78 78),Z1762,Z1762⟩,⟨(R u113 Z2720 113),Z6388,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z244 u101 101),Z3864,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u24 Z1208 24),Z4771,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2159,Z5351,Z2159,Z2159⟩,⟨(R Z2888 u88 88),(R Z6652 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z477,(R (R Z4081 u12 12) u76 76),Z477,Z477⟩,⟨Z1385,(R (R Z4925 u12 12) u76 76),Z1385,Z1385⟩,⟨(R u109 Z2318 109),Z5537,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3068,(R Z7106 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4238,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2518 113),(R Z5863 u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3329,(R (R Z7698 u35 35) u99 99),Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),Z4666,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,(R Z5189 u78 78),Z1860,Z1860⟩,⟨(R u102 Z2772 102),(R Z6448 u64 64),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z300,(R (R Z3974 u12 12) u76 76),Z300,Z300⟩,⟨Z1254,Z4814,Z1254,Z1254⟩,⟨Z2185,Z5399,Z2185,Z2185⟩,⟨Z2959,(R Z6740 u104 104),Z2959,Z2959⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4105 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1409,(R (R Z4946 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5615,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3181 u64 64),(R Z7282 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z929,Z4286,Z929,Z929⟩,⟨(R u29 Z1554 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2553 113),Z5988,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3380,(R (R Z7735 u35 35) u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),(R Z4712 u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z5242,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z2815,Z6560,Z2815,Z2815⟩⟩,⟨⟨Z343,Z4032,Z343,Z343⟩,⟨Z1323,Z4864,Z1323,Z1323⟩,⟨(R Z2236 u99 99),Z5420,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z2998 u124 124),Z6833,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4126 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1440,(R (R Z4964 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u109 Z2421 109),Z5693,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3237,Z7515,Z3237,Z3237⟩⟩,⟨⟨Z969,Z4354,Z969,Z969⟩,⟨(R u93 Z1592 93),(R (R Z5053 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2603 113),(R (R Z6066 u35 35) u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3465,(R (R Z7782 u35 35) u99 99),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z999,Z4450,Z999,Z999⟩,⟨(R Z1734 u38 38),(R Z5086 u78 78),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2670,(R Z6230 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z183,Z3823,Z183,Z183⟩,⟨(R Z1195 u88 88),(R (R Z4744 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),Z5328,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u24 Z2847 24),(R Z6602 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4065 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1357,(R (R (R Z4911 u12 12) u76 76) u78 78),Z1357,Z1357⟩,⟨(R (R Z2291 u76 76) u124 124),Z5498,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3048 u124 124),(R Z6958 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 Z823 80),Z4190,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z4988 u12 12) u76 76) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),(R Z5787 u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3311 u124 124),(R (R (R Z7597 u35 35) u99 99) u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1029,Z4527,Z1029,Z1029⟩,⟨Z1831,(R Z5153 u78 78),Z1831,Z1831⟩,⟨Z2743,(R Z6400 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z264,Z3874,Z264,Z264⟩,⟨(R u24 Z1212 24),Z4782,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2166,(R Z5360 u124 124),Z2166,Z2166⟩,⟨(R (R Z2892 u88 88) u104 104),Z6680,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z505,(R (R Z4093 u12 12) u76 76),Z505,Z505⟩,⟨Z1393,(R (R Z4931 u12 12) u76 76),Z1393,Z1393⟩,⟨(R u109 Z2324 109),Z5577,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3075 u64 64),(R (R (R Z7144 u35 35) u64 64) u99 99),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z883,Z4246,Z883,Z883⟩,⟨(R u29 Z1507 29),(R (R Z5008 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2524 49),(R Z5867 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,(R Z7705 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R Z4683 u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5196,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u102 Z2776 102),(R Z6504 u104 104),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z325 u39 39),Z3983,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1286 93),(R Z4823 u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,Z5406,Z2189,Z2189⟩,⟨Z2978,Z6793,Z2978,Z2978⟩⟩,⟨⟨Z555,(R (R (R Z4110 u12 12) u76 76) u124 124),Z555,Z555⟩,⟨Z1413,(R (R Z4950 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u45 Z2383 45),Z5636,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3196,(R (R (R Z7362 u35 35) u99 99) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z933,Z4306,Z933,Z933⟩,⟨(R u29 Z1564 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R Z5998 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3386,(R Z7743 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),Z4720,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104),Z5296,(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2024 u99 99) u101 101) 103) u104 104)⟩,⟨(R u103 Z2819 103),(R (R (R Z6572 u35 35) u99 99) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z347,(R Z4038 u124 124),Z347,Z347⟩,⟨Z1330,Z4887,Z1330,Z1330⟩,⟨(R Z2240 u99 99),Z5447,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3005,(R (R Z6850 u35 35) u99 99),Z3005,Z3005⟩⟩,⟨⟨(R Z694 u16 16),(R Z4136 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4968 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2435,Z5713,Z2435,Z2435⟩,⟨Z3255,(R (R Z7522 u35 35) u99 99),Z3255,Z3255⟩⟩,⟨⟨Z979,Z4364,Z979,Z979⟩,⟨Z1604,(R Z5057 u78 78),Z1604,Z1604⟩,⟨(R u113 Z2616 113),Z6084,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R (R Z7789 u35 35) u99 99),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,Z4462,Z1004,Z1004⟩,⟨(R u102 Z1749 102),(R Z5100 u78 78),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2677,Z6288,Z2677,Z2677⟩⟩,⟨⟨(R Z191 u76 76),Z3830,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1199 u88 88),(R (R (R Z4748 u12 12) u76 76) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),Z5335,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u24 Z2856 24),(R Z6620 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4069 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,(R (R (R Z4917 u12 12) u76 76) u78 78),Z1368,Z1368⟩,⟨(R u45 Z2297 45),Z5502,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3054,(R (R Z7003 u35 35) u99 99),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4200,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1495 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z5845,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3316 u124 124),(R Z7605 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1036 u88 88),Z4576,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1835,(R Z5174 u78 78),Z1835,Z1835⟩,⟨(R Z2757 u38 38),(R (R Z6416 u35 35) u99 99),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z276,Z3879,Z276,Z276⟩,⟨(R u24 Z1216 24),Z4789,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2175,Z5372,Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R Z6708 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4097 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1400,(R (R Z4935 u12 12) u76 76),Z1400,Z1400⟩,⟨(R u45 Z2332 45),Z5588,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7206 u35 35) u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z907,Z4251,Z907,Z907⟩,⟨(R u93 Z1527 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2528 49),(R Z5872 u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,(R (R Z7711 u64 64) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1108 24),Z4691,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5206,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2780 102),Z6524,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z332,Z3994,Z332,Z332⟩,⟨(R u93 Z1299 93),Z4831,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2210 u35 35),Z5410,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2990,(R Z6805 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4115 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1418,(R (R Z4954 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u45 Z2395 45),Z5645,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3207,(R Z7397 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z943,Z4318,Z943,Z943⟩,⟨(R u29 Z1568 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2576 49),Z6006,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3451,(R (R (R Z7771 u35 35) u99 99) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3769,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u24 Z1154 24),(R Z4728 u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 (R (R Z2029 u99 99) u101 101) 103),(R Z5304 u124 124),(R u103 (R (R Z2029 u99 99) u101 101) 103),(R u103 (R (R Z2029 u99 99) u101 101) 103)⟩,⟨(R u103 Z2823 103),(R (R Z6580 u35 35) u99 99),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u24 Z359 24),Z4046,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1341,Z4899,Z1341,Z1341⟩,⟨Z2245,Z5459,Z2245,Z2245⟩,⟨Z3016,(R (R (R Z6855 u35 35) u64 64) u99 99),Z3016,Z3016⟩⟩,⟨⟨(R Z745 u16 16),(R Z4162 u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5738,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3261,(R (R Z7534 u35 35) u99 99),Z3261,Z3261⟩⟩,⟨⟨Z985,Z4378,Z985,Z985⟩,⟨(R u80 Z1642 80),(R (R Z5070 u78 78) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2646,Z6132,Z2646,Z2646⟩,⟨Z3503,(R Z7797 u104 104),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1008 24),Z4492,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1754,(R Z5114 u78 78),Z1754,Z1754⟩,⟨(R u49 Z2682 49),(R (R Z6366 u35 35) u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3857,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1204 24),(R Z4761 u78 78),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2150,Z5341,Z2150,Z2150⟩,⟨Z2868,Z6636,Z2868,Z2868⟩⟩,⟨⟨Z459,(R (R Z4074 u12 12) u76 76),Z459,Z459⟩,⟨Z1380,(R (R Z4921 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u109 Z2313 109),Z5527,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3061,Z7017,Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4216,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1499 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2514 113),(R Z5854 u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3321,(R Z7622 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1040 u88 88),Z4656,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1839 u35 35),(R Z5181 u78 78),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u102 Z2768 102),Z6428,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3883,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1220 24),Z4802,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2179,(R Z5379 u124 124),Z2179,Z2179⟩,⟨Z2942,(R Z6723 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z525,(R (R Z4101 u12 12) u76 76),Z525,Z525⟩,⟨Z1404,(R (R Z4940 u12 12) u76 76),Z1404,Z1404⟩,⟨(R u45 Z2339 45),Z5610,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7245,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z923,Z4258,Z923,Z923⟩,⟨(R u93 Z1533 93),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),Z5976,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3372,(R Z7731 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1131,(R Z4700 u124 124),Z1131,Z1131⟩,⟨(R u102 Z1970 102),Z5217,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2802,(R Z6538 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u103 Z336 103),Z4006,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1316,Z4839,Z1316,Z1316⟩,⟨Z2222,Z5414,Z2222,Z2222⟩,⟨(R Z2994 u124 124),Z6812,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4119 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1426,(R (R Z4960 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u109 Z2411 109),Z5666,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3232 u64 64),Z7497,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z960,Z4342,Z960,Z960⟩,⟨(R u93 Z1582 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),Z6018,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3458,(R (R (R (R Z7775 u35 35) u64 64) u99 99) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z164,Z3794,Z164,Z164⟩,⟨Z1161,(R (R Z4734 u12 12) u76 76),Z1161,Z1161⟩,⟨Z2050,Z5316,Z2050,Z2050⟩,⟨(R u103 Z2830 103),(R (R Z6588 u35 35) u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4054 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1346,Z4903,Z1346,Z1346⟩,⟨Z2253,Z5468,Z2253,Z2253⟩,⟨Z3038,(R Z6868 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z750,(R Z4172 u78 78),Z750,Z750⟩,⟨(R u29 Z1483 29),(R (R Z4978 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2474 80),Z5772,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3294,(R (R (R Z7538 u35 35) u64 64) u99 99),Z3294,Z3294⟩⟩,⟨⟨(R u24 Z990 24),(R Z4411 u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1654 u88 88),(R Z5074 u78 78),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2652,(R Z6140 u104 104),Z2652,Z2652⟩,⟨Z3536,(R Z7809 u104 104),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3561,(R Z7842 u64 64),(R u1 Z4 1)⟩,⟨(R u24 Z996 24),Z4427,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5082 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,(R (R Z6200 u35 35) u99 99),Z2664,Z2664⟩⟩,⟨⟨Z174,Z3813,Z174,Z174⟩,⟨Z1190,(R (R Z4739 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u45 Z2084 45),Z5325,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R (R (R Z6598 u35 35) u64 64) u99 99),Z2840,Z2840⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4062 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1354,(R (R (R Z4908 u12 12) u76 76) u78 78),Z1354,Z1354⟩,⟨Z2270,Z5490,Z2270,Z2270⟩,⟨Z3045,Z6948,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z811 80),(R Z4184 u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1488 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2492 49),Z5784,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3305,Z7582,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z4506,Z1023,Z1023⟩,⟨Z1818,(R Z5141 u78 78),Z1818,Z1818⟩,⟨(R Z2731 u101 101),Z6392,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u24 Z1209 24),Z4772,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2161,Z5353,Z2161,Z2161⟩,⟨(R (R Z2889 u88 88) u104 104),Z6658,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z478,(R (R Z4082 u12 12) u76 76),Z478,Z478⟩,⟨Z1388,(R (R Z4926 u12 12) u76 76),Z1388,Z1388⟩,⟨(R u109 Z2320 109),Z5547,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3072,(R (R Z7128 u35 35) u99 99),Z3072,Z3072⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4239,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1504 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),Z5864,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3331,(R (R Z7699 u35 35) u99 99),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),Z4668,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,(R (R Z5191 u78 78) u124 124),Z1864,Z1864⟩,⟨Z2773,Z6496,Z2773,Z2773⟩⟩,⟨⟨Z308,(R (R Z3975 u12 12) u76 76),Z308,Z308⟩,⟨(R u29 Z1255 29),Z4815,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2186,Z5403,Z2186,Z2186⟩,⟨Z2962,(R Z6747 u64 64),Z2962,Z2962⟩⟩,⟨⟨Z550,(R (R Z4106 u12 12) u76 76),Z550,Z550⟩,⟨Z1410,(R (R Z4947 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u109 Z2361 109),Z5616,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3182 u64 64),Z7284,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z930,Z4294,Z930,Z930⟩,⟨(R u29 Z1555 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2554 113),Z5990,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3382,(R (R Z7736 u35 35) u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),Z4715,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5273,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u103 Z2816 103),Z6564,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z344 103),Z4034,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1327,Z4866,Z1327,Z1327⟩,⟨(R Z2237 u99 99),Z5421,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2999,(R (R Z6839 u35 35) u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4130 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1441,(R (R Z4965 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5695 u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3242,Z7516,Z3242,Z3242⟩⟩,⟨⟨Z970,(R Z4358 u124 124),Z970,Z970⟩,⟨(R u93 Z1593 93),(R (R (R Z5054 u12 12) u76 76) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2605 113),(R (R Z6068 u35 35) u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3488,(R (R Z7783 u35 35) u99 99),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1000 24),Z4452,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1735 u38 38),(R Z5087 u78 78),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2673,(R (R Z6258 u35 35) u99 99),Z2673,Z2673⟩⟩,⟨⟨Z186,Z3824,Z186,Z186⟩,⟨(R Z1196 u88 88),(R (R Z4745 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),Z5329,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2850 24),(R Z6604 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4066 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,(R (R (R Z4914 u12 12) u76 76) u78 78),Z1358,Z1358⟩,⟨(R (R Z2292 u76 76) u124 124),Z5499,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),Z6987,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4191,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1492 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),Z5788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3312 u124 124),(R (R Z7598 u35 35) u99 99),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1030,Z4531,Z1030,Z1030⟩,⟨Z1832,(R (R Z5154 u78 78) u124 124),Z1832,Z1832⟩,⟨Z2745,Z6406,Z2745,Z2745⟩⟩,⟨⟨(R Z270 u38 38),Z3875,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1213 24),Z4783,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2170,Z5361,Z2170,Z2170⟩,⟨(R u49 Z2895 49),(R Z6688 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4094 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1394,(R (R Z4932 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z5578 u124 124),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨(R Z3077 u64 64),(R (R Z7151 u64 64) u104 104),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z894,Z4247,Z894,Z894⟩,⟨(R u29 Z1508 29),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2525 49),Z5868,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3339,(R Z7706 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1091,Z4686,Z1091,Z1091⟩,⟨(R Z1868 u99 99),Z5197,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u102 Z2777 102),Z6508,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z328,Z3984,Z328,Z328⟩,⟨(R u93 Z1287 93),Z4824,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2193,Z5407,Z2193,Z2193⟩,⟨Z2979,Z6795,Z2979,Z2979⟩⟩,⟨⟨Z556,(R (R (R Z4111 u12 12) u76 76) u124 124),Z556,Z556⟩,⟨Z1414,(R (R Z4951 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u45 Z2385 45),Z5638,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3197,(R (R (R Z7369 u35 35) u64 64) u99 99),Z3197,Z3197⟩⟩,⟨⟨Z934,Z4310,Z934,Z934⟩,⟨(R u29 Z1565 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2558 113),(R Z6000 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,(R (R Z7747 u64 64) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R Z4722 u124 124),Z1148,Z1148⟩,⟨(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104),Z5298,(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2025 u99 99) u101 101) 103) u104 104)⟩,⟨Z2820,(R (R Z6574 u35 35) u99 99),Z2820,Z2820⟩⟩,⟨⟨Z353,(R Z4040 u124 124),Z353,Z353⟩,⟨Z1333,Z4888,Z1333,Z1333⟩,⟨(R Z2241 u99 99),Z5449,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3006,(R (R Z6851 u35 35) u99 99),Z3006,Z3006⟩⟩,⟨⟨(R Z695 u16 16),(R Z4142 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z4969 u12 12) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2446,Z5716,Z2446,Z2446⟩,⟨Z3258,(R (R (R Z7531 u35 35) u99 99) u104 104),Z3258,Z3258⟩⟩,⟨⟨Z980,Z4366,Z980,Z980⟩,⟨Z1606,(R Z5058 u78 78),Z1606,Z1606⟩,⟨(R Z2626 u99 99),(R Z6100 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3496,(R (R (R Z7790 u35 35) u64 64) u99 99),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,Z4466,Z1005,Z1005⟩,⟨(R u102 Z1750 102),(R Z5101 u78 78),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2678 u124 124),Z6350,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z192 u76 76),Z3847,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1200,(R (R Z4749 u12 12) u76 76),Z1200,Z1200⟩,⟨Z2133,(R Z5337 u124 124),Z2133,Z2133⟩,⟨(R u24 Z2859 24),(R Z6624 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4070 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R (R (R (R Z4918 u12 12) u76 76) u78 78) u124 124),Z1369,Z1369⟩,⟨(R u45 Z2298 45),(R Z5503 u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3055,(R (R (R Z7008 u35 35) u64 64) u99 99),Z3055,Z3055⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4203,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1496 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),Z5846,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,(R Z7606 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1037 u88 88),Z4583,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1836,(R Z5176 u78 78),Z1836,Z1836⟩,⟨Z2762,(R Z6420 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u102 Z277 102),Z3880,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1217 24),Z4792,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2176,Z5376,Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R Z6712 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4098 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1401,(R (R Z4936 u12 12) u76 76),Z1401,Z1401⟩,⟨(R u45 Z2333 45),Z5593,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7210,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z920,Z4252,Z920,Z920⟩,⟨(R u93 Z1528 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),Z5954,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,Z7719,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1111 24),Z4692,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z1967 102),Z5207,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2782,Z6528,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z333 103),Z3995,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1304,(R Z4835 u124 124),Z1304,Z1304⟩,⟨Z2212,Z5411,Z2212,Z2212⟩,⟨Z2991,Z6807,Z2991,Z2991⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4116 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1420,(R (R Z4955 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u45 Z2398 45),Z5646,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3208,Z7490,Z3208,Z3208⟩⟩,⟨⟨Z957,Z4322,Z957,Z957⟩,⟨(R u29 Z1569 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2577 49),Z6008,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3452,(R (R (R Z7772 u35 35) u99 99) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3771,Z141,Z141⟩,⟨(R u24 Z1155 24),Z4730,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2047,Z5305,Z2047,Z2047⟩,⟨(R u103 Z2827 103),(R (R Z6582 u35 35) u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u24 Z363 24),(R (R (R Z4050 u12 12) u76 76) u78 78),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1342,Z4900,Z1342,Z1342⟩,⟨Z2247,Z5462,Z2247,Z2247⟩,⟨Z3018,(R Z6856 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z746 u16 16),(R Z4163 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5740 u124 124),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3263,(R (R Z7535 u35 35) u99 99),Z3263,Z3263⟩⟩,⟨⟨Z986,Z4384,Z986,Z986⟩,⟨(R u80 Z1644 80),(R Z5071 u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2649,(R (R Z6134 u35 35) u99 99),Z2649,Z2649⟩,⟨Z3505,(R Z7798 u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,Z4498,Z1009,Z1009⟩,⟨(R u102 Z1755 102),(R Z5123 u78 78),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2693 49),(R (R Z6368 u35 35) u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1205 24),(R (R Z4765 u78 78) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2151,Z5342,Z2151,Z2151⟩,⟨Z2871,Z6640,Z2871,Z2871⟩⟩,⟨⟨Z465,(R (R Z4075 u12 12) u76 76),Z465,Z465⟩,⟨Z1382,(R (R Z4922 u12 12) u76 76),Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R Z5529 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3062,(R Z7021 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4227,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2515 113),Z5856,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3323,(R Z7629 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1041 u88 88),Z4659,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1842 u35 35),(R Z5182 u78 78),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2769,Z6432,Z2769,Z2769⟩⟩,⟨⟨(R u102 Z289 102),Z3885,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1221 24),Z4803,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2182,Z5380,Z2182,Z2182⟩,⟨Z2946,Z6724,Z2946,Z2946⟩⟩,⟨⟨Z529,(R (R Z4102 u12 12) u76 76),Z529,Z529⟩,⟨Z1406,(R (R Z4941 u12 12) u76 76),Z1406,Z1406⟩,⟨(R u109 Z2356 109),Z5611,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R (R Z7262 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z924,Z4261,Z924,Z924⟩,⟨(R u93 Z1535 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2550 113),Z5978,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3373,(R Z7732 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1139,Z4702,Z1139,Z1139⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5218,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2805,(R Z6540 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z340,Z4012,Z340,Z340⟩,⟨Z1317,(R Z4846 u124 124),Z1317,Z1317⟩,⟨Z2225,(R Z5415 u124 124),Z2225,Z2225⟩,⟨(R Z2995 u124 124),(R Z6817 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4120 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1428,(R (R Z4961 u12 12) u76 76),Z1428,Z1428⟩,⟨(R u109 Z2412 109),Z5668,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3233 u64 64),(R Z7500 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z962,Z4346,Z962,Z962⟩,⟨(R u93 Z1583 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2590 49),(R Z6026 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3460,(R (R Z7776 u35 35) u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3795,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1167,(R (R Z4735 u12 12) u76 76),Z1167,Z1167⟩,⟨(R (R Z2051 u38 38) u39 39),Z5317,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2831,(R (R Z6590 u35 35) u99 99),Z2831,Z2831⟩⟩,⟨⟨Z380,(R (R Z4055 u12 12) u76 76),Z380,Z380⟩,⟨Z1347,(R (R (R Z4904 u12 12) u76 76) u78 78),Z1347,Z1347⟩,⟨Z2254,Z5469,Z2254,Z2254⟩,⟨Z3041,(R Z6873 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z755 80),(R Z4176 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1484 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2477 80),(R Z5776 u124 124),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3298,(R Z7551 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z992,Z4414,Z992,Z992⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5075 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2653,Z6164,Z2653,Z2653⟩,⟨Z3545,(R (R Z7811 u64 64) u104 104),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z997,Z4442,Z997,Z997⟩,⟨Z1712,(R Z5083 u78 78),Z1712,Z1712⟩,⟨Z2666,Z6224,Z2666,Z2666⟩⟩,⟨⟨Z177,Z3818,Z177,Z177⟩,⟨Z1193,(R (R Z4740 u12 12) u76 76),Z1193,Z1193⟩,⟨Z2107,Z5326,Z2107,Z2107⟩,⟨Z2843,(R (R (R Z6599 u35 35) u64 64) u99 99),Z2843,Z2843⟩⟩,⟨⟨Z406,(R (R Z4063 u12 12) u76 76),Z406,Z406⟩,⟨Z1355,(R (R (R Z4909 u12 12) u76 76) u78 78),Z1355,Z1355⟩,⟨Z2273,Z5493,Z2273,Z2273⟩,⟨(R Z3046 u124 124),(R (R Z6950 u35 35) u99 99),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 Z812 80),(R Z4186 u78 78),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1489 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),Z5785,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3306,Z7586,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1024,Z4510,Z1024,Z1024⟩,⟨Z1829,(R Z5146 u78 78),Z1829,Z1829⟩,⟨Z2734,Z6396,Z2734,Z2734⟩⟩,⟨⟨Z255,Z3868,Z255,Z255⟩,⟨(R u24 Z1210 24),Z4774,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2164,Z5358,Z2164,Z2164⟩,⟨(R (R Z2890 u88 88) u104 104),Z6668,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4083 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1390,(R (R Z4927 u12 12) u76 76),Z1390,Z1390⟩,⟨(R u109 Z2321 109),Z5549,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3073 u64 64),(R (R Z7138 u35 35) u99 99),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4240,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),Z5865,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,(R (R Z7703 u35 35) u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),Z4680,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5192 u78 78),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u102 Z2774 102),(R (R Z6498 u35 35) u99 99),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z314,(R (R Z3976 u12 12) u76 76),Z314,Z314⟩,⟨Z1278,Z4816,Z1278,Z1278⟩,⟨Z2187,Z5404,Z2187,Z2187⟩,⟨Z2965,Z6761,Z2965,Z2965⟩⟩,⟨⟨Z551,(R (R Z4107 u12 12) u76 76),Z551,Z551⟩,⟨Z1411,(R (R Z4948 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5633,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3183,(R Z7291 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z931,Z4296,Z931,Z931⟩,⟨(R u29 Z1556 29),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),(R (R Z5994 u35 35) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3384,(R (R Z7737 u35 35) u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),Z4716,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5274 u124 124),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2817,(R Z6567 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u103 Z345 103),Z4035,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1328,Z4885,Z1328,Z1328⟩,⟨Z2238,Z5436,Z2238,Z2238⟩,⟨Z3000,(R (R (R Z6848 u35 35) u99 99) u104 104),Z3000,Z3000⟩⟩,⟨⟨(R Z692 u16 16),(R Z4132 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1444,(R (R Z4966 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5699 u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3243,Z7520,Z3243,Z3243⟩⟩,⟨⟨Z971,(R Z4359 u124 124),Z971,Z971⟩,⟨(R u93 Z1594 93),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2612 113),(R Z6070 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3489,(R (R Z7785 u35 35) u99 99),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1001 24),(R Z4458 u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1736,(R Z5092 u78 78),Z1736,Z1736⟩,⟨(R Z2675 u124 124),(R (R Z6260 u35 35) u99 99),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z188 u76 76),Z3825,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1197 u88 88),(R (R Z4746 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),Z5330,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,(R Z6606 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4067 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,(R (R (R Z4915 u12 12) u76 76) u78 78),Z1359,Z1359⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5500 u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3050 u124 124),Z6996,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4195,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u93 Z1493 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z5842,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3313 u124 124),(R (R Z7599 u35 35) u99 99),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,Z4538,Z1031,Z1031⟩,⟨Z1833,(R Z5155 u78 78),Z1833,Z1833⟩,⟨Z2749,Z6408,Z2749,Z2749⟩⟩,⟨⟨(R Z271 u38 38),Z3876,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1214 24),Z4784,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2172,Z5362,Z2172,Z2172⟩,⟨(R u113 Z2921 113),Z6704,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4095 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1395,(R (R Z4933 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2329,Z5579,Z2329,Z2329⟩,⟨(R Z3078 u64 64),(R Z7169 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z904,Z4248,Z904,Z904⟩,⟨(R u29 Z1509 29),(R (R Z5010 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2526 49),(R Z5869 u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3341,(R Z7707 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z4687,Z1095,Z1095⟩,⟨(R (R Z1869 u99 99) u104 104),Z5198,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2778,Z6510,Z2778,Z2778⟩⟩,⟨⟨Z329,Z3990,Z329,Z329⟩,⟨(R u93 Z1292 93),Z4826,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z5408,Z2199,Z2199⟩,⟨Z2982,(R (R Z6797 u35 35) u99 99),Z2982,Z2982⟩⟩,⟨⟨Z557,(R (R (R Z4112 u12 12) u76 76) u124 124),Z557,Z557⟩,⟨Z1415,(R (R Z4952 u12 12) u76 76),Z1415,Z1415⟩,⟨(R u45 Z2386 45),Z5643,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3205,(R Z7370 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z936,Z4314,Z936,Z936⟩,⟨(R u29 Z1566 29),(R (R Z5043 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2574,Z6002,Z2574,Z2574⟩,⟨Z3424,(R (R (R Z7769 u35 35) u99 99) u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1149 24),(R Z4724 u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104),Z5302,(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104),(R (R u103 (R (R Z2026 u99 99) u101 101) 103) u104 104)⟩,⟨(R u103 Z2821 103),(R (R Z6576 u35 35) u99 99),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u24 Z356 24),Z4042,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1335,Z4894,Z1335,Z1335⟩,⟨Z2242,Z5452,Z2242,Z2242⟩,⟨Z3009,(R (R Z6852 u35 35) u99 99),Z3009,Z3009⟩⟩,⟨⟨Z696,(R Z4148 u78 78),Z696,Z696⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z4972 u12 12) u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5732,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3259,(R (R Z7532 u35 35) u99 99),Z3259,Z3259⟩⟩,⟨⟨Z983,Z4368,Z983,Z983⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5067 u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2628,Z6120,Z2628,Z2628⟩,⟨Z3498,(R (R (R Z7795 u35 35) u64 64) u99 99),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1006 24),Z4487,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u102 Z1751 102),(R Z5103 u78 78),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2679 u124 124),Z6352,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z193 u76 76),Z3854,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1202 24),(R (R Z4750 u12 12) u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2136,Z5338,Z2136,Z2136⟩,⟨(R Z2861 u64 64),(R (R Z6626 u64 64) u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4071 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1370,Z1370⟩,⟨(R u45 Z2302 45),Z5511,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3056,(R Z7009 u104 104),Z3056,Z3056⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z4206,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u93 Z1497 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),Z5849,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,(R (R Z7611 u64 64) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u88 88),Z4584,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1837,(R Z5177 u78 78),Z1837,Z1837⟩,⟨(R u102 Z2763 102),Z6424,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3881,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1218 24),Z4794,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2177,Z5377,Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z6713,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R (R Z4099 u12 12) u76 76),Z512,Z512⟩,⟨Z1402,(R (R Z4938 u12 12) u76 76),Z1402,Z1402⟩,⟨(R u45 Z2335 45),Z5594,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7240 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z921,Z4254,Z921,Z921⟩,⟨(R u93 Z1530 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2531 49),Z5962,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,Z7724,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨Z1120,Z4694,Z1120,Z1120⟩,⟨(R u102 Z1968 102),Z5212,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2787,(R (R Z6534 u35 35) u99 99),Z2787,Z2787⟩⟩,⟨⟨Z334,Z3998,Z334,Z334⟩,⟨Z1307,Z4836,Z1307,Z1307⟩,⟨Z2218,(R Z5412 u124 124),Z2218,Z2218⟩,⟨Z2992,(R (R Z6809 u35 35) u99 99),Z2992,Z2992⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4117 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1422,(R (R Z4956 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u109 Z2409 109),(R Z5647 u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3209,(R (R Z7492 u35 35) u99 99),Z3209,Z3209⟩⟩,⟨⟨Z958,Z4326,Z958,Z958⟩,⟨(R u93 Z1580 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),Z6014,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3454,(R (R (R Z7773 u35 35) u99 99) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3787,Z160,Z160⟩,⟨(R u24 Z1158 24),Z4732,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2048,Z5306,Z2048,Z2048⟩,⟨Z2828,(R (R Z6584 u35 35) u99 99),Z2828,Z2828⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4051 u12 12) u76 76) u78 78),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1343,(R Z4901 u124 124),Z1343,Z1343⟩,⟨Z2248,Z5466,Z2248,Z2248⟩,⟨Z3023,(R Z6857 u104 104),Z3023,Z3023⟩⟩,⟨⟨(R Z747 u16 16),(R Z4164 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1476 29),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2468 80),(R Z5744 u124 124),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3292,(R (R Z7536 u35 35) u99 99),Z3292,Z3292⟩⟩,⟨⟨Z988,Z4406,Z988,Z988⟩,⟨(R u80 Z1648 80),(R Z5072 u78 78),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2650,(R (R Z6136 u35 35) u99 99),Z2650,Z2650⟩,⟨Z3506,(R Z7800 u104 104),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1017,Z4499,Z1017,Z1017⟩,⟨(R u102 Z1756 102),(R Z5127 u78 78),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2708 113),Z6380,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1206 24),(R Z4767 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2152,(R Z5349 u124 124),Z2152,Z2152⟩,⟨Z2877,Z6648,Z2877,Z2877⟩⟩,⟨⟨Z466,(R (R Z4078 u12 12) u76 76),Z466,Z466⟩,⟨Z1383,(R (R Z4923 u12 12) u76 76),Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z5530,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3066,Z7084,Z3066,Z3066⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4231,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),Z5859,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3327,(R (R Z7688 u35 35) u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R Z4662 u124 124),Z1042,Z1042⟩,⟨Z1858,(R Z5183 u78 78),Z1858,Z1858⟩,⟨(R u102 Z2770 102),Z6440,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3886,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1224 24),Z4809,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2183,Z5381,Z2183,Z2183⟩,⟨Z2953,(R Z6730 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z530,(R (R Z4103 u12 12) u76 76),Z530,Z530⟩,⟨Z1407,(R (R Z4942 u12 12) u76 76),Z1407,Z1407⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5613,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3179 u64 64),Z7275,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z926,Z4263,Z926,Z926⟩,⟨(R Z1552 u78 78),(R (R Z5020 u12 12) u76 76),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2551 113),Z5980,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3375,(R (R (R Z7733 u35 35) u99 99) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,Z4704,Z1140,Z1140⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z5221,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R Z2810 u39 39),Z6546,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z341 103),Z4026,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1321,Z4847,Z1321,Z1321⟩,⟨Z2231,(R Z5416 u124 124),Z2231,Z2231⟩,⟨(R Z2996 u124 124),(R (R Z6830 u35 35) u99 99),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4122 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1431,(R (R Z4962 u12 12) u76 76),Z1431,Z1431⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5669 u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3234 u64 64),Z7512,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z967,Z4350,Z967,Z967⟩,⟨(R u93 Z1590 93),(R (R (R Z5051 u12 12) u76 76) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2600 u35 35),Z6030,(R Z2600 u35 35),(R Z2600 u35 35)⟩,⟨Z3462,(R (R Z7780 u35 35) u99 99),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3799,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1174,(R (R Z4736 u12 12) u76 76),Z1174,Z1174⟩,⟨(R (R Z2053 u38 38) u39 39),Z5320,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2832 103),(R (R Z6592 u35 35) u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4056 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1348,(R (R (R Z4905 u12 12) u76 76) u78 78),Z1348,Z1348⟩,⟨Z2256,Z5471,Z2256,Z2256⟩,⟨Z3042,(R Z6893 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4178 u78 78) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1485 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2480 80),Z5777,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3299,(R Z7556 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z993,Z4416,Z993,Z993⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5076 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2654,Z6180,Z2654,Z2654⟩,⟨Z3546,(R (R Z7817 u64 64) u104 104),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z998,Z4446,Z998,Z998⟩,⟨(R Z1733 u38 38),(R (R Z5085 u78 78) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2667,Z6228,Z2667,Z2667⟩⟩,⟨⟨Z179,Z3821,Z179,Z179⟩,⟨Z1194,(R (R Z4741 u12 12) u76 76),Z1194,Z1194⟩,⟨(R u109 Z2110 109),Z5327,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u24 Z2844 24),(R (R (R Z6600 u35 35) u64 64) u99 99),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4064 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,(R (R (R Z4910 u12 12) u76 76) u78 78),Z1356,Z1356⟩,⟨Z2279,Z5495,Z2279,Z2279⟩,⟨(R Z3047 u124 124),Z6954,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4188 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1490 93),(R (R Z4987 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R Z5786 u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3310,(R (R Z7588 u35 35) u99 99),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,Z4512,Z1025,Z1025⟩,⟨Z1830,(R Z5152 u78 78),Z1830,Z1830⟩,⟨Z2736,(R Z6398 u64 64),Z2736,Z2736⟩⟩,⟨⟨Z261,Z3873,Z261,Z261⟩,⟨(R u24 Z1211 24),(R Z4781 u124 124),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2165,Z5359,Z2165,Z2165⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6670 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z495,(R (R Z4084 u12 12) u76 76),Z495,Z495⟩,⟨Z1391,(R (R Z4930 u12 12) u76 76),Z1391,Z1391⟩,⟨(R u109 Z2323 109),Z5550,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3074 u64 64),(R (R Z7139 u35 35) u99 99),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4244 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,(R Z5866 u124 124),Z2522,Z2522⟩,⟨Z3335,(R (R (R Z7704 u35 35) u64 64) u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),(R Z4682 u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5195,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2775,(R (R Z6500 u35 35) u99 99),Z2775,Z2775⟩⟩,⟨⟨(R Z323 u39 39),(R Z3980 u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1281 93),Z4822,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2188,(R Z5405 u124 124),Z2188,Z2188⟩,⟨Z2970,(R (R Z6770 u35 35) u99 99),Z2970,Z2970⟩⟩,⟨⟨Z554,(R (R Z4108 u12 12) u76 76),Z554,Z554⟩,⟨Z1412,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1412,Z1412⟩,⟨Z2382,Z5634,Z2382,Z2382⟩,⟨Z3195,(R (R Z7311 u35 35) u99 99),Z3195,Z3195⟩⟩,⟨⟨Z932,(R Z4302 u124 124),Z932,Z932⟩,⟨(R u29 Z1557 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2556 113),(R (R Z5996 u35 35) u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3385,(R (R (R Z7740 u35 35) u64 64) u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,Z4718,Z1146,Z1146⟩,⟨(R u103 Z2023 103),Z5293,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2818,(R (R (R Z6570 u35 35) u99 99) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u103 Z346 103),Z4036,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1329,(R Z4886 u124 124),Z1329,Z1329⟩,⟨(R Z2239 u99 99),Z5438,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3004,(R (R Z6849 u35 35) u99 99),Z3004,Z3004⟩⟩,⟨⟨(R Z693 u16 16),(R Z4134 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1450,(R (R Z4967 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u109 Z2424 109),Z5701,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3245,(R Z7521 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z972,Z4362,Z972,Z972⟩,⟨(R u93 Z1595 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2614 113),Z6078,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,(R (R (R Z7786 u35 35) u64 64) u99 99),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1002 24),(R Z4459 u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1737 u38 38),(R Z5097 u78 78),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2676 u124 124),Z6286,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z189 u76 76),Z3829,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1198 u88 88),(R (R Z4747 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),Z5333,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2853 24),(R Z6616 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4068 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,(R (R (R Z4916 u12 12) u76 76) u78 78),Z1360,Z1360⟩,⟨(R (R Z2294 u76 76) u124 124),Z5501,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3051,(R (R Z7002 u35 35) u99 99),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4199,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1494 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),(R Z5844 u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3315 u124 124),(R (R (R Z7604 u35 35) u64 64) u99 99),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1035,Z4548,Z1035,Z1035⟩,⟨Z1834,(R Z5173 u78 78),Z1834,Z1834⟩,⟨Z2752,(R (R Z6414 u35 35) u99 99),Z2752,Z2752⟩⟩,⟨⟨(R Z273 u38 38),Z3878,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1215 24),Z4788,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2174,Z5371,Z2174,Z2174⟩,⟨(R u113 Z2927 113),(R Z6706 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4096 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1396,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1396,Z1396⟩,⟨(R u45 Z2330 45),Z5580,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7204,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z906,Z4250,Z906,Z906⟩,⟨(R u29 Z1510 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2527 49),(R Z5870 u124 124),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,(R Z7708 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1107 24),Z4690,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1870 u104 104),(R Z5205 u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u102 Z2779 102),Z6512,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u103 Z330 103),Z3992,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1293 93),Z4828,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2205,(R Z5409 u124 124),Z2205,Z2205⟩,⟨Z2989,Z6800,Z2989,Z2989⟩⟩,⟨⟨Z558,(R (R Z4114 u12 12) u76 76),Z558,Z558⟩,⟨Z1417,(R (R Z4953 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u45 Z2394 45),(R Z5644 u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3206,(R Z7375 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z941,Z4315,Z941,Z941⟩,⟨(R u29 Z1567 29),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,Z6004,Z2575,Z2575⟩,⟨Z3427,(R (R (R Z7770 u35 35) u99 99) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1152 24),(R Z4726 u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5303,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2822,(R (R Z6578 u35 35) u99 99),Z2822,Z2822⟩⟩,⟨⟨Z357,Z4044,Z357,Z357⟩,⟨Z1337,(R Z4898 u124 124),Z1337,Z1337⟩,⟨Z2243,Z5457,Z2243,Z2243⟩,⟨Z3011,(R (R Z6854 u35 35) u99 99),Z3011,Z3011⟩⟩,⟨⟨Z724,(R Z4152 u78 78),Z724,Z724⟩,⟨(R u29 Z1468 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5735 u124 124),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3260,(R (R Z7533 u35 35) u99 99),Z3260,Z3260⟩⟩,⟨⟨Z984,Z4374,Z984,Z984⟩,⟨(R u80 Z1638 80),(R Z5068 u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2645,Z6128,Z2645,Z2645⟩,⟨Z3501,(R (R (R Z7796 u35 35) u64 64) u99 99),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1007 24),Z4490,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1752,(R Z5110 u78 78),Z1752,Z1752⟩,⟨(R Z2680 u124 124),Z6360,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3855,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1203 24),(R Z4756 u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2149,Z5339,Z2149,Z2149⟩,⟨Z2867,(R (R Z6628 u64 64) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z455,(R (R Z4073 u12 12) u76 76),Z455,Z455⟩,⟨Z1376,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1376,Z1376⟩,⟨(R u45 Z2312 45),Z5526,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3060,(R (R Z7015 u64 64) u104 104),Z3060,Z3060⟩⟩,⟨⟨Z830,Z4207,Z830,Z830⟩,⟨(R u93 Z1498 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2513 113),Z5852,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,(R Z7617 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1039,Z4651,Z1039,Z1039⟩,⟨Z1838,(R (R Z5180 u78 78) u124 124),Z1838,Z1838⟩,⟨Z2764,Z6426,Z2764,Z2764⟩⟩,⟨⟨Z285,Z3882,Z285,Z285⟩,⟨(R u24 Z1219 24),Z4795,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2178,Z5378,Z2178,Z2178⟩,⟨(R u113 Z2939 113),(R (R Z6722 u35 35) u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z524,(R (R Z4100 u12 12) u76 76),Z524,Z524⟩,⟨Z1403,(R (R Z4939 u12 12) u76 76),Z1403,Z1403⟩,⟨(R u45 Z2336 45),Z5601,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7243,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z922,Z4256,Z922,Z922⟩,⟨(R u93 Z1531 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),Z5974,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,(R Z7726 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z1128,Z4696,Z1128,Z1128⟩,⟨(R u102 Z1969 102),Z5216,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2796,(R (R Z6536 u35 35) u99 99),Z2796,Z2796⟩⟩,⟨⟨(R u103 Z335 103),Z4002,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1310,Z4837,Z1310,Z1310⟩,⟨Z2219,Z5413,Z2219,Z2219⟩,⟨(R Z2993 u124 124),(R Z6810 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4118 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1424,(R (R Z4959 u12 12) u76 76),Z1424,Z1424⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5658,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3211,Z7495,Z3211,Z3211⟩⟩,⟨⟨Z959,Z4330,Z959,Z959⟩,⟨(R u93 Z1581 93),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2586 49),Z6016,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3456,(R (R (R Z7774 u35 35) u99 99) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3793,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1160,(R (R (R Z4733 u12 12) u76 76) u78 78),Z1160,Z1160⟩,⟨Z2049,(R Z5311 u124 124),Z2049,Z2049⟩,⟨(R u103 Z2829 103),(R (R Z6586 u35 35) u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1344,(R Z4902 u124 124),Z1344,Z1344⟩,⟨Z2250,Z5467,Z2250,Z2250⟩,⟨Z3037,(R (R Z6862 u64 64) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R Z748 u16 16),(R Z4166 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2471 80),Z5746,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3293,(R (R Z7537 u35 35) u99 99),Z3293,Z3293⟩⟩,⟨⟨Z989,(R Z4410 u124 124),Z989,Z989⟩,⟨(R u80 Z1651 80),(R Z5073 u78 78),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2651,(R Z6138 u104 104),Z2651,Z2651⟩,⟨Z3528,(R (R Z7802 u64 64) u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,(R Z4502 u124 124),Z1018,Z1018⟩,⟨(R u102 Z1757 102),(R (R Z5135 u78 78) u124 124),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2714 113),Z6384,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3863,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1207 24),Z4770,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2157,Z5350,Z2157,Z2157⟩,⟨(R Z2887 u104 104),(R Z6651 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z476,(R (R Z4079 u12 12) u76 76),Z476,Z476⟩,⟨Z1384,(R (R Z4924 u12 12) u76 76),Z1384,Z1384⟩,⟨(R u109 Z2317 109),Z5531,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3067,(R (R Z7086 u35 35) u99 99),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4232,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),(R Z5861 u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,(R (R (R Z7697 u35 35) u99 99) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z61,Z3691,Z61,Z61⟩,⟨(R u29 Z1044 29),(R Z4663 u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,(R (R Z5184 u78 78) u124 124),Z1859,Z1859⟩,⟨Z2771,Z6444,Z2771,Z2771⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z3899 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1226 24),Z4813,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2184,Z5398,Z2184,Z2184⟩,⟨Z2958,(R (R Z6739 u35 35) u99 99),Z2958,Z2958⟩⟩,⟨⟨Z531,(R (R Z4104 u12 12) u76 76),Z531,Z531⟩,⟨Z1408,(R (R Z4945 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u109 Z2358 109),(R Z5614 u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3180 u64 64),Z7280,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z927,Z4266,Z927,Z927⟩,⟨Z1553,(R (R Z5036 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u113 Z2552 113),Z5986,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3378,(R (R Z7734 u35 35) u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),(R Z4711 u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z5225,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R Z2812 u39 39),Z6556,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u103 Z342 103),Z4028,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1322,Z4848,Z1322,Z1322⟩,⟨Z2234,Z5417,Z2234,Z2234⟩,⟨Z2997,(R Z6831 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4124 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1437 u12 12),(R (R (R Z4963 u12 12) u76 76) u124 124),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2420 109),Z5671,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3235 u64 64),(R (R Z7513 u35 35) u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z968,Z4352,Z968,Z968⟩,⟨(R u93 Z1591 93),(R (R Z5052 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2602 113),Z6048,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3463,(R (R (R Z7781 u35 35) u64 64) u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3800,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1186,(R (R Z4737 u12 12) u76 76),Z1186,Z1186⟩,⟨(R Z2055 u39 39),Z5322,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2833 103),(R (R Z6594 u35 35) u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4058 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1352,(R (R (R Z4906 u12 12) u76 76) u78 78),Z1352,Z1352⟩,⟨Z2259,Z5472,Z2259,Z2259⟩,⟨Z3043,(R Z6900 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4180 u78 78) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1486 93),(R (R Z4981 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u104 104),Z5782,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3300,(R Z7565 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u24 Z994 24),Z4418,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5077 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2660,Z6192,Z2660,Z2660⟩,⟨Z3547,(R Z7822 u64 64),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34404 ok34404)
