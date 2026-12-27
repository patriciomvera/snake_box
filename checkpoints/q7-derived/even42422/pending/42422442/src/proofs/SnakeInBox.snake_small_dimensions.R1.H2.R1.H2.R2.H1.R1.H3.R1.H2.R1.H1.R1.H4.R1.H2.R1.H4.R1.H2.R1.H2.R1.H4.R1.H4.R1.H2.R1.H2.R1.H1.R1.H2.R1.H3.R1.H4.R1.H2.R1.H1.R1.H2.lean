import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s25048 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 127005875314855) (lf 7379508363183486566428) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292335) (lf 1071941932995690510) (lf 12819292335) (lf 12819292335)) (lf 7315693637)) (node (node (lf 5167620109) (lf 13087506460) (lf 5167620109) (lf 5167620109)) (node (lf 130303739076749) (lf 117658348077086) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 1062926485121400844) (lf 15638077641) (lf 15638077641)) (lf 1067481769849749676)) (node (node (lf 83417800140907063963435012) (lf 13087719478) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 7084360467899201519662) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 828752495148040224) (lf 14430134419) (lf 14430134419)) (lf 16510730462)) (node (node (lf 86441664369572614550798358) (lf 819747494782369816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362543145) (lf 9298077853035035983936) (lf 4362543145) (lf 4362543145)) (node (lf 999920077649821850) (lf 8560081975002093977638) (lf 999920077649821850) (lf 999920077649821850)) (lf 3506485))) (node (node (node (lf 7158066364012550996100) (lf 92369915805720) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 112160655638556) (lf 3288670245) (lf 3288670245)) (node (lf 106115490054320) (lf 114359611818016) (lf 106115490054320) (lf 106115490054320)) (lf 7449944167)) (node (node (lf 2080497675) (lf 107212987547678) (lf 2080497675) (lf 2080497675)) (node (lf 97318524510351) (lf 7084369471799921393704) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344237589254090412032012) (lf 738668406630514702) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2007157)) (node (node (lf 47830836387863) (lf 13422362691) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 954858784151945262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295802005) (lf 936845484885409824) (lf 14295802005) (lf 14295802005)) (lf 3178761)) (node (node (lf 6509830175) (lf 900818886352863256) (lf 6509830175) (lf 6509830175)) (node (lf 516147) (lf 13422411848) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 8560226107782356140102) (lf 14832804045) (lf 14832804045)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 123158389325848) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468516) (lf 8264898036627138740254) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8412670170696942895236) (lf 1044926383417786406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927)) (node (node (lf 783713206178758790) (lf 1008913530189774888) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3288719405) (lf 116559507521576) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 8560081961807954444302) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135041811574325428)) (node (node (lf 963870386419851398) (lf 639043) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107957911) (lf 105565196386356) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650887) (lf 1071965570347876384) (lf 16577650887) (lf 16577650887)) (lf 3391773)) (node (node (lf 1368227) (lf 963880277192015896) (lf 1368227) (lf 1368227)) (node (lf 1548349) (lf 15033172046) (lf 1548349) (lf 1548349)) (lf 1827031) (lf 3359055))) (node (node (node (lf 891803995751956615) (lf 810733699330375708) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 59926403915789) (lf 7527091324072197799966) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528773) (lf 1071971070926241872) (lf 4899528773) (lf 4899528773)) (lf 16040943819)) (node (node (lf 1543675923) (lf 13087653934) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 105564659515436) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 7674584206371291693076) (lf 53331750412365) (lf 53331750412365)) (lf 958521)) (node (node (lf 1286173) (lf 756690501989793816) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 864791189248278582) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 7305703376888051138596) (lf 1007709) (lf 1007709)) (lf 3211559)) (node (node (lf 125906229502117) (lf 8264852999531353325596) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 891797947766325260) (lf 12685058205) (lf 12685058205)) (lf 1876131) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 98966515908636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564847) (lf 738675561106538518) (lf 1564847) (lf 1564847)) (lf 6778560549)) (node (node (lf 112710479093899) (lf 756694358199435294) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707709976289488486540) (lf 7084324435803647606824) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214667) (lf 7674584201973245181964) (lf 5302214667) (lf 5302214667)) (lf 61030076637231)) (node (node (lf 99516339626117) (lf 105558351306816) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740197) (lf 7379517380278345973806) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879364) (lf 1044925280483049504) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 135255903944894)) (node (node (lf 855771350710796430) (lf 810742494416699416) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107974313) (lf 8265096213702441074752) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 7674737338654227218470) (lf 8389402717) (lf 8389402717)) (lf 3424567))) (node (node (node (lf 303109) (lf 100066497314840) (lf 303109) (lf 303109)) (node (lf 7046766629) (lf 1134992876326469660) (lf 7046766629) (lf 7046766629)) (node (lf 680003) (lf 747687708499165220) (lf 680003) (lf 680003)) (lf 7449927751)) (node (node (lf 5301854223) (lf 1008895937332641822) (lf 5301854223) (lf 5301854223)) (node (lf 105015240155279) (lf 100066832859176) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082829) (lf 936826793187606542) (lf 114912724082829) (lf 114912724082829)) (lf 68727329169461)) (node (node (lf 84023517438318590189256710) (lf 963882476215304259) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857884217955877012) (lf 8265096203806836424750) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 936849882931986464) (lf 1761367) (lf 1761367)) (lf 3375377)) (node (node (lf 53328528777241) (lf 12080021528) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124558540946620442) (lf 9298122893429356281928) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832738461) (lf 9003074071839315427408) (lf 14832738461) (lf 14832738461)) (lf 3293509))) (node (node (node (lf 319495) (lf 1597464) (lf 319495) (lf 319495)) (node (lf 3154485291) (lf 8264916051025648255006) (lf 3154485291) (lf 3154485291)) (node (lf 47834057990151) (lf 936845489918836784) (lf 47834057990151) (lf 47834057990151)) (lf 13282128667113555558440)) (node (node (lf 401423) (lf 810742501865848876) (lf 401423) (lf 401423)) (node (lf 4362477613) (lf 138549740404776) (lf 4362477613) (lf 4362477613)) (node (lf 44535523106831) (lf 8707800029585975410702) (lf 44535523106831) (lf 44535523106831)) (lf 16577880247)) (node (node (lf 2214797333) (lf 14227767363) (lf 2214797333) (lf 2214797333)) (node (lf 101717107859607) (lf 109963242962996) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1071971067906097184) (lf 135804116066455) (lf 135804116066455)) (lf 3522845)) (node (node (lf 29140078370853) (lf 13690830872) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389140541) (lf 123159530176596) (lf 8389140541) (lf 8389140541)) (lf 6510321745) (lf 3375445))) (node (node (node (lf 335897) (lf 918823944650850332) (lf 335897) (lf 335897)) (node (lf 90673421238057828838834188) (lf 8265006123018195828766) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416069) (lf 6493920523659648335884) (lf 5436416069) (lf 5436416069)) (lf 1941613)) (node (node (lf 14161191059) (lf 954862087988478004) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 918828887218683948) (lf 16308936883) (lf 16308936883)) (node (lf 6510223439) (lf 8707800032884510294036) (lf 6510223439) (lf 6510223439)) (lf 1024123)) (node (node (lf 85837127663781805736280084) (lf 918820090991050776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558569) (lf 7896125297933001785398) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 9076590807967389319204) (lf 680011) (lf 680011)) (lf 3375405)) (node (node (lf 8412490009117514285188) (lf 7084306414808068325404) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091037) (lf 675618011243266062) (lf 16980091037) (lf 16980091037)) (lf 1892515) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 7896071240443822080028) (lf 26940786663461) (lf 26940786663461)) (node (lf 96716463925156082222497824) (lf 96760244731931) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 15638241445)) (node (node (lf 112711552966797) (lf 819741998096760862) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189316623) (lf 7379481348182792060968) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 8707800028486463782924) (lf 1679437) (lf 1679437)) (lf 131407344877742)) (node (node (lf 954848892909928580) (lf 12886237248) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 134702322573477) (lf 864786791201767470) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509764628) (lf 828753594659684384) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3195139)) (node (node (lf 8191210140077751713934) (lf 11543085080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565532897460) (lf 117660629778496) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820701) (lf 8560118009296671146032) (lf 6241820701) (lf 6241820701)) (lf 3359035))) (node (node (node (lf 2483200005) (lf 112161125400600) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222823) (lf 117658213859356) (lf 101716705222823) (lf 101716705222823)) (node (lf 1728707) (lf 891802896575283236) (lf 1728707) (lf 1728707)) (lf 16040927463)) (node (node (lf 43433863667727) (lf 13087522846) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010555477762724118670) (lf 105564391079976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 1098956382188863502) (lf 130306155323589) (lf 130306155323589)) (lf 139104664461525)) (node (node (lf 118208171532435) (lf 1135019264605519939) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 891820483057057824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3195157)) (node (node (lf 4362346521) (lf 12214255640) (lf 4362346521) (lf 4362346521)) (node (lf 1548443) (lf 8265096220299510841420) (lf 1548443) (lf 1548443)) (lf 6510338127) (lf 3260743))) (node (node (node (lf 2617434119) (lf 734173611149213724) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 8264925058224903012382) (lf 11745452171) (lf 11745452171)) (node (lf 127007083520135) (lf 1107982275759226928) (lf 127007083520135) (lf 127007083520135)) (lf 1049465172316979368)) (node (node (lf 401421) (lf 11543273516) (lf 401421) (lf 401421)) (node (lf 106114751783081) (lf 7084360466799689891884) (lf 106114751783081) (lf 106114751783081)) (node (lf 61028197523471) (lf 738671705165398036) (lf 61028197523471) (lf 61028197523471)) (lf 1112522164304265398)) (node (node (lf 1269787) (lf 1135024762163740739) (lf 1269787) (lf 1269787)) (node (lf 135801968418967) (lf 1008905279020580916) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101239497) (lf 1108016358136594464) (lf 15101239497) (lf 15101239497)) (lf 3473695)) (node (node (lf 88255274414891845003001860) (lf 14362001432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094009373) (lf 138553498501216) (lf 4094009373) (lf 4094009373)) (lf 123709958095056) (lf 3359063))) (node (node (node (lf 9597722763) (lf 954848888547205148) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 7896125284738862252062) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 738667307118886924) (lf 13490512069) (lf 13490512069)) (lf 139104127639725)) (node (node (lf 7748434236364146507923) (lf 1135006073083625524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1008900880974069804) (lf 1482805) (lf 1482805)) (node (lf 14027423944) (lf 9076897043945958047764) (lf 14027423944) (lf 14027423944)) (lf 8389566573)) (node (node (lf 846763051944411276) (lf 756691601501437976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3825655849) (lf 117659958689846) (lf 3825655849) (lf 3825655849)) (node (lf 1810643) (lf 7674737337554715590692) (lf 1810643) (lf 1810643)) (lf 3359023)) (node (node (lf 30239724216359) (lf 6420241642551826022428) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 747682759824424974) (lf 4362592287) (lf 4362592287)) (lf 1990851) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 85766403489816) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 109961632350236) (lf 3288670247) (lf 3288670247)) (node (lf 869299194305118384) (lf 107756703186971) (lf 869299194305118384) (lf 869299194305118384)) (lf 16443547845)) (node (node (lf 918828892453707914) (lf 878307491057238046) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 91277957943850287122169894) (lf 7084360464600666636328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162629) (lf 7674512145478718750734) (lf 59928820162629) (lf 59928820162629)) (lf 16443662515)) (node (node (lf 954862087519248516) (lf 1135012667535679552) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973625493) (lf 109962840309806) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 1098969576328445984) (lf 134704470319253) (lf 134704470319253)) (lf 3482023)) (node (node (lf 2214846489) (lf 1008901980485435416) (lf 2214846489) (lf 2214846489)) (node (lf 516157) (lf 138551351017536) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 7674737355146901635140) (lf 15101305045) (lf 15101305045)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 116553870237720) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 6641584558137745408030) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747322053) (lf 792724804284579878) (lf 117111747322053) (lf 117111747322053)) (lf 16577847527)) (node (node (lf 86871016292486) (lf 783718705078321192) (lf 86871016292486) (lf 86871016292486)) (node (lf 8781505959783715618958) (lf 112161460944936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 7674584203072756809742) (lf 130306960629901) (lf 130306960629901)) (lf 1135041812513980628)) (node (node (lf 819742003734659206) (lf 117653516173347) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104730989123407855654) (lf 8264961099116549947444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650899) (lf 1098986069003108384) (lf 16577650899) (lf 16577650899)) (lf 3424537)) (node (node (lf 303139) (lf 1008911876090232856) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 123158993305676) (lf 1466539) (lf 1466539)) (lf 6375989279) (lf 3391821))) (node (node (node (lf 13355835527) (lf 774708756574732316) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 8264952079822667284510) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 1044942876092203076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449976939)) (node (node (lf 663585) (lf 864786796906020910) (lf 663585) (lf 663585)) (node (lf 105564995961004) (lf 9297969755648862617644) (lf 105564995961004) (lf 105564995961004)) (node (lf 100949364644900102929465358) (lf 891794094777696276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 974953)) (node (node (lf 1286299) (lf 16912769148) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651925158) (lf 9298113875234985246772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034122440) (lf 8560036937906308562980) (lf 15034122440) (lf 15034122440)) (lf 3195173)) (node (node (lf 125905692598437) (lf 6346391615862070296604) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 698139315498287116) (lf 12953559213) (lf 12953559213)) (lf 1892581) (lf 3490135))) (node (node (node (lf 13624270987) (lf 1008895937198424092) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 1008893184392675358) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012103) (lf 882782497342226444) (lf 15638012103) (lf 15638012103)) (lf 130307497500845)) (node (node (lf 46731190542357) (lf 963870381587324982) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 117659287601196) (lf 64324987412517) (lf 64324987412517)) (node (lf 7718215763) (lf 6493992586751244533782) (lf 7718215763) (lf 7718215763)) (lf 139104597278908)) (node (node (lf 8117414155484147122316) (lf 86866653331480) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543157) (lf 109964048269376) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 9002947946860493013028) (lf 1826971) (lf 1826971)) (lf 3309875)) (node (node (lf 88859811120682653817520134) (lf 94568469331996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575607) (lf 882790748645785614) (lf 12953575607) (lf 12953575607)) (lf 7315726437) (lf 3309929))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 7527082315773431414812) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 738675560972320788) (lf 12819292319) (lf 12819292319)) (lf 7315693605)) (node (node (lf 5167751181) (lf 1134996726765027356) (lf 5167751181) (lf 5167751181)) (node (lf 6936768500368374268044) (lf 123155906297886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249747652) (lf 1098955282677235724) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1135037413930401964)) (node (node (lf 83418980840614172431630340) (lf 1135014320695902262) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93089501971846011145191444) (lf 8264952088618760306734) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 882795691481792544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16510730430)) (node (node (lf 86441664369572614550798350) (lf 864783491727163416) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362543129) (lf 1008911876090347584) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 9002803832771928522790) (lf 1810525) (lf 1810525)) (lf 3522869))) (node (node (node (lf 1089541) (lf 94568939094040) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 9298077833243826683932) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 127553751547936) (lf 565315) (lf 565315)) (lf 7986815079)) (node (node (lf 3154239499) (lf 954849988058832926) (lf 3154239499) (lf 3154239499)) (node (lf 131403519221931) (lf 819747496393097256) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947084) (lf 792711602964267022) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389566549)) (node (node (lf 47832447000599) (lf 13423370312) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 963865983540903982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 1044931877552914464) (lf 16443416725) (lf 16443416725)) (lf 3211529)) (node (node (lf 53330676293663) (lf 918833285130780696) (lf 53330676293663) (lf 53330676293663)) (node (lf 516139) (lf 116561655005256) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 9002947965552190685254) (lf 16980353237) (lf 16980353237)) (lf 3547567))) (node (node (node (lf 1105927) (lf 286744) (lf 1105927) (lf 1105927)) (node (lf 1044936280432255142) (lf 92369580261406) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8412670172895966150788) (lf 828759098861748272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959)) (node (node (lf 122893) (lf 13087604776) (lf 122893) (lf 122893)) (node (lf 3288719401) (lf 9298113868637915480104) (lf 3288719401) (lf 3288719401)) (node (lf 8707854107422429315212) (lf 7674674275065304383502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023543)) (node (node (lf 1677910037) (lf 1597518) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669491) (lf 9298023803242437673012) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430036119) (lf 1098987168514752544) (lf 14430036119) (lf 14430036119)) (lf 3440925)) (node (node (lf 1400995) (lf 13422362648) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 1135030259721961550) (lf 4362575925) (lf 4362575925)) (lf 14967038111) (lf 3408207))) (node (node (node (lf 204807) (lf 864780749122306076) (lf 204807) (lf 204807)) (node (lf 90671650296583557193433100) (lf 8264961087021922041886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436416071) (lf 1099005862830047336) (lf 5436416071) (lf 5436416071)) (lf 16040943787)) (node (node (lf 82814444134824463330082835) (lf 819754099167117364) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 92487031301390908245950482) (lf 9298023798844391161900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436465229) (lf 6789194534027151147028) (lf 5436465229) (lf 5436465229)) (lf 7852597305)) (node (node (lf 18143888187405) (lf 810733698323546136) (lf 18143888187405) (lf 18143888187405)) (node (lf 31339772813353) (lf 8265006136212335362102) (lf 31339772813353) (lf 31339772813353)) (node (lf 778323) (lf 7674638258362913259556) (lf 778323) (lf 778323)) (lf 3260711)) (node (node (lf 125906229436549) (lf 86871887822876) (lf 125906229436549) (lf 125906229436549)) (node (lf 16980091061) (lf 936833944040112140) (lf 16980091061) (lf 16980091061)) (lf 1925351) (lf 3473755)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 9297969746852769595420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564831) (lf 792718756635082774) (lf 1564831) (lf 1564831)) (lf 15906709733)) (node (node (lf 95118293049477) (lf 783715955963707422) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 8264916056523206393896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 9002749775282748817420) (lf 15772262603) (lf 15772262603)) (lf 1648378493627318318)) (node (node (lf 117108525670533) (lf 954868679756505152) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740181) (lf 8264961095818015064110) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544200348022960848916) (lf 1062939679260966944) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1024097)) (node (node (lf 999886538786652302) (lf 864785690750451736) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288719529) (lf 116561118134336) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321693) (lf 8560226090190170095654) (lf 6510321693) (lf 6510321693)) (lf 3473719))) (node (node (node (lf 565253) (lf 100060054863896) (lf 565253) (lf 565253)) (node (lf 3825606697) (lf 8265096193911231774748) (lf 3825606697) (lf 3825606697)) (node (lf 1614019) (lf 792723704772952100) (lf 1614019) (lf 1614019)) (lf 7986798663)) (node (node (lf 5301985295) (lf 1008893184392585246) (lf 5301985295) (lf 5301985295)) (node (lf 131403519221903) (lf 7527136365566029725736) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 1044913185855111182) (lf 112713566560397) (lf 112713566560397)) (lf 139104664576213)) (node (node (lf 84023517546404981246148614) (lf 13691543628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 116559910174766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 1044936275599491104) (lf 65426780905495) (lf 65426780905495)) (lf 3408145)) (node (node (lf 4362346525) (lf 1135006070465789976) (lf 4362346525) (lf 4362346525)) (node (lf 1564861) (lf 138551887888456) (lf 1564861) (lf 1564861)) (lf 16980353181) (lf 3342661))) (node (node (node (lf 581639) (lf 138549404860440) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 94568603549726) (lf 11745468587) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 1044931880975925296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108474212521)) (node (node (lf 663567) (lf 864785697394393132) (lf 663567) (lf 663567)) (node (lf 4362477609) (lf 7084333445201925619756) (lf 4362477609) (lf 4362477609)) (node (lf 61028331806735) (lf 9002947934765865107470) (lf 61028331806735) (lf 61028331806735)) (lf 16577781975)) (node (node (lf 3825410069) (lf 1135023662652096579) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669479) (lf 9298059832039456702516) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255893) (lf 1098992666072973344) (lf 15101255893) (lf 15101255893)) (lf 3359007)) (node (node (lf 29140078338053) (lf 117653516173336) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094074925) (lf 138552693194836) (lf 4094074925) (lf 4094074925)) (lf 12986944728738600452128) (lf 3391829))) (node (node (node (lf 598041) (lf 918820090991370268) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 105563719991326) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028805) (lf 7231790286609372577804) (lf 7047028805) (lf 7047028805)) (lf 68726792429613)) (node (node (lf 12013723795) (lf 954862082686738484) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 7896125292435443646508) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 9002947938064399990804) (lf 5436448841) (lf 5436448841)) (lf 1007731)) (node (node (lf 85837127663781805736280076) (lf 963856087935844376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35737953558553) (lf 112162400469046) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007699) (lf 7674674287159932289060) (lf 1007699) (lf 1007699)) (lf 3391789)) (node (node (lf 8412526037914533249156) (lf 7822176177757792567324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 698140415144149006) (lf 1564735) (lf 1564735)) (lf 1990891) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 8265006121918684200988) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691389105) (lf 96767425511456) (lf 106115691389105) (lf 106115691389105)) (lf 16443613413)) (node (node (lf 774704907278172292) (lf 878301993499017246) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060967) (lf 8264925063722461151272) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921925) (lf 9003056020057410568204) (lf 44535388921925) (lf 44535388921925)) (lf 1990771)) (node (node (lf 954862087519248530) (lf 12885450816) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 134702322573461) (lf 8265006131814288850990) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916741) (lf 891803990382395424) (lf 14295916741) (lf 14295916741)) (lf 3293443)) (node (node (lf 18144022470681) (lf 1135001672419213336) (lf 18144022470681) (lf 18144022470681)) (node (lf 101717040857256) (lf 9298122889031309770816) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369933) (lf 8707691961886615994416) (lf 8389369933) (lf 8389369933)) (lf 3391803))) (node (node (node (lf 4630683653) (lf 112155286855704) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289447) (lf 123155772080156) (lf 128104984289447) (lf 128104984289447)) (node (lf 46734412161093) (lf 936838892849070116) (lf 46734412161093) (lf 46734412161093)) (lf 16577798375)) (node (node (lf 96217938911371) (lf 1134993975838007326) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 9298023796645367906344) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 1107963581577822222) (lf 114912724033677) (lf 114912724033677)) (lf 139104664461493)) (node (node (lf 100615985488007) (lf 1135019269370642508) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508519) (lf 9298167915131978907694) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104419007622332438) (lf 936856480001851424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277079)) (node (node (lf 6509830169) (lf 918839882200645656) (lf 6509830169) (lf 6509830169)) (node (lf 1564851) (lf 116561923440716) (lf 1564851) (lf 1564851)) (lf 6510338079) (lf 3293511))) (node (node (node (lf 4765048839) (lf 711654507528044572) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 95668115193886) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789314) (lf 1044936279022436408) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1049465172316979368)) (node (node (lf 663565) (lf 13087637548) (lf 663565) (lf 663565)) (node (lf 106114751766697) (lf 7527082324569524437036) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644900102929465414) (lf 747678904554356756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 974965)) (node (node (lf 237595) (lf 15033720928) (lf 237595) (lf 237595)) (node (lf 135802505322663) (lf 12080234548) (lf 135802505322663) (lf 135802505322663)) (node (lf 15034138836) (lf 6494001601647080685604) (lf 15034138836) (lf 15034138836)) (lf 3490079)) (node (node (lf 88255274414894044026257412) (lf 15033171992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107757) (lf 85221681618958) (lf 8389107757) (lf 8389107757)) (lf 843877) (lf 3408215))) (node (node (node (lf 11476770955) (lf 954870333855924252) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 112160789856286) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 747674506507845644) (lf 128106595147973) (lf 128106595147973)) (lf 130307900154029)) (node (node (lf 1220629) (lf 1135014320561684532) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 11543363628) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034097868) (lf 828744798566613014) (lf 15034097868) (lf 15034097868)) (lf 114852565098911132447113276)) (node (node (lf 990878240020267148) (lf 783713199668314136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825655833) (lf 123157516910646) (lf 3825655833) (lf 3825655833)) (node (lf 1810635) (lf 8560226089090658467876) (lf 1810635) (lf 1810635)) (lf 3408175)) (node (node (lf 56628540203047) (lf 774704903049543708) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309039) (lf 792718756098211854) (lf 4228309039) (lf 4228309039)) (lf 1990819) (lf 3309923)))) (node (node (node (node (lf 1597579) (lf 107212852920344) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 918820091125661724) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115624304824) (lf 107762541953056) (lf 106115624304824) (lf 106115624304824)) (lf 16443547813)) (node (node (lf 7527046286980775231620) (lf 900827138461597726) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91277957880799342247591950) (lf 7822230227550390878248) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388872717) (lf 675618011578810382) (lf 44535388872717) (lf 44535388872717)) (lf 16577880275)) (node (node (lf 1237015) (lf 109962102161480) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 9298059828740921819182) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 828759092217905184) (lf 16443482325) (lf 16443482325)) (lf 3514795)) (node (node (lf 35736342749209) (lf 11677319192) (lf 35736342749209) (lf 35736342749209)) (node (lf 499763) (lf 7822338331533634011208) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 8560181070686570725444) (lf 15101305037) (lf 15101305037)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 117653516083224) (lf 13221601413) (lf 13221601413)) (node (lf 128105521225897) (lf 7084306415907579953182) (lf 128105521225897) (lf 128105521225897)) (node (lf 125908377247941) (lf 828753601303609382) (lf 125908377247941) (lf 125908377247941)) (lf 16040911047)) (node (node (lf 95667109314694) (lf 810740302842593320) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959233624260750) (lf 963862685006020648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 8560027918612425900046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135041812513980596)) (node (node (lf 963857191810515078) (lf 117653516173379) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730989123407855638) (lf 100067638165556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134423) (lf 936857579513495584) (lf 14430134423) (lf 14430134423)) (lf 3490073)) (node (node (lf 319523) (lf 12885426200) (lf 319523) (lf 319523)) (node (lf 1466523) (lf 138552156323916) (lf 1466523) (lf 1466523)) (lf 15101321431) (lf 3457357))) (node (node (node (lf 11208417415) (lf 774704902311346204) (lf 11208417415) (lf 11208417415)) (node (lf 26941055082509) (lf 98966650126366) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575395639430) (lf 936857584546742342) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040960235)) (node (node (lf 663601) (lf 95668451000366) (lf 663601) (lf 663601)) (node (lf 105564995961000) (lf 8264961094718503436332) (lf 105564995961000) (lf 105564995961000)) (node (lf 100949364644900102929432590) (lf 1062930883167911956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 974905)) (node (node (lf 1302683) (lf 16912449603) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925142) (lf 117659824472116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 9002758795676143108132) (lf 778333) (lf 778333)) (lf 3309861)) (node (node (lf 99517145063557) (lf 6641539521041959993372) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559197) (lf 85221546655756) (lf 12953559197) (lf 12953559197)) (lf 1925349) (lf 3539287))) (node (node (node (lf 13624500363) (lf 1008913529384468508) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577741) (lf 10603839518) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399365) (lf 891789696731185164) (lf 14027399365) (lf 14027399365)) (lf 139104127393965)) (node (node (lf 46732801155093) (lf 963877534855512118) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 123156845821996) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 7674584207470803320854) (lf 14430150867) (lf 14430150867)) (lf 139104060407996)) (node (node (lf 1302559) (lf 1008893184392282136) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 7822338327135587500096) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 9076734923155465437220) (lf 1728715) (lf 1728715)) (lf 3326259)) (node (node (lf 88859811120685952352403462) (lf 8264925057125391384604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 891797947900542990) (lf 12953575599) (lf 12953575599)) (lf 7852597349) (lf 3342697))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 7822230220953321111580) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564855) (lf 792718756500865044) (lf 1564855) (lf 1564855)) (lf 7852564549)) (node (node (lf 42334217805837) (lf 1134992876326379548) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 138549069316126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 1107962482066194444) (lf 5302231115) (lf 5302231115)) (lf 1135037413527748780)) (node (node (lf 99516339626131) (lf 918839888039215168) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337380) (lf 98967723868206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 891802890870751264) (lf 1744981) (lf 1744981)) (lf 16510599358)) (node (node (lf 86441664369572064459407374) (lf 1008898681950502936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 3825541145) (lf 12885540928) (lf 3825541145) (lf 3825541145)) (node (lf 6510321749) (lf 7674674288259443916838) (lf 6510321749) (lf 6510321749)) (lf 3359031))) (node (node (node (lf 106501) (lf 98966985670680) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 1008892084881047580) (lf 3825541157) (lf 3825541157)) (node (lf 581699) (lf 129752774836256) (lf 581699) (lf 581699)) (lf 7047274567)) (node (node (lf 3154239495) (lf 963857187447791646) (lf 3154239495) (lf 3154239495)) (node (lf 97318524477583) (lf 7896026211044618059816) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 828740400520101902) (lf 114912724082885) (lf 114912724082885)) (lf 8389566517)) (node (node (lf 47830836371475) (lf 112163272900684) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 1008901980485697582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 1062946276330831904) (lf 134704470204565) (lf 134704470204565)) (lf 3293449)) (node (node (lf 2214830105) (lf 98961281417240) (lf 2214830105) (lf 2214830105)) (node (lf 1007679) (lf 9298113886230101524552) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 9003056051943247773766) (lf 14832803997) (lf 14832803997)) (lf 3178821))) (node (node (node (lf 122887) (lf 1335320) (lf 122887) (lf 122887)) (node (lf 1044936280432255140) (lf 9297915704756752678942) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 47834058006599) (lf 882802294390292528) (lf 47834058006599) (lf 47834058006599)) (lf 1908841)) (node (node (lf 2214715405) (lf 1134999476013858856) (lf 2214715405) (lf 2214715405)) (node (lf 4362477615) (lf 117659019165736) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898083468) (lf 7674728318260832927758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986667575)) (node (node (lf 2214797335) (lf 138551552344142) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091735) (lf 900818886755680308) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577650839) (lf 1107994367903711264) (lf 16577650839) (lf 16577650839)) (lf 3473693)) (node (node (lf 1466531) (lf 1135017065582231576) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 16912449614) (lf 4362575917) (lf 4362575917)) (lf 1826975) (lf 3457359))) (node (node (node (lf 335879) (lf 864776894858919964) (lf 335879) (lf 335879)) (node (lf 90673421238059478307651620) (lf 100066161770526) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 639588115048153100) (lf 7047028807) (lf 7047028807)) (lf 15772246187)) (node (node (lf 10134659219) (lf 864790095440904244) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 109962706092076) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 9002803822876323872788) (lf 53331750412361) (lf 53331750412361)) (lf 860217)) (node (node (lf 85835946946058649289785356) (lf 864776894657298456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 31339772813337) (lf 105565330604086) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 8560081973902582349860) (lf 778315) (lf 778315)) (lf 3309863)) (node (node (lf 6641602578041397330052) (lf 9297870667660967264284) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12684992669) (lf 1044920335097200652) (lf 12684992669) (lf 12684992669)) (lf 1990887) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 8264961085922410414108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 90170355646496) (lf 1581121) (lf 1581121)) (lf 16443580645)) (node (node (lf 112710479093893) (lf 783713201077731358) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 94569274638376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 9002803818478277361676) (lf 13758980235) (lf 13758980235)) (lf 16040943791)) (node (node (lf 117110136348821) (lf 963875879145463872) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025331) (lf 100067235512366) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262509879316) (lf 1098968476816801824) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1024065)) (node (node (lf 999903581552459926) (lf 963864884028997656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288703145) (lf 9298113881832055013440) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820749) (lf 7305739412282139934768) (lf 6241820749) (lf 6241820749)) (lf 3506487))) (node (node (node (lf 2483134469) (lf 105564055535640) (lf 2483134469) (lf 2483134469)) (node (lf 7046832169) (lf 116558702215196) (lf 7046832169) (lf 7046832169)) (node (lf 1630403) (lf 828752501791981604) (lf 1630403) (lf 1630403)) (lf 7986798631)) (node (node (lf 25840603750411) (lf 10940039198) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384971407) (lf 864783492666884136) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 1062927584633028622) (lf 130305886871693) (lf 130305886871693)) (lf 139104664576181)) (node (node (lf 84023517546408279848181766) (lf 13690830915) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 8265105211006091182126) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 1062950674377408544) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3457297)) (node (node (lf 6509830173) (lf 864791188308672536) (lf 6509830173) (lf 6509830173)) (node (lf 1548467) (lf 13690847308) (lf 1548467) (lf 1548467)) (lf 1826911) (lf 3162439))) (node (node (node (lf 2617368583) (lf 138546787147800) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 7084333437505344225310) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 1071953478740197424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 128108541542600)) (node (node (lf 5436088335) (lf 954857684640227372) (lf 5436088335) (lf 5436088335)) (node (lf 97318524526761) (lf 8264925065921484406828) (lf 97318524526761) (lf 97318524526761)) (node (lf 61028197556295) (lf 675621310113693716) (lf 61028197556295) (lf 61028197556295)) (lf 16577781943)) (node (node (lf 3825475609) (lf 1135023667417153620) (lf 3825475609) (lf 3825475609)) (node (lf 135802102669463) (lf 8265060178308352278580) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150857) (lf 1099005860212703264) (lf 14430150857) (lf 14430150857)) (lf 3408159)) (node (node (lf 55528894341157) (lf 639000) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074909) (lf 123159664394326) (lf 4094074909) (lf 4094074909)) (lf 15101321425) (lf 3424597))) (node (node (node (lf 598057) (lf 107212853329948) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 109961766567966) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047094345) (lf 675616912067182604) (lf 7047094345) (lf 7047094345)) (lf 68726792233005)) (node (node (lf 14161207443) (lf 12080930868) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 8265060173910305767468) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 9003056024455457079316) (lf 6510223437) (lf 6510223437)) (lf 1007723)) (node (node (lf 85837127663780156267462668) (lf 1008892084880637976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543159) (lf 12214452278) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 8560118002699601379364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457325)) (node (node (lf 8412526040113556504708) (lf 8264898035527627112476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 85221680873486) (lf 4362592311) (lf 4362592311)) (lf 1925315) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 105563585773596) (lf 2751782949) (lf 2751782949)) (node (lf 106115557171377) (lf 96765278027808) (lf 106115557171377) (lf 106115557171377)) (lf 15906676933)) (node (node (lf 918820095354028164) (lf 864780749256523806) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 61026049777679) (lf 95668786282536) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921869) (lf 9003074034455920082956) (lf 44535388921869) (lf 44535388921869)) (lf 111830139851395719213236274)) (node (node (lf 954862087049461892) (lf 13087801408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447589) (lf 105564793733166) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416787) (lf 1044926379994693664) (lf 16443416787) (lf 16443416787)) (lf 3350935)) (node (node (lf 2214846493) (lf 864786790262095896) (lf 2214846493) (lf 2214846493)) (node (lf 105565532897448) (lf 123158187999296) (lf 105565532897448) (lf 105565532897448)) (node (lf 6241755165) (lf 9003074054247129382960) (lf 6241755165) (lf 6241755165)) (lf 3473723))) (node (node (node (lf 4630814725) (lf 13086867480) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 9298167905236374257692) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681079912863791333380) (lf 1044925283906158628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257863)) (node (node (lf 96217938911367) (lf 1135014319085289502) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781442908838841073806) (lf 7822320299542938452008) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 6125057700878335901710) (lf 130306155323533) (lf 130306155323533)) (lf 139104664330421)) (node (node (lf 118208171532423) (lf 116553870327875) (lf 118208171532423) (lf 118208171532423)) (node (lf 30239992635415) (lf 138550143057966) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248573974) (lf 1044942872669356064) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3375385)) (node (node (lf 53330676293657) (lf 105558351282200) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564843) (lf 9298113888429124780108) (lf 1564843) (lf 1564843)) (lf 6376054863) (lf 3342663))) (node (node (node (lf 10134610055) (lf 878288799225069596) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 9297942726354516951070) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 891820488761327684) (lf 963880284776317062) (lf 963880284776317062)) (lf 128108541313192)) (node (node (lf 3288604685) (lf 1135001675037114412) (lf 3288604685) (lf 3288604685)) (node (lf 864788446912544936) (lf 8264952087519248678956) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 100948774286038799349235726) (lf 792714901499150356) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7986913385)) (node (node (lf 253979) (lf 15033172035) (lf 253979) (lf 253979)) (node (lf 135801968320663) (lf 1135006070466002996) (lf 135801968320663) (lf 135801968320663)) (node (lf 14363033800) (lf 6789149506826970382372) (lf 14363033800) (lf 14363033800)) (lf 3522847)) (node (node (lf 99517413531813) (lf 1135030259721961496) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107741) (lf 96767426125872) (lf 8389107741) (lf 8389107741)) (lf 827427) (lf 3424599))) (node (node (node (lf 13624254603) (lf 963859940924637212) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 9298077834343338311710) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399367) (lf 792710503452639244) (lf 14027399367) (lf 14027399367)) (lf 139104127590605)) (node (node (lf 29139004465171) (lf 864791194952532022) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579221) (lf 1135001672419491884) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 1044917583901622294) (lf 1728595) (lf 1728595)) (lf 139104597410012)) (node (node (lf 990895282651873428) (lf 864777994168942616) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35737953542185) (lf 9298167919530025418806) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 8707800041680603316260) (lf 1810587) (lf 1810587)) (lf 3457327)) (node (node (lf 88858040197222780681601030) (lf 7895981168451274506268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 792711607997562894) (lf 4228309023) (lf 4228309023)) (lf 8929278100447367282850) (lf 3178857)))) (node (node (node (node (lf 1335443) (lf 86865915133976) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 7896125283639350624284) (lf 3825541159) (lf 3825541159)) (node (lf 106115624304816) (lf 108856349032475) (lf 106115624304816) (lf 106115624304816)) (lf 15369543845)) (node (node (lf 918828892453707908) (lf 918821190502998046) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 91277957943850287122169870) (lf 98967321215016) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 6493929531958414721038) (lf 59928551661581) (lf 59928551661581)) (lf 16577880243)) (node (node (lf 17044108140563) (lf 109964249645128) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025301) (lf 8265060175009817395246) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832803989) (lf 882802288551657504) (lf 14832803989) (lf 14832803989)) (lf 3547567)) (node (node (lf 53328528793625) (lf 819754091852234776) (lf 53328528793625) (lf 53328528793625)) (node (lf 499755) (lf 112163608428616) (lf 499755) (lf 499755)) (node (lf 16980386013) (lf 8560226106682844512324) (lf 16980386013) (lf 16980386013)) (lf 3440961))) (node (node (node (lf 11074183301) (lf 117660831105048) (lf 11074183301) (lf 11074183301)) (node (lf 828759099802173604) (lf 756691604051656734) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7822338331541218279556) (lf 891803996086911014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015)) (node (node (lf 95668115988618) (lf 864783498371137576) (lf 95668115988618) (lf 95668115988618)) (node (lf 1450033) (lf 11274928168) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 6494001589552452780046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135041812513849524)) (node (node (lf 963870386419851410) (lf 123151745400899) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 93696104703966975552176150) (lf 864790089736650804) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577716439) (lf 1044943972181000224) (lf 16577716439) (lf 16577716439)) (lf 3522841)) (node (node (lf 417827) (lf 1135012667535654936) (lf 417827) (lf 417827)) (node (lf 1400987) (lf 14227767374) (lf 1400987) (lf 1400987)) (lf 1843423) (lf 3490125))) (node (node (node (lf 13355901063) (lf 783715955829489692) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416805) (lf 9297969747952281223198) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 1071965573368102982) (lf 1646665) (lf 1646665)) (lf 15906726091)) (node (node (lf 10035389090458612383756) (lf 107214061289518) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 105564995944616) (lf 100067101294636) (lf 105564995944616) (lf 105564995944616)) (node (lf 100949364644899552838074382) (lf 1098959680723746836) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7986815033)) (node (node (lf 1269907) (lf 16913031292) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 123157382692916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 6789194542823244169252) (lf 761939) (lf 761939)) (lf 3326245)) (node (node (lf 125906229469349) (lf 7084261378811794538524) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980123837) (lf 792718755963994124) (lf 16980123837) (lf 16980123837)) (lf 1990885) (lf 3359067))) (node (node (node (lf 1155085) (lf 10940022812) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 116558836432926) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 936825693675978764) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413930598604)) (node (node (lf 46731190509573) (lf 12215148598) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864357) (lf 9298167914032467279916) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 747687700647411744) (lf 16309199059) (lf 16309199059)) (lf 1139544861982818492)) (node (node (lf 86440483642843358226989070) (lf 10603446296) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 3825639449) (lf 8265060184905422045248) (lf 3825639449) (lf 3825639449)) (node (lf 1728667) (lf 6789194543922755797030) (lf 1728667) (lf 1728667)) (lf 3391797)) (node (node (lf 100617059377319) (lf 95667980976156) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575583) (lf 936833944174329870) (lf 12953575583) (lf 12953575583)) (lf 7047258181) (lf 3285391))))) (node (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 8264952078723155656732) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819226783) (lf 882790749048438804) (lf 12819226783) (lf 12819226783)) (lf 7852564517)) (node (node (lf 95118293049483) (lf 1135014318951071772) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 6420241649148895789096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181295691) (lf 6493992581253686394892) (lf 7181295691) (lf 7181295691)) (lf 1957999)) (node (node (lf 117108525670547) (lf 105564055650368) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 7084369475098456277038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 936838887815544864) (lf 64327135043605) (lf 64327135043605)) (lf 15973728446)) (node (node (lf 105014031999119) (lf 11274616856) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288719541) (lf 1135012667535769664) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 8560118003799113007142) (lf 6510321741) (lf 6510321741)) (lf 3408183))) (node (node (node (lf 172037) (lf 98960543219736) (lf 172037) (lf 172037)) (node (lf 57728185999397) (lf 10469621788) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 134150821412896) (lf 614467) (lf 614467)) (lf 7047274535)) (node (node (lf 3154370575) (lf 963877533244899358) (lf 3154370575) (lf 3154370575)) (node (lf 131403519221927) (lf 8264961092519480180776) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323595) (lf 891790796242812942) (lf 130306155323595) (lf 130306155323595)) (lf 7852433461)) (node (node (lf 47832447049751) (lf 954875276826345539) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 11677581358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1098975073886666784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 35736342732825) (lf 1008905279020367896) (lf 35736342732825) (lf 35736342732825)) (node (lf 417835) (lf 117661166649416) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 9003056057440805912656) (lf 16980353229) (lf 16980353229)) (lf 3195205))) (node (node (node (lf 188423) (lf 548888) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 7527046288075924013086) (lf 1400875) (lf 1400875)) (node (lf 56630687948871) (lf 891809493645049904) (lf 56630687948871) (lf 56630687948871)) (lf 7047028777)) (node (node (lf 270351) (lf 783720904101576748) (lf 270351) (lf 270351)) (node (lf 3288703017) (lf 123156577386536) (lf 3288703017) (lf 3288703017)) (node (lf 61028331806791) (lf 8560226076996030562318) (lf 61028331806791) (lf 61028331806791)) (lf 16577880279)) (node (node (lf 3825410071) (lf 963886874261880899) (lf 3825410071) (lf 3825410071)) (node (lf 135802505339063) (lf 7822320306140008218676) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 1062963868517138464) (lf 135804116164759) (lf 135804116164759)) (lf 3490077)) (node (node (lf 1351717) (lf 1008918473160097816) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 117661971955796) (lf 4362575901) (lf 4362575901)) (lf 1843297) (lf 3539279))) (node (node (node (lf 204805) (lf 878307490923020316) (lf 204805) (lf 204805)) (node (lf 90673421238059478307651596) (lf 864777995108745246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874309) (lf 666609712812425228) (lf 57729796874309) (lf 57729796874309)) (lf 1071986469458493610)) (node (node (lf 12013707411) (lf 918833290969448500) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 9298059827641410191404) (lf 12148170899) (lf 12148170899)) (node (lf 5436465225) (lf 9002839851673342902292) (lf 5436465225) (lf 5436465225)) (lf 1693418338862825528)) (node (node (lf 85837127537679366701088780) (lf 900805692213133336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 3825655861) (lf 109963377180726) (lf 3825655861) (lf 3825655861)) (node (lf 1007711) (lf 9002803831672416895012) (lf 1007711) (lf 1007711)) (lf 3326247)) (node (node (lf 8412526040113757855906) (lf 6641584557038233780252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091053) (lf 698139315632504846) (lf 16980091053) (lf 16980091053)) (lf 1892547) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 100066027552796) (lf 1384489) (lf 1384489)) (node (lf 4362575921) (lf 91269867290656) (lf 4362575921) (lf 4362575921)) (lf 15638241477)) (node (node (lf 112711552835717) (lf 810737553727979550) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 7084333443002902364200) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 8707691942095406694412) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16040911023)) (node (node (lf 810733704834072708) (lf 1008911880586788928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 7527136368864564609070) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308434414017740820) (lf 792724797103849504) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 794689)) (node (node (lf 999903581552459918) (lf 1008900880973791256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845495992488) (lf 8265105220901695832128) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369941) (lf 7674674293757002055728) (lf 8389369941) (lf 8389369941)) (lf 3522871))) (node (node (node (lf 4630618117) (lf 105557613084696) (lf 4630618117) (lf 4630618117)) (node (lf 7046897705) (lf 9298113862040845713436) (lf 7046897705) (lf 7046897705)) (node (lf 1663171) (lf 882795697320525860) (lf 1663171) (lf 1663171)) (lf 6912794663)) (node (node (lf 25840603750407) (lf 10603749406) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384938639) (lf 8265006128515753967656) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 1071934784021987342) (lf 121510062301381) (lf 121510062301381)) (lf 134706483601589)) (node (node (lf 100615985488019) (lf 13691805772) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772796967) (lf 117659421818926) (lf 31339772796967) (lf 31339772796967)) (node (lf 12617996332616565440534) (lf 1098979471933243424) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3358995)) (node (node (lf 53330676293661) (lf 1008906378532012056) (lf 53330676293661) (lf 53330676293661)) (node (lf 1548459) (lf 1135019264605536332) (lf 1548459) (lf 1548459)) (lf 6510338135) (lf 3211591))) (node (node (node (lf 4764852231) (lf 138551552344088) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 7895990176750040891422) (lf 15772000427) (lf 15772000427)) (node (lf 127008023060679) (lf 1098975076504469552) (lf 127008023060679) (lf 127008023060679)) (lf 128108541542568)) (node (node (lf 270349) (lf 11544059948) (lf 270349) (lf 270349)) (node (lf 106114751783085) (lf 95669054717996) (lf 106114751783085) (lf 106114751783085)) (node (lf 61029271330887) (lf 6789077440436839301140) (lf 61029271330887) (lf 61029271330887)) (lf 16577650871)) (node (node (lf 10330428900450345598996) (lf 14362001475) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135801968418983) (lf 112162266251316) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101255881) (lf 1099008059235991584) (lf 15101255881) (lf 15101255881)) (lf 3440927)) (node (node (lf 88255274378863047984037892) (lf 14227767320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107765) (lf 138552827412566) (lf 8389107765) (lf 8389107765)) (lf 15101305041) (lf 3539285))) (node (node (node (lf 9740205152083657146372) (lf 954852741669879836) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 130304007577771) (lf 9298059819944828796958) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 8707538819708075819020) (lf 114912455614661) (lf 114912455614661)) (lf 139104127639757)) (node (node (lf 14161436819) (lf 12080144436) (lf 14161436819) (lf 14161436819)) (node (lf 8929043885775664726162) (lf 112161729380396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 9076843000750429503508) (lf 123709085556937) (lf 123709085556937)) (lf 2072701)) (node (node (lf 103914386137229) (lf 10469212184) (lf 103914386137229) (lf 103914386137229)) (node (lf 31339772715033) (lf 116560447045686) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827037) (lf 7674728330355460833316) (lf 1827037) (lf 1827037)) (lf 3506477)) (node (node (lf 1368103) (lf 92369446043676) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 738675560569667598) (lf 4362592303) (lf 4362592303)) (lf 1925283) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 89620666875928) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 7822320292945868685340) (lf 57727112241189) (lf 57727112241189)) (node (lf 869299194305118384) (lf 101165472088096) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906676901)) (node (node (lf 918828891447050372) (lf 864777994370547742) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91276186993368266130636814) (lf 6715425583125804515368) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 42336231399437) (lf 666610812324053006) (lf 42336231399437) (lf 42336231399437)) (lf 16577896691)) (node (node (lf 7822230220957683957892) (lf 1135012670153392192) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 9298023799943902789678) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916693) (lf 1062940778772611104) (lf 14295916693) (lf 14295916693)) (lf 3449251)) (node (node (lf 53328528793629) (lf 95662746484760) (lf 53328528793629) (lf 53328528793629)) (node (lf 105565532881064) (lf 9298167925027583557696) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389369885) (lf 8560226100085774745656) (lf 8389369885) (lf 8389369885)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 116559171977240) (lf 10000375941) (lf 10000375941)) (node (lf 101716705222821) (lf 138548935098396) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115941660810297348) (lf 1071946881670430756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257831)) (node (node (lf 783713206178758790) (lf 774711505823563816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959783715651726) (lf 8265060171711282511912) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 6493992582353198022670) (lf 130305886822541) (lf 130305886822541)) (lf 134705544077493)) (node (node (lf 118209782210711) (lf 116561319460942) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 7084369478396991160372) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 1062957271447273504) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3408153)) (node (node (lf 6510092321) (lf 963875879145439256) (lf 6510092321) (lf 6510092321)) (node (lf 1564827) (lf 117661435084876) (lf 1564827) (lf 1564827)) (lf 6376054815) (lf 3375437))) (node (node (node (lf 11208351879) (lf 756694358065217564) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 7822230222052832739358) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 936856485035114564) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 128108407095464)) (node (node (lf 401441) (lf 810743601377476654) (lf 401441) (lf 401441)) (node (lf 97318457409704) (lf 98967589650476) (lf 97318457409704) (lf 97318457409704)) (node (lf 100949364581849158054887438) (lf 828743699054985236) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 7986913337)) (node (node (lf 221203) (lf 15033983072) (lf 221203) (lf 221203)) (node (lf 7010591510958326464662) (lf 116560312827956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034138824) (lf 7674593222366639472676) (lf 15034138824) (lf 15034138824)) (lf 3178789)) (node (node (lf 95119098552453) (lf 16912449560) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559221) (lf 698136016963354636) (lf 12953559221) (lf 12953559221)) (lf 106994141370981130044981282) (lf 3473751))) (node (node (node (lf 11476787339) (lf 963856087936163868) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 963857187447881758) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 828739301008474124) (lf 128107132035271) (lf 128107132035271)) (lf 139104127590573)) (node (node (lf 29139004497941) (lf 864791188510081078) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 116559775957036) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 1098960780235374614) (lf 5839167571) (lf 5839167571)) (lf 139104597409980)) (node (node (lf 990895282651873420) (lf 918821190502694936) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953542169) (lf 138550679928886) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 8781587017975575740452) (lf 1827019) (lf 1827019)) (lf 3506479)) (node (node (lf 88859811084653856798556166) (lf 8264916049926136627228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228243487) (lf 828747553117241358) (lf 4228243487) (lf 4228243487)) (lf 1876069) (lf 3211625)))) (node (node (node (node (lf 1597587) (lf 107212987154456) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 8265060165114212745244) (lf 7046766631) (lf 7046766631)) (node (lf 106115624272048) (lf 108862053597216) (lf 106115624272048) (lf 106115624272048)) (lf 1892455)) (node (node (lf 1171471) (lf 89620801503262) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 9297969753449839362088) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947140) (lf 6789077437138304417806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1108019665060905138)) (node (node (lf 30238650343447) (lf 13423108168) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 112161863598126) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 891809487940616224) (lf 16443416773) (lf 16443416773)) (lf 3383707)) (node (node (lf 4362346527) (lf 864790088797028376) (lf 4362346527) (lf 4362346527)) (node (lf 1007677) (lf 954873077803106376) (lf 1007677) (lf 1007677)) (node (lf 15101304989) (lf 9003056050843736145988) (lf 15101304989) (lf 15101304989)) (lf 3473729))) (node (node (node (lf 13221666949) (lf 123156241842200) (lf 13221666949) (lf 13221666949)) (node (lf 1044931881915957412) (lf 7895963155152276619294) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8412634141899923931268) (lf 936839992360697894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781959)) (node (node (lf 95668115988614) (lf 918826693899681832) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737416622125) (lf 8265096200508301541416) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707800064226900869260) (lf 8560036925811680657422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1103514964915290292)) (node (node (lf 963870385950048390) (lf 1335374) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 8265006135112823734324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967038103) (lf 1062958370958917664) (lf 14967038103) (lf 14967038103)) (lf 3375389)) (node (node (lf 1351843) (lf 954873077803057176) (lf 1351843) (lf 1351843)) (node (lf 855787295240175770) (lf 14362001486) (lf 855787295240175770) (lf 855787295240175770)) (lf 15101321375) (lf 3539277))) (node (node (node (lf 13356032135) (lf 810737553593761820) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 7084369466302363254814) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 1044949473161969744) (lf 57729259987013) (lf 57729259987013)) (lf 15906726059)) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 8265006130714777223212) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 6493992585651732906004) (lf 1712209) (lf 1712209)) (lf 958569)) (node (node (lf 1269899) (lf 711654505045000216) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 138550545711156) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 7231916400593078714404) (lf 761931) (lf 761931)) (lf 3162407)) (node (node (lf 99517413499013) (lf 7526983236581629083676) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 882790748511567884) (lf 12685058221) (lf 12685058221)) (lf 1876163) (lf 3391835))) (node (node (node (lf 3020136461) (lf 10469531676) (lf 3020136461) (lf 3020136461)) (node (lf 130304812884133) (lf 9298113863140357341214) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012101) (lf 1044912086343483404) (lf 15638012101) (lf 15638012101)) (lf 1135037413930598572)) (node (node (lf 46732801187861) (lf 12214362166) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 138550008840236) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 792723697592205344) (lf 16309215443) (lf 16309215443)) (lf 16577847519)) (node (node (lf 86441664234464075638292494) (lf 810740295393411096) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 35737953443865) (lf 112163071557696) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 7674638259462424887334) (lf 1663131) (lf 1663131)) (lf 3424565)) (node (node (lf 127005338443943) (lf 7084360458003596869660) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581247) (lf 1044920335231418382) (lf 1581247) (lf 1581247)) (lf 7047258149) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p25048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b62789c005002a186428f844084f31484088426d84f209b41df4f118dbe35e2787c6d91af53c3628d852302e93c2e36886391ce53c263f287648a7f001400785f91aea17f413d8d6f096e025a29dc53f0a761602783cd230fe90aa6683802719c203940158d6f08563bf40118c3301ae031c6b18cb900e200840e281c31e0a0efc0c382a91d853c1613c816f1da938ae02f8e2a9e0701bc780c1451a0d3bfe19b8eec9dfb00a40128c888253109422681291dd21ec277dc62b0a56113277cc06f1def1f943924ef58c1a194a776c1bb1dd93bce2a184589de306ec10e81f71ddf3a540374eed8c4e01440fc4eeb885a114a774c7fd0e650cae02c8456864f0cac1d683268fb3017c3ec4ee78a82114a772c56f02831014382413d8282004409e4ee39dc634241128d2a9dc708a41178d009dc306fc01c81e49dbf0dec1b1837513591b061c28381133d1af636085dd0d791a1600b80891b911a0e34285db0d053b76277859b09891db6400876c9db7273427189c89db31d7c3d681f701563a6a76bc24905393b5603880929da71a5c35d418f87620eac2df818e9da30d1c1a183be9d9b3b34767c9bb033e25f2766c199036229aa765c40106ad3b26072813a9d8f0ff420d4a1f8106287a6c4c6250c4e3622762c07101753b0e03880b69d8301c404b4ebf87fa10726edc15b1bb6160275ecebd13a606844be4ebd833206cc541420d8c820832733ce67034a25bc0ca897c9ce30fec7384ebb81760934038828a9d730b4c75bc3d91d6b0ffc20e4e8b9cc23a2a759c2d308391e2640487889d633ac44bd81b7034225d24bdceb112f6067c4dc4eb1833206cc0d88a689d5f0a14146824d012905de0ac81769d5b06dc0d981ad12c93aae75581b1033e06ac4af4eab9d5625940ca89749d5706640d289dc9d5301c404a4ea782be056404a44fd89fa1a7a752c07101713a8e0e1824d00413a866da810e86670ccc0fc4e9f87f6105a74ec0130be93a6e317844b884a112a74cc2e5077d3a5e0e0863d0be93a566df87209d2719240fb8e919b7e1fd2747c011002e02e2746c24b05611f3640487cc9d1728cc0ca8a82900f18c432747178e2e201a635c423086900b6016803518d5348e40587ac8447348c1118d1504223422111c223043633f2691ccff1a46085c6874e898aea15fc25e41cf8372073a743c1ab034a26ea667c149028a05346674467884617f423384349d0b1a4412583be9d071ad437c4e818816063204ec5c508161c1a04cc099000e027273fc4ed0342037273ec5c10d9e1c1273dc15507ea047c0c04e7982aa0fdc05881829cef1ac435585f4831b056c0c64e7587fe16f4382863907ba167437d865b023139ce2de8e6e9ce3092c16782b69cdf0ffc3834e6d8b6e05540cc812102fe39ae2988e698faa1d3a733c96f0332278a732c1b3035a25ba731ca33034a274a730c1b3035a06844af44218b4e1bea08cc6f90df61a5c30985f48227044c0048118883f10841d5841e887b00fc21e4e5f8cc2123a22dc05d08b537d61678df48e73202439c445b885a152431f845a9cbb10243844e5b8bfe073a3aec42d0eb9396620287029caf148c2a94e558a821162729c1c10c6e08cc1044e518d2e0d343684e4f85da0efa17fc2ff1af1393600b813a9c97039409f4e49885606fc02080209c8f11cc71e4e4598021602721c7590fed1ea63f287a88eb320343ac4e418d2e1b4271fc36112fd38f631a8e368ebb150c23a84588e2b1c543ae4e3b8102020c4fc4e39885a115271bc42d08ad38d631d8e338c860aca715c42d1c5538c67008bf28e9716cc2dc8af08217042c3a54e2f8e321d42716c20d0c7a19043844e2b8c86115a714c6410415389e0e0820c8e8f167c3a347c18f82042e40a87e6820f042c08380209c4b1a743684e2384960ada710c42d08b5387e216864308b538360ac8e0c9c3b0f6c20e4e1b8b3613bc25e4e1987ba1072705c1591c15385e40a87c09c2b1a5c35c47838b3612f238ec71d0f05384e2ce8e1187c61bea707c80d0f4d1f66321820a8fa320543e847c58e821fa238cc7190f891dae407876a8fab1c5c3ea478d8fb21fbc3c64dff82b237fa706c5a91c170f6c0bb4e0985a21062703c7a90fca1d6a702c3d91bd936c62d48db09c071dfc40487429bff16ac6ff4e0182b6057c05c4dff87d205da6fec65b0cfd20463bf8809102137ee25385809bf3092c15946578c66193232ac6550bb2195a6fbc71b102537d61ec84169be70ee415d4df1811a05da6f7c1c3038a0efa6f6c24b051137ae3af880b0f4937a61648ae49bcf0f9c33d86fc9b8b0fb46e24de5813e378e38c872d01b937863cd8741901e1d026efc3911a3537760ea83df0505376e076818c8efb203c3be4dd9885e10c42c04dd785c20c1a6eac4f70a19374e27b85309ba3023c0ef828a9b9f0b946e6c24b07be0efa6e5c1530b2e05a238fc71f0fa214c26e4c17702e60f8408a4b0987de0fb45844dc7853a0e9c19d4dc585c20cea6e1c60d0c9937063ab8dbf90161d7a05fc0a7194502f605e800f017d1e8638e87a08eeb20043ba4771902a1dc26dec0e5004136ee0ad818e9b731e646dbc8150e951d4e3f787529b6b0e346d9c3d7082d36c60ac80910e8f0f940bb471b8e361d1a6d7c15300fe05ac6d6c0dd0e82203c395417582b205d26d5c48b0975) (q (ReplayFast.packedGroup 6 0xe4c1ca86d10616104c2f5826d077e0a8412a43478026003c1a383431d8a0efc1508255017a198c04e4ec39866391c7628ed51d8216a40ba841507c20e5a74acd07066208ec06b8d629c8f18cc36885dd0c9d35d614787ff82f602f2198cd711ad6010c198805b00aa355c65c8f231e3e18bc10e84251de201bc14782950e4e1c946bb87970fca18c43da8765089a0ccc79485291af60cb434885eb0da10cc67918d6b008633ec198875f8baa355a198c1470661194e76c8f2481430284001462d8c521344225462b80aa1a22300c5eb0d210cc610e806f1d2a0cc22eac0570d110cc61988f288ba707043ec4457885611021a9c5db0d21061e7618cb880cb0ebc15840639ae61ffc79a80650ffe0d4c0c38d6b00d2194c6ab868b1af6018c22b862d1ec10d4e1a987ff0c6a01942fb85d3041e18aa2e9c4570baa174c3298d57009201bc39287e50eca07dc79f8d750c02391a329c6350bee08d4315c4790ca50d4e6b58d0700ca1ffc1a98457018e035c65c8d630ebe18ac0378d570e4a1f943b28f2b066633ec7778d7a86a708741158d5706a6358a777c4570c6a10b42ea85d30a9211642398d6f0c0a35e434b86d1065a0d546ab80491dde07e21a9c6350bee0d4a795c5d50ba60cc40fc4e55885600ec72a47ff8ffe01942fb8f1f1ad6341c06781450292322467d8ce101ca3b6401b8693022a35bc18e8f589db314842918f591add394e2a2834d0279393618e85230d7d1ffe0328e4d1ebe358c3ff8d571a0e031c0678cb9191208746b5820f1ae2012c6198ed91af63d7467d8e530c623d8c1ca84130e053c5e1868f0385420efa729c20f0bee3d4c7294ed9841e17dc3198f511ca7194c6ba847f0c0235ba726cd711ec23c8c7264317862e0c2c1df4e4d809601942e9806f1c9a1c9c6ab87971ca61ed478b4e4d809601bc390880b1db232e479580710cb11d7e02480451c9a355a199c1bb0665061e0a38f3480cb19640c3820f00ca18d43af4ec586860d1c1364065830e3c0c6ab82191ac608746b5806900ca083c68380c719723d046bd8c331eca0e541c9841508263b1415083bf061a3d227b2cd711af63d7467d8c331ec70d041a2826d1d8a0a841df841505b93d76317842503760cdc2958efb0f661ec43f287fd0eca1ccc0fd812d051e05ec7614f418c6608646b1821d1ad6083c6198f631e8210542098ec505560a841df869d1eba1b427b1c07118660d0c1a3826d05ba10541df82a101753d16070812a9e83083c10e8d6b072a0e5c17282191ac630cc1a3826d05b93c0e0c3820f038218dc1048f5f0fe2358a3afc4790d163bd47a24187830e01240228d57197218ac7b046599912033c683462d8c5a06ec31a833703f21d7c405872100de051c6b5847904763bd47a44187830e35c422b86591af61ffc6ab8f031e6b3c7467d4f038c5a06ec19b81f90ebe202c3908f029e3b18d42168f1c88af18d4216802b08ad3c7623c8ef29c9b32e4315c2a51ca50aa62f385e90041061e02586591af61ffc6ab8f0919f60aa432c8d7b00961ffc6ab8f0919f606ec3158c331ebe358c68380c7019e32e464480711e5601bc0a681491ad6338401b8f0501ca061c78e87b2830f10942268e4d0a52061c05d813f05420d041df4f2b83761c9478ec7e50eca07dc78cc28f01753936212844d0a52393405c4f09884a0cdc77d8f291e121eca3ffcf611ca61fc615286899972031c68346598ffe3d8431986590c16193c11d8d6b06a6355c02486891e46012478c46898e461c9c392880d0f2e1f943f887b50eca1a2474d4e55896e10fa32cc7ff0cb2355c0248d751e4639540378d07029a05240a28d6b19c233ec7a08f349e333c7c0374e558e4a3c643f2832d1e39196632c87ff9ae21a2e216863308f2395232cc1c11aea18cc0258f630412082c1a583551ad633ec0a386591e4601ba32cc28f00961c9c3cb87b50ffe3c5c6b180c919720abc6bb86590c521a2a78bcf171e5635dc314844a9ec708cc7b0cd631ebf035c6834f5d8b821c1a7adc2a104de01dc12a4f598c0a35e27abc699077d0d4e119864e869f0d3c1a983be9eab15dc2e84f538c16083c3274f518c16083c7a7c6330c9d3d360e0820a9c8f391c6b74f4b8c6a11cc30786529e931b4c6bc4f478a4a0c7435f4f459af21b4c6bd4f4399c205246834f41869a3c0467d4f3f851e18d4305864f0476358c1498f211aed3cf60dd8049066718b41994f3b8cb61a0279cc34b04153cde211802b086d3c8632d86909e3b1d9479446898c5e06ec0fb828f084a1a22349c42b1e411a263198f1d0bd61a4c2eb86890d2235da79ac5451c953cce3a0874c9e63094c1df44579ade11cc22b4f2f837618b419b81f89e5b18d4216847908ad3cae78b82a51aee134465c4f21807e3c82794c1bb0c5e07e2793c6e11af13c962828521086e35ba791c0230056009c6708d6f0a4210ac3078f2188fe110278fc14d1a0d3c663198f189e3b10940dd862f03f2113419685290da13c6631781bb084a1c8c3938725101a1e5c3f287f10f6a1d9422681f70a520a3c78c4f1b8f663c240fb4f198da217ac34986910bae19646bb4f17854e394a6c4cd071b12031c2328cb900b235c26c4cd070086031c65c805700b201546ab8d89043e3c5c40587f50c913c5e0dd875f03ee0a3c05e8f15881617140c64ed98376) (ReplayFast.packedGroup 6 0x79e0df81e683d306fc0f4420583820812221c42b08851166216845885df071417744558862140a0f2c1bf03c9062e0ad818a8323056c0c8418982b6062221fc42b087d028602d80a0820718fc08141878386061a229c4051cf90a362d38de6850f12cc21f421b850e0ebc146412b843604aa220c63b1c6d10d630a8e5486ab10046e742a785e20452105c7970ecd04b60178083086904ae0dd82931d2504a6748864881c318e432d85f4814307041aa8e2880c73c1c324404380c6010c107822f1ad6028402587911ae102860318043041e087c6ab80a11ebe358c0e0805f0c861fc410440a180c6010c10f8d57038208bc6b5820f1ebe358c0708f010252018c0218d710c4a109423280a10a5211343d887fd0e66087c6ab820f1ebe358c344852903820a94102832d0ffe04b2094c0630086087c3af40e199f60d2402d80e0814302847af8d6300c6010c10f8d57041e016c0e0822f1ad60d24070c7f10409037e0e0834b0c82081a050c0630086087c6ab85d519f63c040318043045e35ac0508ce11ae21094232820f043e355c0fc8d7b1df61ec43fe87330a5607043228c33107a27042418521007e038410482050bb20cb4221812b01be008408885a90d0903866b880630086087c6ab8f5f1ac60a941538cb91aee13444e540a180c6010c10f8d570baa050c070802700c635c42328625084a010c10f8d57038208bc6b5820f1ebe358c0fc8d7b1df614ac3d787b1025220343fe87110e6604ac196820b040a18f41528d771972134449c80a083f307042a4404380c6000422e846b08ca35bc6b8842b03f2010c02480471aae33ec3218ef283f3018c000846b1ade10ac2328d7108ba07e4290803f0882176430c8d7908a6150432c41f980c600042358d6f08ca35c422e81f90a8610ac68341f999c214fc031800108ca35c422e8f5f1ac633ec070814308aa14a42a08d7b03f204ac39987fd0ec63bb47158d5688ab018c000846b1ade117422a8f131af217ec6c4445580c600042328d7108ba11ac6b7842b08a91b5631f8ee68a7f35ac000845d00c611ac6b784650a7e35c2311c7e90ba7203c3e5453f8856018c37186dd1af235ec78985410c7e116228bcde10821141e02f8e1e83f30cb419b8d570462174a000c06303f2322400041f980023d7c6b18d7303f201243c882311aad07e60318f0f03f2000436a8cfb00ba35cc31f834d154614fa0fcc0010daa33ec02e80630e461c94311880d0fca355c3d387650376189c0fc832d1c963384013851700ba392c67080630c7e040c72084711af235bc2fd8507086f108c21b46d58f5a35ec6b9872700c61b546bc8f0100de14fc01385e50bb2393467047ad8e4e000431f8f010a7d1c9e00080630e4e1c943cb87e50ff61d943118d570c4e3bfc7768d7b065a18fc7208d790bf61922311c7270f2e1fec6b98001085a3d7c6b180630382017c321823108b21f64238834b1ade35ec2fe86230c9114fe000842d1ebe358c031806f00563bf46b784710a7e11621a3c1bb03f10006031834700021514787400180c63c3c67d8d71009635cc0318625084a0d1c294844d0f661f943b28abb1aae06ec0fb8f010001061e32f8f5a80030a3c0318625084a012c22687ad10161c8403780011dfa04a46ba817b014e061a55dcf5f1ac60704118834b0c821754105462b87c60efa1a3c5171ae618ac1a683471ae602747294aa39c963d0a51ec1bb0c5a0a5478d462b9ebe358c6b88d73147a355c67d8f0119f62a8c6b9804b00c601bc01580270c5635ba551c1bb0096018c31287250fca1d9477681f7065a0d1c1478d77052a32e404e80bc868f018c31c8346947b33ec6b88c33038208c41a586410416081c2048057054e32e46bb84d115762a8c09381891479083602d81c106aa08326bacf5f1ac6018c29fc53f1b1135ce03186e51ad5341e02e84548f2301243c881c11aad32262a08f0e8f2301240238d5719f60d243ec473180b23882349c5fd0c42192232cc6d51af5194e1eb841c8c57338478886970c323d1a2a4c6411e71145e6bd86d900c50d1e7208f108667017478e43318a2e160217fc0591d49040e216805d0a921162031c1030662040c031845d1c7a35ca081c2ff020635c403184611ade11747898d790dc235aa081c10305ff3d846b9806308ba08ec32a41039ae2018c6b984611ade08cc08186888467183c1a341039ae208cc6ab8d7300c611846b7860f1ad60874791805308ba33840a5862b0bd218cc6bd83330ec220343988659085600ec03884410042141428f80df05fe040a315cd711ae6018c2308d6f0c1e1174326453d8b7a1742119cd730c6e35ac031845d1ec208cc77a8f26868f14843494101902a1e441d4406380c60404198c0590d1104066b9810100c507ee2f1864e820318ac67d8f010baa018467d8d711aae18bc0dd8425008604046bd852b1df60cdc3d987b10fca1ff43b2873303f635d409641019a0e035c6b180cf19123a5479185d500c233ec6b88d570c5e0cc42128043000a004461983470a5214f422687af0f6620343f287a70eca04046708f050ca604541858ec3072a104c1df818d054202f2761c1bb065a3b141c381fb051e0b52080c425089a1ec43fe87330f5e203439880e1025204ac0ca832d02020bc41c943478c660cc40028c331d863c141a38013001e))) (q (q (ReplayFast.packedGroup 6 0x3dde30584810c993dd60ad8ee71825110623a84409ee738045f34f71983e117c6114f6d9c022ffa61ecbfb1eda30f27b7c15f02b63db615780c0981305740ad814b028630b4604834902713d1602381431e893dae31b82089ed315e47b3c3b70e0d3d960af815b01811ff63fe81b89ec704840bf4e838b460f8c74141e78636079a7b0c08502d53d7e2708587010a05ac6bd8f488f3b1e243ce4f5d8cc216027adc1c303820ac27acc58b1c153d4e6ff80371e2504d6098813500413c9e18f8f269ea310ac21784ba9e93161c7614f478d5a1acc2fa4f438806170c09b818c9e8317942ec86be9e7f162c0d68f389e771c643eb4f3987a201fc0b54f35835a218a6cecd9d08c23682795c5390b013c4e2d58f129e4b0f1415f8f249e5316ac1f486f89db316ac76c4f278c3607b2249c5690926142a15cc5c10e090ad615c83b505693c9612482669e4713dc3444f1f8b3e174278ec4050da13c6e20487069e33167429e4f1387d205d2788c3e91bfe12d42104f0f8e1a2eaa784c6a50d4e2e92103c641040d3c1e1ee8eb49e0b19a4780c3dd0df53bfe2e08e6e9dfb185c0f44c338c2630cc3404efb81d21a6c22a4ef587ae106a773c9c3033229b26fbc75305391dde30b81e68ea71d4c3bb416d9dce37dc0b64ef385c20d9c1824ef187b6106a777c3ff08353bb630d86170df93bae168841c9dcf19b42c986f29db30fa437d4e9b8ed61df474d4ec587420c1a761c48509453a6e13383a7060d3a563098f3a9d270e2c20b4e9185a6107a72dc59d07ce16f420286fb0e0a1c1c3388e5a9cff07541904e7d8b6e049c3628dd2830b0fd42db81270d8a061419d8e798f121d3a73ac63d040d397e2cf81749cb718e408c4e55842a3602729c73b0f9d393614482830c2e07aa71ec3ff07b2107471ccdff0b5609ec37d4e2f83aa0c8a6e7c3d9059e373a19cc1f1067138b624284d89aef17746bb4e298d461a945a3478b8eea1e2a70fce2f09b1382e07b8168902320441834df58aca128a300c3ff0b7a1c1478586390c0137c608681749bcf19b451b4de18f9a14226e7c3fb0839145628a85809b93111429a4dc58b3e1e526dec123067536ce17081009b5f35ec2504d8981fe05b26bdc7270e8935e630d81e69aef17ac33e4d7587f20e1c6d941e5807a07926b9c1fd056135c630881e69adf167c7054d6b8b3e05da02ec05d1c71358e04180a70582060c73f87250ea1355e02a8dbc8c5f18bc0fb462b8d7e1ae4172862a9a0f039c17747e580ae1f9267dc7730539338620585c50e0932e62de87049913016422046dd89b21c6436e477b80ae1dea619c5eb0d7d2aee2f286008c3b00e40f444578c3a115a3c6c78d0a610a9e30482a69547170c6dd4a3d8d320bba4e5c9cd09c2274a4e0c61d0082110a49cc66304a920f6015806e88df17ac2ed86be88af010422b428788de0a1a40ac5fd102910f6290843c80c7188426380628c1f183c23e828780760a1a40ac43718d6163427b84a30e4e1b72407c31903d520363048c6a900718d440146678916199a405c59d0df520262408654900711dc19548018c860822135c26b077d09f618a827c80c7018c225403380660bec0e847ff8f9a15b23fec7590fee19223fdc7ab0e2a074213ec27d03c91fce30e81ea8fe318740f44787855602ea153c035086e074428282a6898b189c10f81f6897f1e1c19d4293897e15cc262420b8c5e014c14984c704151fbe31780531b7e3c640fb47e5855e18f4713477b855e1dea28ec6250fee1fd47078d2308ce138c22543318a3a0cc23f1c65f00e50ea63b683a88fc30b9419047df8c8208223eec2530be9149629284428fb3198c039c07304a91ef631887bc8f97171c2a947bd8c16193a3ddc405077d1ee61aa83948f6b167437a47b3868204fa3d8c3fb08351eb631d8e208f4f102c3d1c5c51b751e5e2cd84ba8f2b0f6c0ba47938b5205ca0c5c5bf03151e462fd85fd00661fdc70784368bf717f4324420b841617ea3c7c5bf1b751e162cf81728eff166c2e8420b8f6a082c0fb477b8c7a082222cc63508b11de60ac8dc88ecf0f446d7412b8c4e04aa096c423025918a63148a3c8ecb0704716428788560a1a3afc0531e1106e60dc8e5a8ebb39d4739416982a605a20bec15502f9060e0aa81828eab16a46f846f38dd21bca0e9c1b903a507460dc81d082d7054c0b5416d82a605b20b2c15302c9059e0a981668e930d846e2418582aa06120c0c155030105fe0aa817e83eb06ec0fa444d884a11320fbc1bb03ed1d1e3d1878e8e7b1e8c3aa473b8f461d22399c7a30e791cbe3f787bc8e5b1fbc39d46458f2e1912001c7e500051c9e40087ba8e4b2004396471390121dfa342c80f0d09196640786588e23203c3dc4695902a1a52344c8150d11038e40a80e28dc720543c2469590061a522ebc7f30bad15b63f0856c8dbb1f8c2b646898fba15b2342c7df0ad90ea63ca83a88cb31e4c1d442e38ef20b8a322c77b05c5038e39780e280071c4c001462d8c763baa027c04f0c5918fe0298f28865710b419545fb80a63a6a016c031005917562178e5e8a9316e473c443d885610f229fc3fb1be914ae02e875c8a0705643a340f182ba03c212ac1c304a908260e08208840f0704103448f885e123a0b8c15902e105ce0ac817282f305640bc41ed837e07b20f5c1bf03d5) (ReplayFast.packedGroup 6 0x3041de83b70566017c61c8c49189a04ac01c823f08ea0cac14a8a9082573e94612405f9c0203245f884cd008f012409540458372018c2168be100be3e4401b8047019201147b9404780be38045f980c718250116220842d1f2200e4321805f0bfa030406484cd008e18843fb87f90f221d6477b846700de3804022444180be3dbc220857d989214760648bfc899f30140648be6808f1a4c2664045808a011c5fe44cd8afe15e42ba857d1f15119e604844d81f60742225c0cb1d4a2fca0dcc1b9000a036c121c0cb1c6106e60dc8be1048630940ac815f01b6024c2668e0708cd090e7538be08373018c2168be1184a008c0158029004e3e440a88471086905466178c070c2e07ec14081ed0632090a031cbe1184a056c03181510372008c0158029004e112c26f84cf096e1132267c15902be026c1408c2f18061854290844288970304612815902be30a404d828100023dec61741b9818230940ac815f0372036c04a8fa50126133c12b82810f56112c00044cf89221944614444d89063e220dccc250182001401b81b9099e12442268e0f0ca2036c61441b9807200dc00280c104ae11343ac81b901ae3032226c51d02ba056c39187af00de032406b8c1f0c4a11342948e0102762f9c0a18bea8a3b057c0ad804b0092011461e44cf82b202620a8c151188d119e24884b5096e31242338c44899b03046128257050206e46154151809630940ac815f17fe0304612815902be054404a8fa50126124425b8c4904ae0a04622846718561eac225c715037105463128bd500fa03040a88159007600e47be8c451856133404c825703721d5c3ad8d230f52112c2268c6b090a16d42718814899b00ec62286250182309425a8c490a3a17ea031cbe1184a1ff46238c4d009613340118062899b31340ac815f012a3e9425b8f7109062e82031c62517aa01f40608c2502a2056401d80391efa31146158063189212d404c825703721d5c3ad8d230f52112c22684cf099a20523fecc250afe15e42ba857d0192036c61687fd1c8a31845f18fa48ffb18940608c2502b22f4c6148ea70132008c01d803904ae30bc2ff87fc97a71894025807d018205440ad802b0d2617f43fb87f51c1e348c635844b089a124426784cd1d4e20540028ea517a530b60608c2502b2317462d84b51f4a3e6404c80230072315412b8c310d26390c0dc4c29896a12dc62b4bff804600ac0148c45185612dc5f7c28101352f8e0028e008f7b04642bc8f848ca317f4635404f97de013c61b463b989611ac6224295852a2fca069c65b0c761a42060cc250182083c06986510f7a312c1148c2a8f7b08b41108c348ca32f840fdc0391f4d079e1db85790f7a1c1a069c60b041e15e41db8f4f0f7a1c22060cc25041e15fc2ba865101a6079c30b8efd04ee00e402084bd03f630b4060865103ce083c77e803917c5079e10780d318522ffc0f38c5297ff083c0698c291f5e079e3058f8c81a7194410781e717fe182c3278637188209ec0698c3a9883182c3de864f0c6e195423f83bd02b20edc0af815b03f60b5c74482bb0126001475241e7841e15fc1d885750c2e3bf413b803903ce010425e86f90d052ffe62080c117fe3b9c0668f9c9dcf010c1148c5e9877010c10a8c3e83f707ec7d04279807e09e25ffcbff04522fba328cee7041e194430b827718763e4c0f38c230dbe309a61dc20f1012305c1178c22985b3ec47d946519dce083c7ce8f9309021944614cc2d044a08746144c2d987608546164f9d981a08a46114ee79f563b9c00280571f4a2f5a773cfab1dce12041078fad1f3a3ed411480c717fd3ed60638bee98a7314c1148c2c9f5f08bc7d74bd7818e033c5eb4f9d88f63e727d5cee708f612041078c411f3b09dc16e8f9d1f5531067da8c41042a30d27dac21f045230a27d9cc53043e30ea7cec2770c2e3bf401c857f076215d40f386f90d06386c7ce4ee782b601b47734fb1845e08746204faf844a30d2328c6370ca13eb60af815b054a02da7d5c3b70762106a7d4cfa518913e9e30b828103d122660ac815b10ab3e9c44c81ab10a93e9e0ca819f10cd3e9625a8ea69f4705640ad8879032a22a27d0c60b0d013e7e0ae815f0bda17bc0104f9d82b2056c7454c0f981e085c6114f9b8c721a4277ec2771df930960ac815b1cce30927ccc03b09663a9a7cbc3bd076205640af8095013200e41424f95806e024a7c9c23b10113e460ae815f0382017c0104649855602f2060c2a5018117e62fc821f0c9103060af815b00ae0302069c0d301b22f6a7b8cc49098e311a400c05f10012f963cd841097c72f9406180cb17c52f965eb80d317f909e60ae815904f1125e24b86888ca3182c3284be197c2035c0678bdc97c3304c0688bda97bf38045f6445f97be2f9422f8be098373dc460d4f8f9c0e31aa7b2c3bd076e3d927c6c6370c9d3e2e7008e449f133b9c60d4f6585663d927c3c02500562f7a793c03d1e4d3e161db87049f0738041584e3388d611947c1452b88d611b462b432b877a0edc0af815b018238cc1954047808a011c2958bea9f07110462a4f799c023de406480d117ad3e06025844c9d2f196c74b4f7f988a312421fc615087d3de65ee8c131c023de27bec5fd0bfe31140208c2a9ef7185423d843f896210fa45bc8b700fe215a154c15d02be0aa27bcc0c517e5)) (q (ReplayFast.packedGroup 6 0xf7c184826a980300ec2214bff802e04fa5fec2cb058a2a4a5fdc70d17292fe66e081d097ef0e9c14c4bf380ee09525f8c0a90b72060a5f7c2c915f52fae6708f9b01392f9e1428be386120efa34ac3df057a0b145ea8b3103aa1a525eec5c508161c225ecc10d02f12f5e34785f497ab0b2c5634bd386120a2a548c6c90be911de2d28476947b020c4b2c4e31d851d7e336875e92bf0d340c6491d83a237041a3491b8b6e060a40ac09f1b752036053880b823e05f23fec68d0ccd1fe605481828fef100c1df47f181560a72292c3e10a491ef609385b703011ece2bd84ba8f5f165c79c479187720a2a187c30f05151dbe10d828b04960b6a3afc08304cd1cbe397876e8eab0a74390c7710f311c561f081748dab0754122469584960a12349c3f71ac517e631385f88927157c249465187a23d7a322c5af1ba5190e2708f488c7706a47ac462f8b6e3d8a314c3e71c7118961e68e0a8c430f7c717415781d61eca071c15701c51816375869485c706f417145fb837a19120ffc2cd03fd11fe1e8847e85530f54154457d806a2032295c3dd1ddd14962d28df084fb00e413e451d87fa1e3a267c1590ea90546189815081a7186406944cd80821fc2262c3dd101503861ff8e6f01c21c120ffc4090d1e07fc6fc447f8b2a3d8223ec5950a2e3d8223bc17502ee01c408344678b1e03e41ea8168889707f476541418b7a0502220c3c50592104221fc5911e710a062ca8280886b0fd41b9811f02fa1d443a787750f12371a19fce6b03010cf62db812103010cbe2008d7286570ee41d681d505090aa62cb816a854f16a40bb42958cf61082140c08102d5090e2dc87050e020fac3438e1f0305082e58c82c516f107de1d383ed08220cbc14b41e7881606220dcc33f07420cf20a8c0e7147904ae02484c48253383c3ac82a681a700fc292406f806a182421b406380c608b410f8cbc80c7330410c8cbe808f05740af8046809f2f5c5ed80c317d90116232846b18a9009e313812903ed009621686d4804705740af891b123a0082000cc250002008c22e8151037210d45f0402397c2008c0278c2501b603247d28bfd00b23802000c023000204ac5f040018002013c01280db18b500960128e0103ce013a012c04f00b2079a000c0450002009401380631f0e08cc5ec4063984a0114011800100c600a4027806f01b6010a037cc25004605640af82810125018e014802b02b2057c0378f87185e12d45f74001804630945f08fa500022f84027806303ce056c02b8ea480c70ef41db815b056602f40f3400197c2013c61280450c16030432d80630cfa19fc25a82810002309425a86310cb61a4414780d3055e079e06d851c81a7309425a84910096030406d8c3f185218bc6f5880c8003036c0004063984a2f84011815902be025433d809280bf005474e404f984a034c0a88c49184a008c02f8c4700c60114060804f0c66079c154404f97c2011423f8c4500563094011805f188e018c1de83b702b6082c121804f17e6015c14a82b301790a560098015184a182c06083b10aea196c2fa81190d2e19f433f8c4f0922095c1408605185631ac70381ce84872f840a88c4902b6112a105c15118923094011805f188e018c060824303cf31440658bf300ae015461c875f1815054661280231f4a2f82069c02300be311c0318f7480df11f421f406388ba11842318f7e80bf018c02c8bf3009f008c61280c317ba032c7d44023808a30940028f790076013c622802308c211a4623805f1891008e0278023188e0014031c045184a017c1218c48804700147bc8037009e301401c8c2b007631140118c25008a182c060804b08ee310c031832b187231347b2862917e5018e11a81e6809f00147bc80390076008c02280c1184a0ef41db806302a218dc069820b08820adc104823508ce012c26684cf02960a5403784770e42348c02744cf800a3de401b84ce899b03245fb44778066052c77c875a88cf03245fd4441800a3de40ad8ea4835f06bc0d1895e850f065c4b2420b8c6e00147bc803b1eee06e2069c04502a218dc0028f79184a182c32d80d282a305440028f79184a0114305832b000a3d940648bf082a3018c0028f79184a011430580c1050e0544105832b8cb618c4069c0d30cb6002c00683b10aea1ef2105c1ef000a3d940648bfb17fa082c6004151800a3de42408150850f00147bc803b08ba05440dcc1b908c211a462d41b998aa118c62b4151896a13c2069c67d011e19fa031c063008900ce304803280c70014796405f8c6a182c23b864c808b30945f0804508ba10d431d805f08ca11ac2958c5502560014719832b0529017e0228be1184a117421a863b18b211a462f8fa5000a017a023c1bf00720082022c045008e312a02fc0c91ed9011e06b8c22808b2f840608c2502b2057c031842d03720114011802b0052009c7c88c2902a2026c1438281000101160dc806317c2011402f804701a6017c2168f911ede00ec220404797c2018c0dc804500be10b40238f910076119a023cbe100c606e4022805f184a05740af84671c920a1c0218c61189230fc2ff804688cf3804220cc45052b03245fc42878c2a0a1a02fcc251852001475340458372018c5f08c25008a001402c8fa50af90116022806300be034e61283bd076e3e0c069405f808a17f40dc806317c2) (ReplayFast.packedGroup 6 0x31241e38695051a074c20987410f362ff431082e5155d03867b289ed0cd21a5414680e116fa16540408a411f223a0c4604a4198761d124f6cf6513da1a567b28a410d2a074c615c6710d661ab477c4a419eca1a5433d86b501c22e546248a4097fb0e245574bd5894615a428646959eca074c0ea83df061a0a5434a4201880a0b943598f471522080234acbe71eca1ad434a8a40955f2bc4614841094832cc44e98a3307de0e0c1e38517082527b61ef86f68f731b141aac4f7067f16dc19f430d84960b3414241d381c23d941aa81d313da0c34334867b04f60b6c76587b893db0f7c789831d17f923064dc8a4114250c3646083551eca0f7c37b83df061a10246e685750df5271e2c88aae9183038416d81d288270f1c4e385911455074e0e9835501c2104c33480010f71104e0e9824b06aa03847b2841308020e52111cf13063a3ca20e9c35501c20e544f68f6503a62f54338867718260f7c37c84051dca37bc7b8880706962a4411188c097ab3d9407083550d6a0e5422985528c3f26e45ea8a1283a73d941ef86f701c227b41aa8d251eca0f7c12b82f1063a0c6c66a828519fe00c40e1824f0c06074c3ab8d231d5e1ad40068f470c3e15642a9845d0a52113c7c08d1e97ab0c7435a8cd5148303e45c4437f86fe39546b2437f843e08a46a943559eca0f7c14a837f17aa3d940708a4117ce305c1aa82bd0812373472483df1e260c4c5fe49c7878e28ac0b4828101f2271a5fec5ab1bfe09ec37e4bd581c20b6c1bf4ab78b220f1c557c0f902d10dfe0708ab706fe0d547178c1704563134557437f81c22ff41bf8bd51a352ff6557806913712f9e0708b94957f338404e85c50c723a7255bc0e113da2a9e68d8a41989a2abc1c289b893db2ff455782c316250386070880d871a3a42070cdcf01c1104e1ef8be7050a15d418d86fc81c303845498fa1070e2a9c1f9898506be3d941ef8e83052a2afc55b858d18560af4209862913da03e404081670e7e36dc3b886e3101a371c5204c2b87be3ad2070cf651f423e9c7cc841307be30ac334826f01820efc6f782e9061a1be42b78fab01c130ae7d08fa7082630ac7b28f9907be1bdc78086ad061a15bc2ba8e230e0a37bc31c85f51f5701a44204c2b9f423e9c2098f651f32201c737809d0af209ac6154bc99792274a757c3df052a3b6437b831b1d5d3ea618e81789ee30f7c1848f709f4f0ffc70c8f649f4b03e46ea4fa18a563d927cec00d003e04425e4ca3301f22f227ccc3df0d6619dc37b4f918102059a7c6c3d505013e2e115822d0432361a7b2cf6507fe3e126e5c3d51b953e262e08f1a9f0f0b941ab4f659eca3e167228b949ee309cc1df4f659ee23d927c1c18d00aa36ea084c3df0212022c0b84f7f823e0dcc64f4f7d8e820aa27b8cf711ef72b1c7bac06913a5201e32788070c661c0a7b9c225043a33f2173c2e7077d3aee7908eba9ee339141698b949edf1a1c3834f6d86e626e27b2c3df08391cde2e98736840308041ac4f638706346a61ec40918793d862038dcc9ebf04dc1ad4bd9823e0cea599c5a517b126be3868b3286ff26bc1bf836b154d26be4d7836913092dd61b58b749b8f171404e8ce1031a36ec34386c30236027c6e347a3813a1e8c343809f05393d6636787089e9f0e0c4ea4f49878e0f144fb4f2d92ca2f02615c0bd14f230aa792c51702c939267248a32873b0e742084efd8d1e397261ec68f0d1a30f277cc1ff12a53bde2718bc09dcf02a46f142979b6e029c14b856703053b2e0608bdb13da020455b4ec3813a33841df86631f353a9e79982809d3b376408c41db83b60c82744c4090d1e0acc735c64117b939261e38b7317720fb428b82809c8b1c345e84e4395f610fc5e440578816171473a805717b938e60548c6497870ed414547f1882211041e389f68e432bf43f8872108811fc65998afd178609243f84e3387e22fc23fcc251077d1d2e524874b0ff138c60e28c3e9c5f304c1aa4e23849e0efa14bc1551b6e1dc414b81009c172bec3d78a329873024461c4e0793c2029c4fd4df18816027c3d14de39bc61d426f5cdc1088a15a429b4dc189ce111426a4d7387ee060a6b1c0a917d9310e05a8c42998302a45c14cbd814e0fdc48d4c619e4a317e3b6874498bb02f453c8ca498b7027c0f34c5993f60a0458e4c579b7601c46024c559b7601dc6024c538d720c92628c7710e7d041608281090041313e00f813a95e30e0c1b689ae8ff329243fc8af0989b0e041c189849897164c3368a3c8ecb0fbc1f88a50841b12346024057841a1d9402b81e698930b1459843538bb20d4a623c123029d31161dc83af077a1f72621c0b3004131060c68ddb027d1a7e174869e92a7254c4ab85f4987f0b9c0104c3d87be37346f782e90be90cd62a483f71bed0a5e14b833502f930ee3938965170530e62d4817895231b3454847dd9bde1f741df4a6387e20fb45314c37858a0b245664c358b8a06341a68708986300e476a4c2987de30a23fcc3f10ff107e602b81f8985f015c7a64c2d82ee05d401b8ec0985732841148caa98530fb45854c1f803602ea605c4091c452ec617483be945728ac1408bb0981317742ec86d08f231e441944c07817a301a5f3c3df17cd301e6518a7994f22c940548a5094f3029c0558a78980b06346dd80550175300e6dc841084d7)))) (q (q (ReplayFast.packedGroup 6 0xfd43de404180821fca0edc1270b6e0cec73c818083a7380c183415f90261c6c312412b8032002c04a40e19826057c11180e118260f8c0af81d30256100417281591e6237bc11b81fd06b23c4c2d583e31e523c9c4ab81190c6609020afc12b182603840af838707121f8c16e82010b4e0f8c0ed86f8840304ac0af838901c20e1c16e87e315d9076e741831d179233520afc1d3025608dc14680e118260f8c172840102be076c2d384210df219bc1898c1717b6145c4208383107e0802189cc1307c6076c2d386f9084219bc18981d3025608dc172844b080237bc1df82a104021e9c2298015189d0c4e07081d3025608dc14687e308020b9460983e302be2f8463a8def1e62287c28b85a71a360f8c37c884104010a361688d74846f038418d87b1154d076e60983e303a604ac20080e105ca08dc0afc28d0126076c0af861c851b00e401b832084630f8c111841a8257074c60982311d5e04aa118c1d30256101c60983e302b637bc1188a93046f038450f8ade8463074c095840718260f8c0ad8def01c22a4c04c412b81c2304c1898dff05e2074c1478c4d15e21f8c095828d0a2e0fc43f887991b6e2fc411882368e971b0c19d423781c21d2a118c07f144904ae63b8c75072a08dc118823b041e31c4639812b18fd2b7e2798e2f18f9145e56f807f14250c4e0e98c13189a145c578840901c21f8c789815907c6088c76c8f291a361acc1898f31077e1a0415084b5194a032c69446b589e638bc694451798260f8c07080990b4e1be40708c4d15e2304c35a87e3172a28cc7218f4914c6145a626cc4d0f611fe616e8c748c3b1fe430e4bd78d1a2f5a757c15907c6101c748cdef186d395675280590905392600281108c3b3e5430e4e2f9dee2ee261dc01b001a024a0edc1db0126057c1df4bef98763a922d0c7a7080e2fbc20e457b8b42130c2bd852697df0aac04e4af195e22fba705c2c91a35304e6098bd0954f0b745534df7880236f61eb8d1d870e106a609cc1317f504ae09585ff00522fe2609cc13189b0e347bd4c298e7e1eba578caf11ed9304e3d88bfa97df2bc45b147b183a60f5c3d8499987da1042099c1331c151f8e5f78b948e4317ac2f186d08c833c6c38185c10c7b1904368461f81723d6a099c73f178236dc128412f826604bc010405b8616016c158425187ea2fc20edc3b904a2024c01b81da86372b1c1638afa86170adc158863d1e99074e3908df7044637dc1f180e10e42074c185838707120b5460982e5080a0efc3f18c75143e169c18d86fd0cde2fcc0618ca28637038439081d306160e1c1c482d51bee0d7c35a861f13323d241f7831b08211f8e070872103a60c2c1c3838905aa37dc1f182e5182610141df8c4d01310c2e0708df7061637fc39081d31b7a0b6463a8a1f0b4e0f8c37c8dbd01c20b6439081d31bee0c2c6ff835f0d6a187c61487f106371e6c3a08e4314650c2e070872103a636f416c8c131bee0f8c18d85ab1e260c7418586fd0fc60efc2058c0686371c846de80e11bee0e5410782d903a602642d3849107c60bc421086f9096e12d418d8d1d1a4233fc015860908d23e3c0e84df79f0a36f61eb83ff01c21c841c682d70839347e00280ba98bb17146024aed813231d450fca1f13ee0204576493980ee24e20e9c1d3071a30aa61bc5ab02b23b6455f865b01392a4e2d384210cde2afa50fc07f143d26664cc806915252ff63628dbc8a0314042c04b758e9e28d639c814e93ab1a840798dd48c3b186c30e83208e43347c07082d90e4228d47948ed918560f840ac8dff0fc62e547898d1b06261eec57847219a3e2ff40708c2b146a30dc04e868718ba1c3461489d516ea1c8262ec15907c2102c1728ec28c370c8430d8324986f2ff462e870d1e9d2ff668f8bfc8fef0b943fb4c2b986e30ac5894d1f946a0f847774b0b88a62c2a62fc6871bed29263f183be946b038452489f713f60b0451a8d1f142528d62958a3498570b141608ade949303845988a3507c630ac74186f70df219a42d38a4915f52bf604c8c8094930f4403f82c104922924557cc5f04cd28d65578afd1469389e5f88b249b8f0dac2084d2380aa04e231bc6371c4d15a62da8e170fa213642b48530985703845578c2b142630dc68fc96d07060b6468d4a3594261c3451a4c2b955e038457e83e30d6a1ab435982d9185601fc5ca8c491a36304c63a8af1013210143158c4d8fc61082615c0e105b22b7c6248f63131d2bf655780e105b22cc44608d1b1856328c57e807f18ea3b5401b8cd50296274a61dc0051da92bf656f870d15f930ae04f87a714f126be4d78b1297fb2fec5cb4be785ca3d7a566c5c3026e0642557c3d71ddd2a2e1fb8db70ee2060c14e85ad1edd29261e8843f145529063d7873f1b6e32f45e648c185822bea146ca4900fe27820e9c1d305820b0c54541d395260b1c56640e19eca03847948f6507be074c0ea828d18560c32146cf6501c20a345f388c1148121061c1884091833d9407085ab02b2074c1ef84051bde23044208dd90706171462e4a4197ce31247b280e115e218a468d49ed8b8a3762460c2e507be08042028e228d2b138c209c0ab01b90a3618e8f1281c328cc7b28e831eca23044f6866903a60b341ef824b03aa0a0c03e80e10d2a0a3420987450e4e2ee42ca8f2c91833d9474180e11eca) (q (ReplayFast.packedGroup 6 0x26e251acd790eee1bda14ac40d052902461f2809118720a0c07981c70605269e13d82d8852f0a5c5ae48119022269a106c577041928ce07d8dd494271d3c3c489ae941b16345ea49fb8e9a196612483cb0cb126e61ed8ebe935f0b841b28bd8934f0f3c379498f8c520b623dec3e905e91ec600380170229103e7898f5302290be676c8f2907d205641fe8ec71bfe3c4c20e838b02a20b441698a4885eb0fe41c5841a84cb1dac32c82f904c903d607a8ac6852b24e41c189a681eb0bd407a8a0d0f622fec3de82cd1f0a2a0c1f3829507e213cc7178d21081e28cc5e08bb90fe33a9c5f8461f8032004c30f47bd81c22cfc5098b9714d22e0c46083cd07ce16e414a8b7d05021cfc6db8e1704a2086c5b1868713711ec617a80f5141a038404e868d19c2056c0ff840904963e141f383bf0d3a1ec433b895285eb0bd407a83e714691d962458f9a86370d8418d42f594661ef43f88a51131e29043b283c701ea0a5417a498f94821ef45318a0d131d0bd617a8c588fe3298c52087bd0fe1263e4d787f1858a301a3deca41078e03d40708aa70f7a2c0c4c78b4d058a27ea3dec3c71c8a1ef462c87430f9a2c742ca8379143e168c59480ff0d4e074c6ea82e116162cb23dece45143e168c3f883c707de0b143a0879b0f792b56141865b0c2e19f20e9c3cd03a60c4a566cf3319792afe00c8013016d298e5198a3501ea0af450680e114c62c0c59f83c7052a263c5a689fb93f60a02531ca3501ea298c5204aa781ea0a5451a4a6396620fbc5314a938ce219dc5484a1f8816056c6f78a1f0df5298e1e682bd06f210443cd874105020a545dc4a59802e004405d4a41941a2e5251aca0d1f0928ae1ec8eb2944b1a9c6ea4a1f8ce22afa506cac71d7203d2503c3f31b6527ee3a287250d2a2d424fbce030c4927866f783bf050a25b434e81d90be908de11b8b72860b0b8418249b9859a07f42008df8931f281c0408b4c92db17c400f82ee92bf005c00480949027005c04a47b1861a1bdc37d81d90d321ec23f9c3e705290bd617a873e8fe30f341898a2a8f4731245ca421b890a138c26c41d381fe074a0ebc1d7011e086a2f2c2d307b221020f7c1ef05350bce1fe83d9083903d607a8afa848f04840a740f5958e28cc179824701ea03843f1839115e2346a179c24701ea1e8c5ca8a6316e617941b084410f3236dc11b429786c22dca123c0e116ba0a5c07a895f0fe601fc1e887e3182a31d43f8881317de2e5419783f1048e0bca3f9c0e116ba100407087e312da17143f98ce092db24e468d495f81c22d743d182bd00fe0f4407a87f112730de41be89b88fe3114c3f848c1998229a23f8c7f102ca03dc4e947f18e7e1d046db879b11821fc41f88a82918329a44dc8b8f170620fe054862e90270de453447a3852e1dce04e82ab0f4d04ce2ca896481eb04cc14b8ac707f60f7477540e381ea038a30ecdef1525159e1fd8eea852f2bec30e80e1107e0a5c5898a5116060fc45928bf11b6e159a17acdb71c4d0bce03f815305e90a5e41f8c2b0c3a038412482f313c2281c7038a1307ee0f2c14b85678f32230214bc3f7052e2a2c2028a0c85e7187441f8249185603841e8807f0ee60fdc1798b3f0ace1cfc3cc81650882052c4d3456787ee029c07082971516101459c42f387ee029c03f83d102a6092440987a30d0e1d343cd81830b5a156c2b387071e72101439f82f3052e10445b14773849230ac0708a5914d21d943b948c186f2110228bc4051eb10bd628b879b08820bcc17a484187f23a4a41fc841107e28ca420c8c1166120fe0708b5d1662187441f83f7150520fe53c82490f46204c3a68687150639bc2d681828c3b187457d481384921e8c67d47738f461e6c1e887bc8c3b187461580e105b2102c2e28773140e27ec509824907de0de42208d1b0f321e9c3b8809f053a1a1c5ee87f392be0e423b9c0e116ba1dcc59847bd86f210423d1c07f0e82145c2b08f388ee71874615877285eb01fc1e881531e7205942b082f48ee71dcc1f78b948ee70274343824900fe1e8c79c85610a2e1dcc6f8829c8f470924205873f0ee21e8a1d4c40315990bd617d82f50752098a179c3cb05e5187609983dd02b60ff46f78a930c3a33842e28a3301c20f745ae83fd083a026450f83fd05ae08ec63f818d13a61b7c07b8c8318ce151472b461d87fa187409947b18b461afa30ec3dd0835145e1e881530e821dac32c8165051b0bdc131413397a228cc57d828d02661ebc39f8db715060fc428b4133851a1874541813316e518761468ac7172a0e2c22987b10c3a2cc23d8ca4115050a361468f848f3b28d43a1474985560b6238dc3ed088118ce1568938851b0a345e842f38e7e1d14080876d05e50a365638a3315f60a3430e87af0e861c4c39c873f0ee20f4c59882c104921794352809d0d0e274c1be80f7060e053c1d0811b18b60a72179c3a705e6098a30ec2d1083d0a3614685e581c22d72146c35f07160a342f2861d12d917961af838b051a17944e9428d81c227dc56d8ad5131e0f3414680f705c21a940e9461d946617963d787430e260f4c07b86a5060e0b845b9451797e22f0214fc2291b210a6e14f83a305350c76306864f0bca1aea18dc31b0e910a362cb828c86371e742084313879a164407f8168851b18943d7898e846f2a0c1288bc08403) (ReplayFast.packedGroup 6 0x356a701c1590b563762192c2e5070e0c92700c2e5070e0fe41ab4ddf8436385c39f4dcd9ee62fba25dc4e9128509ee2f685df085e10ac25d84bd04f619fa5e8c1a901f22f426d9c1ad0b9536be05d87a69a3f167421784311a3d362605c8e709b0f16746244d819c02013a6bfc00d0036220404a81ab122a35e61678e049ae705646b94d1f82b6347a6b9c59f1891356645880a711c134b6458819511013486497866d11a52a8e1fe8aa28c070fec74641cf8c06073a68fc5bf0b01229e08f8123114d33ee2b78e6e910f12d46ff487b90f61c2c4434ccb8b363d42660c59b0129226e054889a98b7179c2ef864c98b30b941ef8e7e98a702046d74c4f8e861f342854c4d89c6250a624c5bd1bb1178e2ec85e30d0127ae07d80f713d5279e54d89e701f225fa61fc035086d30e62ce8c2a986f06cc2e5480f807a203a10ec21d1e7920f62fe846b1e6d150e235883c80bb150c02e445788ae13bc4e04c2b87ba1be20e7c25d039d305e39d8f8c98270f6c0b84c0b8452087c67e4c0781f21e744e34c0183560a025ffc5bf07fa06325fdc11f1cf60d945ba4bf787be3734711869097df340410a8d1097c72bdc3368bb286470f5c191841897b327245eac991010a25ba5e9c0111c912f460b38bc98f8a172a5e0c3dd0ded188e2c285af1baa188c2e5479187be07543c84bb587be0ee45e94b979b963ccc0c04b9588121c0a333c66f0ccd2e3e0588e1e969b066c5a64b8987b63b1a3fec2530ff918ee1e6863a877b0ef4000866907620a225c1c3cb1d3511f61e8847c820b0f840828e310651005e00b811096fb0f440b54b7b842a35fa5b1c8730d46221a5a8c61908852d361f8833c967f029c6b94a89801e001404944b7896e2a2259cc229042a362a599c3e30df90c8e1d983ab06452cc600b8009012d127624e8c7c965b03a40884285837e0a1257dc5ab0df92bc61eb8e9e8a370f8459942e985d2146a3fbc15b0fed263e7c5898e850b070c1424aed8b0e16145bd4adf8cd20002565c0f9029d2a3e1f18f470df9288e1f08e31064a0c8c0df810493bb16a425d49d981022762463c2c9058a231a4bac6b706451abe2c4858b0b0e288a28dc6af09f9145628d8514850f2f742058103031906d668082611a5906be0d78287035e25d40d489dc835f06d40d74287833a0a1a544c61518012a1e1d983ab06512a0e085818093bf020c03f89de862b0c545f14a7985ca1eea524c98106da260a509ca1314f208a45244a79845e284a524c21f1aa9284e5098225042a361a509cd6d043a35624f0c6190d71263e4c78d7d045e36024c7c21f043a36424bdc21319fd21e605388d88dff1bfc43c496d8b12161c5c0495787c20564460cdef187e0efa43cc87905860b04544487995960b1c54747e38b12161c2c28bb48f47171c7584777864a1a5c30dc61b18a51bfe16482c505962a1a34cc00f17fd18a62f885e70da11836205860c8c3f0fdc19e461d9e523a5476c429786be106a14ac4cd0eee3b8414940c18aea3c1406042378b4639dc37c40f58d4e074a077c12116ea0cf2073c879137102460488f7a81c3056431440918c3a1a6407082950d321e8c20480f502b21f8c1f2824b077e0b7c30e8a8312ae0af45ae80e70e0a1c0c2d68687172a25ec11b8bc1052e0f0c3a6875101521df438c809104362ee2073c7a3081205643f183e504960efc4b68b5d03fe0af430f8a830d3a2b7c00b80e701de3a3c61c8c0b1c5e13cc37f868d17ae278424786130cee16042d288c1033e2f040548afa918323045cb8b890d52332a35ac3db1d250a5630e82950d32255c35a40e19d6203824abc0f50d323e1479484531f0a254e72b8f128d6b3ac457880e11bbd1a6614a80f507b63ad2314c5ab1d3914661fa8a12852b187414a80e1163a3ac214ac0f514f23ca476c861307d2056452482950a321024381865b05461a3c1df869912a514664c780f4852b292407a8a791e523b6430986970c520b6414a840907d205641c886cd06863cc44a9429581ea29e41f48159149218a416c84091bde03d47948ed90c261a5c35f86c30b5618740ac8eb1052a1ad47898dff0cde12b428c85810b82255c5488aec949303d453c8f291db20fa41ff841b05a20b4c1f4815907163c4c6ff815114912c761ff8a6294f329e41688f8494f33e1458e861d01ea0f6c596823b071a3af453c80f519561b7c6588f0d0d792cb607a83db1ddd2ca61c5838d05dd017e55f805f0be92c9602a813a963b187405e4b1386a20efa57dcdb115f52bb64e98b5d16e62a0c5e682e106ca076a30ec0f50c3a26e47c28ac7881605641f48e908c3b2b1c20580f502b218741f28def186e3e1230ecac70c3924e61a6839086a30d44576429592720a5459f431b87da0c6a563cce1013a18e420585c501ea05641ed8ec70f4e3e0c3b98879071a2b1c1358eba90f333841ed8ec7081617140c6834d0f4e02740ac8aed077e18cc169839281eb398c07a478b90f206ac487429b83e20a6c3c581b89617001c68f4b03800e001405c40f59eea03d257dc4f31c5e32a202fc05f003602da30ec77305b118360ad861c8c170ffc1ee88070c1a182c37b4aed81d62b7e34e82ee95b713cc64841db87ea076a563c77305ad2a9e1e685911b110ce60f8837117ee0ce2534c2f905ad298e1c68ef494a30f9461c4a418c52))) (q (q (ReplayFast.packedGroup 6 0x27ac4f34015801a185c74b400d816e238405b800d02c6008c04e400d8046005400d85bd086216642cd85cf0b3e003422f809d0171003600f800d0222006c04a886d126e20d4060892488bf008c22f443180463d9c624442f8b7a1c02216ce830aa50cae202870684f7171473740b784f602dc21880911c7a34b213dc27b0f4e008c13d83ff02b62f74481832b002a307a195c0b707b2008c2f3801f002a00342f882cf1ce2092c21783bf069e0bbc7a68ddd065612e4754427b816e008c00a801b1b1210c42658091097a008c13d8e6f07fe02dc1ec8431012215bc2bc85c10c523adc20d83431a5a0efc13786fa84f7179c2f685f10bbe017c011842d1a8a32cc13d8d5089971b0c01180c4893b0ffc724442f87f60b3c6fc40b788620244217849d07ba02dc26f802307fe02742ab44c9870e14aa263c0f302d112f60d981ad103512661e889c6885f12742d583db016e17b42ef86fb110e1a02215c157077d0be663d8d0504c234fa062c3ff0e0502de24c80c50932003400d809305f2170425e88fb085e126421589dd0bda177c33f80230bce3ca405b83fb05a21c0c35a8e4088bf131c22f8d4909a232a2263c02308be131c2648cae897b248c62d84cb1b410316217842b097a031414944cb886202442728942897706a44e3449d8862153224cc5ed0bbe1a0421880230a9a33ec780449387f6382222fc023085a34ec65384cb1a8110c60118e7284f7134446e88a084ab010c1108b7a8433355410c8d5c82f313dc07c84930d11011624d84991901008e01184bb0046137c0bc8ccb1e3201120bcc023189a24ba060c08101f2319a022c5ed0bbe19a433e859b04f600046244023808a030401188e102c735cc42a402380461274006801b02c635cc0bc809304a905e62ce8d8707621bea0b1c04511c1030602288e10182240c24e800d003635cc68f8cc104a903064818023008a1274006801b11c235cc2cc8d1f0b36173c04a8f9d01823244674816310cd008e24e85ed0bbe19fc06289030d02011447086690bce10b400a800d0856006c6c38f1900023ddc3c384ef1132306c5f6889b004503162f685df1c861a02022c04502f21274062843108be361a218c49d02f20114048887311a6220421887410fd2250c2d88db288633cfc44040c5987603142a682558bda177c33f85bd04aa166c2e780c11a8d09562f685df0cfe10bc2158430818b17b42ef867f187610bc2158559012216f412a80c50863376426180c1184903162f685df0cfe30ec00a801b0b36173c0608c91017203146644255801a007c08885ed0bbe19fc2f889030b36173c0608c910d7233a46d4816316c50306690895c808b09542f685e7008a10c42d18f01018219a40008d631185117e00a8c3b1b0101160bc849d0bce177c216842b187634b404885990aa2248c624864d008a117c0678c228ab3171c0d6887a8a9b34b404842558b7a02442f685c50ade05e41ff849d0bbe09542a6867f07ba155e20e82bd1102250c45888d3015224022a6c00d085e10ac00d8093098509562f685df0d023c046964179893a17b42ef842f085635cc699817913ba0be433f85c112a63ca20bccd7302f215646b981590b4a37642e0855682f334cc1ed815907fe23ec59483bf02f2006c2f6849d04aa0ab43d382a31ae602441ed8553103e170470183ff08a610641c6870b109d05e66b98091003617b424e815907fe0f6c59483bf04aa0ab43d388b5054634cc006809711f6177c34085a50a9a05e440f80f30d6a106476c835f11e6172c3f587391092224c0a74b299a6623ec59485ed0bce358e168869096530ffc00f85f111f62ca420b4d339ae602442798e0d096a3b64696c70b12b9127624e8d331a590c2e594830a9a670ffc2f685e70d220b3c70e4d2d893a35cc47049159e52148c78948fb8bce177c216842b1c091b5616986d490cf219c0d8881a91c32384048449d8bda179c440849d0122162c0d6870b12ba0f9c34889430b6236cc3f487410e221fcc1258881001a006c04a892f01020a044b283c70cd223ec48a449d8bda179c3488943002a006c24e8903017234b224ec5ed0bbe0034215801b0b3616742e78095125e19f46bf849c9a5b240c62488b11a5a358a24ecd33093a351a702c64f090510c6217842b08620cc428a8e0482d70f4412f816a9c930f7420c4e459bc6060a301c2cf0c05390e2d3867e91f70b3c144441787b6105a25dc4bb012123863878914914f162c4704893914e23ec09088929c5f1f146d9481f834206cc40f48738b1616144394da1885a10ac6d084651b393686216842b1b3211ac6d049ed8b96253639387ec928b1c44321493387ce1bea481c15b13d923860d488e09203162c0d6876691e716242c38932916b16c42d988a0909f2514427890311e6253445a85b101f62fea470c5cb0f8a18ea3dec10b0b950be60ac85a91bb1082607b814e816f38bc3f9820905f21ef400a801b016e17b412a83e902b2007c458890111c2029c721822302723dfc4244e43803e17c41778d5987fe0efa3dece2f0f7a08263f985e70bbe005416b82091372193c4618015003602dc6ac80629c5f3b642f685df1c7a1a0246ec0a711b928962c88a249c4f0c4c729850c9c3f092405883349c0f0fa40bc432587ae0c92702c5a30a4d076e17083670d8a076a6adcd670432) (ReplayFast.packedGroup 6 0x6fc6388c73042631da096c0c302762f6c09682c7124a24dc16e412d818604ec5ed81b50bd217842f981c5117210042ac812d07ba22f416487f885ef03dc633412d918a0bdc1c3812c85ef030c09d82eb917623142f085f30d761a94641413b8016006404982a705d60fa417b813a88731c3446242f78016006404982a7058e0b7449242ed91ca1c3447842eb8016006404982a702b217a42f085f3038a0bb4163892505d60b52176c159036a17a42f085f3038a22e4175c4010ab10a9e0ac892e836b030c00581c3038a006414782c1036a024c0ac82a707f20f6c1df42a780160064061828f058206d4049815904920d7c0e181c505aa24946088c15117a0f141f784410f3204043dd81bf19fe05bc1f08cd505ee22ea0dacbdb18ea24dc16a40c380fa0bb44678083018622dc1538dff07b604ee462812d8e1a22f2061c0c3119e01fc096807d080a06d46f7813b10ba0f6c46c82eb0f4e222c1f884410f3236dc5f888da8277030c46782c105d61e9c09d838b12a6029c055889e82771e9c20281c1002600740e2835906ae1b3c09d42eb8026006405d41b582b62afc02740c38802233c03f807d0bc207040e181bf0186096c1598dfd1bfe21f2061c0c308a604b446781b500fe01f42f785e10026007433f8dff10ea10e43d3813b10a20bac0908c9a8873004c00c8773017106d62008013037e00640da843901720aac61a443999420984656412d919e0d7c17681c1038a255c1ac835712f6030c096884500d6247a096c1c3038a06fc17c812d077d096e21c8d0b04b6349221cc26104be33fa17ccc0d04c23092096c45d00fe020c03e81c1002606fc00c895d106221f41f083db10d210e422d82f911ce098467e8ca11a061fbc4bf866b0f4a04b24bfc84b11e20ddc48b48e78382004c0df80191a1632b468b8d370fde1e942be4869801600742d48778906321a441883e107b6239c1bb890492f70d7c4ab80c300fe17bc2f080130cfe25745ef8dee92bb0f8c1f483dd10be0bac1bb886292af020c17681c1037e0eac1fc8401054e22fe16c823c854f01f445b82a7117d254e16c8ca29287100416c49238cfe353a176c92305d924be1fc83db1bdd0bb646782ed038206fc5f742ed81060bb4497806900fa0bac7068830926f0fe420a8dee925f083c1cb49258382343c0df821519fd08460e081bf1a0234441088d1a924707040df8f72920707040df897b1a1d0bb603e806905d6208c1f08177010616a441842eb902e01fc41142b78a9a396200ac40104960adc0ac83e5077e0bac1768015010e022c01048fd89d22bca47dc5c713962722479c4e914f5003e0078005012923861fe85bf1f062ffc28e815b07ba131470c841b030e10aa46ec6e90b1e1a12469c4070f1d230e6ef82808ccf16d4273844509b5094e129866691832fc42748ee688270b142094267896a2dcc133870f16c922d6203800c896b099c5b2870d16ee2b1c532891516de12d44d8487387f60b446da426791fa099c439845f16e521ce4d888b514ca06841338dff00fa3c4c07985b31e521a8476c86690b560f6c1ff852b1c7a1074118887306be2b7415e8b3b17061d32439c8fd10e62cfc5b88b0d0b823c6c19ac7dd0e09099e5bb83ff066a2dac46183db0b3e05d46b5841d083622d453281591ce614f446089b11f2619245868199014e099c6558add0dbe09b40a88cb0866b2db419a88c38e162dca19acdb107b616a40ba83ff083a22d45328335161a23061ed841d05a2106c0ac8e7305460c5c1c9433581522b7415e82491362066419a86871ce5099e3368266916b22d447e889b16e622841fe83db083a2904534489b87b6167c6b5889b02e922d61ed85a088ef36ec7c1847691631a9c28648a18e162dda44cc6cb0d8e0d6a3b4ce8316dd099e1e9859f0582092447e8d6f07b605d403e82670ed2226c5328899033226c244dcbff103e147244cc0a707fe2a2a449c07f155e3cfa443c4e916d920d66ea88350679005612582b11bda005414148818706301a25ac4b50e9a2d345b8854f00d62d9a25ac19b0e821c442e98ab7141e12d43868b76896b3c646ff8f131e523b6426f807d096a03cc3508669141a2daa43dc5bd07fe1c12006c5bf0f1e00340c648738c5e02a45b6486d83360fc45ba818090cf0f8c37c48558b7a167438287dd0e0d213e5c785489093164407f8e2686ab04841aa48358f9a1d3a13fc27304fe0efa40fc071006e003240dcdbb075605da3efc59d0b7e0fa40ba8d6b1ea61e3c0c6807100191f7631c86fb0cb604623c3c0311c1e1d642268c3e8dfb06547c646198b662a0c2e544b794f21b4201dc03b096e110c30c86fc8ebb197403a848e801b00346ab46b9801a288a082c00d020919f60068a8e8c53003471845f5801a23022f8c00d12ad08de00682368bdb0034549412f801a04ba2f3c00d17ad177e0068c428b4b003461e4559801a1f722abc00d188915360068a9088ef003423b4047801a011a09ac00d026913460068f46820f003408344cb801a396a25ec00d1d4512e60068e7688bf00343ae4119801a04621adc00d0be900860068020840b1f7c1ad820488632d7c56b866d169d05b67848e291695059e0748ddb02c70eac0ba40c181f2059a05bc3d5010a05b2011cccf19e6050c66b401f803e260c1bc897e803f0df41c18a988037)) (q (ReplayFast.packedGroup 6 0x4ac016423b82b608ea1abc357112a06dc45443578342067c487434789da24aa17ec0d5014e378a17bc38306da20a2176c5bf03190bae15f841083a3056c0e842a7824e1ee212fc3ef08f9097608f8c0684b701fc0b2421d8e1a25620e8c40b1bdd0326064821d106d032606481d111d108462d58e06827704ec488406780ce238c47a8377105103562d981a1167d026e1ff800b0386004c0e2801901aa0f7402683bf00023de43348421013503562f085f301aa233c15383d707b61aec00581bf0032097412f82110de206fc478888301ee069412d425d81260972153c1c3038a0a9c1df42d5834a337212fc00b003a043a12ec25d04c2097c6b3425d99160974646425b99aa097466842199ab6088410a8d82825b086410a8d7c81ab00046f783db07ae002c00e80190126035416a810f04b604b445b885711760bdc410425b858e01a4411412d87b6002c00c809305d60f6c1eb800b003a06fc7508c8119b6096c09642d58bde178433f8d2481ab00046f783d707b6002c00c80930bc217cc35d82eb05aa03540948c9485d717bc2f0867e85ab17842f986bb02523652153c00b002600640ac80931ef10a160e181c507b20a1456f83be825304a447642918cf60f9c142423b87fa0f746f7421d904a03fc40b41d181ee21ba0e7c5bf002600640c5818d080e02ea095c1cf025620b20e7c1b1034a218a081c5ef0bd2040a095c1ab102d040e38281030e01025e04b812b112906d66058d15042a342209dc2c9119d04ae0d588508207102434840c981f203ec42f40c38b6e048443640bf8016006404987f30255025e0cf819510c5019e033836506c220b2033c82506d62392026c15907d237ba019c013003236ba018c0a70152236a016c1bf017e07040188241005a083c0618013065a00cc6388c7318ee181c17e802903a21d5c6df863f043a31ec3458c84806702fc018802d0d42002c009801901261ae447681bf038208f400580190126013403382a70065019e35281590bd217842f981c5037e1004168891706f234042ac830102de335a026c15907d20a9c033402d880a00b2019c1c1037e22fa016c04d006202fc10780c30bc2070400581c30be607140df8019065a0d641ab8097012631c46398bdb18ee18ac28285230a3e319c63c802d0c1200cc3ab875b1b7e1ea431f843718f611740814097838200c40e2835902b2178400581c30026071400c85f1077e0fa4769404d8062030c00581c3002607140df80191906309c6978d0d01260a9c35c804d1a4e025c1df816f19ba0bec46482c911c9025e0e08d190806100455f82911961013600580190186320c04982a7184e01341f48067928637ba026c019001600c400980c31906024c35c82a71a5e01340338401157e32c404b837910f2225204bc88f014e235a033c0190016004c35c82a7037e34346978c27038607141df816f19ba0bec176404d8032002c00986b9054e06fc6868d2f184e070c0e28403077e05bc66e82fb11ca0e0c4124031817e083c06185e1038217cc19683890716019c09d81b50d7634640268f43080600c411d8d4d0c4e01241a38dbf0fea070468c85ef0bd217840098e210cfe350c6a784650bf100c60df8d0d0016006404981c302b207141df816f19ba00c469381c11a3206fc68685ef0bd217840098e211a8618fc3b08759039e248a026c0bf0bc217cc1c481b50d7604ec00c832d01860e2c033801305aa100405c81bf1a1a002c00c8093038605640e283bf02de3374018828f0382346404b820f19620ac4026823b03ea35343b085ff1c1e1d64422844d01910b560e08d19157e32c414882d91a4d0a46463829111b1032606480cb1a4e352c11d84b31a9a20f469c41b58016006419680c3017e0e241c58067012605641f484051bdd04ee0058019065a030c05f83890716019c04986a11e5202fc1c4838b05da04a6352895880cf17842f9813b1bfe1aec641806711921a9446a40678bc217cc35d8c83042204a403381b48253070463981bf18e2083c005801d0602319c08a86a5122e0b2463a823b18fe189c024806b068e1d84290812918f1084641286a5109504ee0e08c73037e31c410785e1001600742f9810f18ce00c409681b5060204ec6418817105a1afc07f82c918ea08ec63f862700920d1c3b08e0f107a147c63c41b5838231cc0df8c71041e23941648c75047631fc2ff86270092247209dc1c118e606fc638820f039a0c0407b80fb1906218c43782c918ea08ec63f8627009201ac1a387610a3e1e1c63c412d9192208c07b8858817f233c06181c3038a04ec05f8bdb025a22f41fc83bf07ba0f5c175412d818604b405f8c7717b604ec2f485e10be6071420682c918ea0b54200855908b60f8c21c40bf827604b42f485e10382002c0e180130be607140df80190126056405f8d01036a0a9c16a84010ab20d642f8816f07d222ec66b83011da634ba0dacd1b059222f41fc8416817f002c00c809302b204ec09685e90bc2070c00985f3038a06fc0da88bd0592084467f866b017e10042ac85f102de22ec17d8cd48cd7002c0e180130032100c2f8845a817f22e455f80bf111108460058019012606d445e82d502b208441f0845b86f222ea108c4011bdd06d61fc8ef0827704b4061800b00320b1c09d809302b206d449782dc836b240c108413b8382) (ReplayFast.packedGroup 6 0x17ce739868709be00cc2118425084e17cc2ca808109421edc70b84d7013e147445745f38be617e601988ae8be712e443f45f1837e244a2f6c3e90995179e2118427068e165462945e192920434477456d8e7a2fc2019c1550a9e1544019883b1072179c2db82a710561784426858f0ad917862db8155085210942f6852d0fa617842c885f1103117b636181408067153c21184290066174c4a785b70bd21f6c39e8b4d0bda17cc0df85f910ca164407c850a8bf316dc2f487db0e7a0fa426583eb03320cf22f9c5ed0a9e15444a785b70bd21f6c39e8b4d037e242a2f6c54f0aa200cc4a785b70bda160c2fc894b0b2617cc49345f98b060554214842711ba163449885f389de14f22f6c5b70bd21f6c39e8b4d0ba6055421184290aae1ba41d2894b12320cf4285819301e6371444240338aa2153c3a687d30bda156c2f489470b1e16444a8887707d206fc48680330bde23e22f6c5510a9e17b42dc85b7127517b63e9874d02aa17a44a3856d12a217b43e7873b037e24341ab803310ee23e42f8c3e90bdf101426545ed884610a428580f301f23c4c43b456d884610a421386e90d4637842b645e988521094090852e8bcf10a4212883b107216dc2f387d30a5a39f436181411055179e0aa84230852109c2e988dd109a17842c888191e2603cc0cf850f105e1a8461c45e1884e10a446e884d0b3a174c21185090d421a9c43388268bbf0e1c7c3451187ae3a62287c50f0aba14422eac5d50156029c53d45d5964e02a4529431584e20c522abc42708521a1222cc05908b1044601b881302210cbe166832e80df16fc097818c806b00d4037416782b2059c2c041d185820924625872f03a1002e1ff83dd0b4e002a1d9c3b31be503fe2ab85d512ce03fc4df45d581ee03ec50b45579402268407c8b4680cf0d341c9400b8016019a05cc00b017102fe00580be8193002c064412b801604aa2a6c00b103d0ade00582b68a4b002c44c451f80161f72268c00b11690036005800c8997002c42a40158016005223bc00b08ed12e6005889a820b002c08244b5801619f211bc00b046d038600580e0895f002c2f6412f801604ba256c00b0bcd117e00585de88b7002c2a6444d80163a7209ac00b02690ede00584d0820f002c083435b8016132a17cc00b097106fe005845e8233002c08c412980160d6a010c00b004101be03786090ff501460288f2e803b3d5c37c40138b7e3c7a005c00b0026007204dc5990aa9017e22983948017002c75b809a8067066c73d4031810a318423f401987be29e2005c013003a002c22d887d034a2112005c013003a004c2f0800b0be6006401883d707b60f6409486bb10fa024c467807f190500c600985ef0bd217842f9803302b60edc0df82cf00be00c422641bf82b217bc2f0800b037e006433f8093119e0be45ed445b82b20f6c01940978812025a226cbed1bdd081e73a82070e0110e60ef8628886f14a47a2407580ea12a42ea441787d22bea1e9c4af094a144c2c040098012001409f410389d2040a153c3f5054d03062c880c0816f165405b439181fe28921acc15b1ec107162d981c4809b01343ef4357834e2ada1a3c3c718010ce61da8556866b099c507431b895a1d72132c3cb04c90bf67c18c4085ef0fcc19c42918b6a37aa0fbc39b03ed0a1e2048640850b0f0c18d425386e62ff211dc373188d08762da8dc083a30f4c3af41c583421a4a0e1c5c5050d07061fc86b482770fd44d7413987ce287a095c5c11cba094c44c40c98b82226438240bf8b8202e61ee83ff00cf0cd4737404f8a4a039a019c1c3038a356200ec21d1221004e009804d081600740098dff012201f4026804f06ae10240198db1068e04aa019c04f002637fc09c804d0812269c55f801d06ae04ec0188ca2802721f40058019038600cc0098407038a056c1df83e70126013c00e81c100ce1dcc1428c7480270744027801d0382019c00988ad10fa24fc1f883c70fe208ec4604013809e2254431801d0382004c00c80bf019202e471c8906806700cc55f801d009e070405f803110fa3194142c081047701fc14841d1803a02420e0c78b036e3cd208bc409077d013e08b823b07ba007402783fb1bde07040e88fa28383013c142809b05a2002c00c809307ba0fec6f785e90bc207040df8c0d17b622dc3278c0e850b0fec1678284809f0ffc027429192561fcc46741d1835a0684428404f87ba37bc11d8abf017e013a0e7c08105f904e676c80be8257244445688df058a0bf2081c2c101562402018c031115900b61e68280803b00b40268409005a00741f481d0803b2114016804d080a040c76c812b07d2167400e801302720bdc55f840d096a22b446f811f00620b1464f8c9d0722269c7d4412b9e5200b208bc3ff0099040e016804d07fe2442064c07f0102232c3f98904812f16f438340678016006415e81cf02760a4404a402d805a0f741ac402d882e16f4081812b0bd2002c00e85f3012e0d641f3802d0da2152c08b80c900ce0e4466b4359882e16f408180bf0b3a17a42f085f30df21afc1ac854b1e39105e2de81031e3202fc2ce85e9038617cc1f186fb06b20edc25b854f0a7237ec27843598026070c0e28d81077d073e0e181bf057a073c09d83e70505073e0e181bf07ba0a0c04d412b8476073c2f485f303a233841f385450da2))))) (q (q (q (ReplayFast.packedGroup 6 0x112a1d3c3fb0b3616fc28e8bff016a174427785551ce621ec3b9868f083e0d34728813f05fa392c07684a50a4d0aa605b8a31093e0e9c2cd81a51ce621ec31c8f9b1e4219842bd84ef09822a0403e82a90e7e36dc5978549177d15ee0358ba6874f166c0ad85bf07fa14745ff8c57180a01e434c85d109de15542cd8e7310f61b342c083310a2a3c84289857a83df19a44b240b7946206941ea849f016e2edc739887b01021a1c0f786390a3a2ffc1558dcf083e1a0c04c8e5119021bc464141ef8d162a0205bca31034a0f5424f8e730d0e2edc1ff8f8d0d261cfc3a18db70ee21c4c5408b2f07ee029c0be811b023e2dc40f78b5b01ee1a941be80b7060e2be41d383d915160af41618841158907be6ba8e01057a07ba349c08107fa16fc0ad8e7310f618e462b8f9b1e4217ac2ed86630e42320428886f10d76320a345cbbf0d0b16e405488c28cff36b4154467d893e108c5c8465d814e02a4591461585a6070206ec0a701ba1ca43958db70e2237d459f45f187c201c21cec5970c490a761ce829c8a330b141f782490eaa110227dc38d0da912de5d884b689a713a45df44af8b6229da24fc09108531c2c5e74427823e1862211cdc51ade167c0ac85bd1ce621ec29e80750cfa3bec2c040718b3e35ac0ba803700df100c03780710f1d0a5e789854d1bfd08061f384ca8387146473d404f8b8213ec2d186f50df61ac41d583b101923d7438340338066013c0d6894104021a1c02780330b1616c40e1420188460a5c019804f084e0ffc13d80c501920adc36188af129e23fc0cb8200884f00cc02781ad0cba0a5c73780c50ade17043908f01095e19a43378033009e24b44a0865111a1108e32e82970c2a013c019858b0846109c21485f118562f042b786691cde127c34387b71c2e134a2f8c5db0cba176414b83dd046e00cc4a4804f076e23bc2f881a9108d1976019870b12b518564a084e9006510a614b8033125a1c2c4ad83dd0b4e19d437d4297852e00ca212c5a305f21bd2100c0330b5e10a421282008be3013c214863e89fb168c37c86f5075a19d4337845b056e13f425645e989fe1a7a226c7071ed20eac22685810cba1bea29bc0f706fa375a282c3fd0b8614145514201824e080473485368bc30224046802088871cdc0a7404f809e00ce0198954809f110c4ad804f10fe16ac05f82968aaf170c55183fd1bfe3c4c282c54d0319013e027894e89bb102c3678be689a7250421284270b62134a0e1c4e90385110e019870b01210a5e3878912809f013c42341c3884a109c26987c10b95013e027811b02423c54457404f8886141414b84dd038622bc56384dd052e22bc027870b1295070e282844309ba0a5c0d981c28a5f07dc19d41c3838614bc48a890a8a5f109421485af0a5e1f6c3998f1301e6053c1bb85e083871c3c2d78423084a225c48c86e90b12155c60e8c1908e2070a26ec29710e21374387886489bb214c2e284770e16221223bc5a301710fae2e2800a852f109421485af0a5e1f6c399873d02aa17c40ce8181074a155c2c1887f033a06041f5817f033a02a4484879507b603cc14b814e888700cc26e88ab0b6e04842f487db0e7a06640bf80a91279034e1ed83fd08ed00ee1f485ab0076084401f80d30886185420b45058a0a14a4019855289bb02743438ce10d8600cc2148425084e24f42da852d0fae1c646f884dc8c5703ec315467d8b9a167c3ca8d6f02b239cc03a83308cd70fe46de464f87f23472320cf150a8a33822abc429084a155a315c6a70a1d070e3d38c89038518a67888f18806700cc0358846806700cc49044d187ca140c043817501161342304c7ff0a1517e626f8f188be316dc2f48e691699179e20484ca806717e401985f109be13bc49685e710fe102c026870d12b500ce304854f0aa218ac2f881ab006610a4314884d1072207420584cb07c6209c31fc6a7109118a62f881ab078e00cc21484250c7e252c45189470b3a16f420584cb0e0a04e41f186c3119a23ac03f80f702ca1cfc3e886290a5918fe21184290b2203e462783568c5718242a8854f0be200cc21484250c56214c452881d116606c41c183e90bde132c44883eb0812048c362888d0a660b143ed87a10e8e10441cd82528c57108c0098871103222140d8838308161674265813907820f8c42d886105921a9c07d850f0f9e1e8438e8ec5082118a62da89348c131c342f845578aae1f4c29745f18be218243148865084610a42a78551121a242c4178591034a03e428587cf0e661cec11d8467138e23dc48c83c10bdd18a601985f10c12004c44b46098066108c2148425037e21ec36186090a7a15442c1859f10e2153c429887717fe046c29987d1110a1a8c3e485088c4f394c4e346098c1221ec36180330a7a15442cd854f0c52046c78a88a3113a207431381a5182e1f3a314c429084a18a43138927128e20e429981a50fa61d047c64629885210943e487cf0fa21cec2998929107606947c646278b2e108c21486a30a11182643d86c3037e00cc2118429084a22cc5ff853d0aa2046c2c1894b0a9e2544426853301f21f4c2e9850a8c0f16742e845ff8fa21f222f9c54f11c117c62f88913128239cc34384ef09be00cc21284270be6227449884b90a3a1ba4435809f02a6165c26b87c30e82155c2da89290a9620cc49381a508cd) (q (ReplayFast.packedGroup 6 0x1caa0f6c1ed0eb90aa627082a88a6f0f3429b4227870a089a288c3f90a211e1e1458f848ee7067c71941cf8212073a197c24b065d19de1678af08ae306543f844ff87a2224a213c58b1b6503861f480e085130fbc1f88a52809f1c3c02741d187c60edc37c404f8d721c3c144804f03a22c3c4ca8a4d0b0e114c58383f5084d0a263878b7f09fe074402789bb0b0e114c1fb85b30c32172c08f87e71b6e0a2227fc04f14d50a2652f854916c1013e387804f0ae2013c33b804f051213fc0e8896d0e1616c4571876b8b961fb4392808305821a52027cac716fe26ec0e88ce1013a1b2c790804f170a027434384530b0e16c42e587e70fd6385c39c82a9013e079c08d8a1516ca2e2c1b98aca83a31c3c08487a31d5a06cc4d98995131626d40e88ac713791d7658a82c115c107b616282c9159d00f60f6803d00720842135c3d907fe3adc135841a8eb3044c66e41098512373c084401d9db216ac00e46bb89d20bbe3858bc4821304243f9875d0eb2080a084c28902123bfa00ec01d0d750aa62d88e2c8213042414480bd07fa170c0ad8a5907b20ae422987050d96196c17783fd02b60f6420d8c5705511d8638589d68ebf0ffc064475d9d720a223adc70b1669042614481090b8e13cc2608aa30baa32a215ccf9b05711d66385806913ad1d5e0e18b5e8eab1ad44e742038e162b2200ac2cf0c06080c00a400180022f843348f968e6f1a9c53f47338b162f4228bc9ef01822b0211fc5c10a2d089e1b9837d152d085e0ec823e8427010c10b82270426362a10bcd97042e36122eec68b0bb91cbe05380ab12f11cae2d987bd01a919de3858b808b4b086c3e08c368ae31c2c5c344ff8e162c5a25dc70b16850c3e2c58e2f097502c624280b104850a2614482978fe60a2e387830e851304242e382890e1e1ae418785a3009e04e433886770192102427984fe851304242e384c109e61c3c18785c1052e3e64145828909fe30842d28f1a85170c3c57684c102b22b1c76c857105150a5e3878453061e0424395829707ce17040ac85ab1db2160418d81768513056c04e85a5051107be39381ef0ded04562ea8114851729ac14587288e572d045c58a150d6a2d92187c70b17310a2e2d987bc8513056c1ef809d19c21e9c2058beb0d962c2c7548bf7049e196c145830f05111ca658a80d514d513fe05e84ff19511c762748b8489ff1c7427f8a668e3b02a40558a4c8bbb0f7c6e845718b8219c433b85a50a4a3972188c5710f650a2618882888bb70b141658a94896b169c25a4501895a04aa27fc0a716210a5e1f3857109fe1be414b86fa82bb057428041178496045a177c6c70bb60bbc71185248bb717642ee85db05de3a1220bc67108de105a330c66100f2123a380cf9b0e0d1bd63bd835c8d7313b45bf469386e62a82187c3b9061d0d76172835c8d1719e433981288c7b1a8c28644c189d213b45d644bd9b3a11ac2328d98862f021c38e42978cee1afa09ac5c3080e36ec0c6813108bd04260848e61021204d40d08e3d02e31c2c54241358f4604260ad85c31e8639941f28db1062e101c1258dbb031a02cc14b8135011604240b8803d05160efc6bb8d06862f13041fe8e6507ca106c07385c307fa06340988f8302b6042425e8c57062e304a260c1b7036626ea0e7c17d1b9e00440be84c107fe28ac05b87f30c7a073a269ced11c49130605b81390b461f2a08ac0bd195100460be80b71e2606fc26040058022001408a44d18d86070a260c0b70b5605f472b8c2a85f3134c5e6417d82fa0be45c8819f15010be60be872905f206ac0d8896a85f328440d289b682fb02dc0be8b9109a22a041f884c10e9a36dc3a0879905f228c41e387f30d262be4208843f06f22f1c7418b5a8c530ddc07b8f2489a32e440be80b70d72167409c8ac70c1a1a4c57c8a3107820f8c5ad8413178e27440358551174d104e1bc843f01ea1d041d08be485f302dc0be86290d7105f635c80b717222edc5df848509c605f45188081068e16543a287410e4a1c9c3cd841309462cbc334859d0b7a179c78d86f507c60f9c347868d16b62be417c837908822f1c1d080f482fb0fa42de85e70d1605f4597429d880e01320bec70107d22b1c2f78a8116e2029c4e883ef023e134414e817c8e030e0c4e8429d8ea236dc36187750f320a743804729958e02da146c76b07860fbc124828d0cb11c7604580208397072c0e6803285770d3c15d46f181f6053a36ac69b01da115235dc6770ce204a20e7cb2f14622edc0e78a808d7302443878b908d271a4c57c46b585c20d9c07a469f965e0b0457c463d965e0b0c562434f869e1a7431e469385922e42345cb2f058a2e420e7c1a109da073a342c1950d0919f60078ea4895f16cc2574033800600ca32ecf7d0e99175e32e8a4f015629da2bdcf331e7d14be2978083010227d2297caeb00fe287205bc0b7179d149e268817d0d861d446db842f0eea1e6414ec687053913461f8836b023e05f43a8874f1b6e1dd43c487990a5d02de38680b689832efc5f88a80874f167c268428987be1e4416d828885532ed45fb40338066175a001c033000501c61f28070816f02dc4e840dd8102065406e40b78cfa2e4424f80b71462069415483a70af615445408bbf178e16e405484670e7e36dc128817f00d22dc408d8ac5075b0b441c58841075a) (ReplayFast.packedGroup 6 0x13c00c83db07fa056c04e8ce10f4e039c31c8633096d00665c483fd02b6171404e8ce11e2a039c7c18639069a00640048e5104d60412027c04f03521f82027c4a1009e02e42d785870f9e1f8423f87410fd20bbc2e540b9979e28c457c866d0ca22efa027c4c10b8e128424f85af0b0e172c3f484a1002a0f6404e8ce10c720ff40ad81df096e0ee45fb4015835e013c00a8a6b035e013c00a85b31db219a42c384ed186e37fc3f4807d128a1bc200ac1b30942130400a85870b5602e42d685cb0fd21c4476c86691e52171c53d896500fa395c1084015894200442c385ab017216b426085cb0fce36dc090861907ea18bc04f83ff1db23ca430983e902b2099c2ea80150d02197c32d8f3105760312027c04f02e20bbc25084290b66161c2e587e71b6e1c2c41f8bc4835f1e7412381af14d6128450a8b910d7204842d981550b0e172c45386190fce2d041d28e830855091e3dc84a1073e12842c485c30ed213842d987ed048e3a0c26487a10e9a1d043c8847f054e2bda123c50b048d1da609085b30b0e172c30c87e7073236dc3b4883f144d1da62c385cb0fd21d043f789c708fe3a0c57b45c3894216242d9858714622be423f87410fd2170c2e545898ed20e7e540858913c616bc2c385cb114e1f9c3f48a5b0e82174c741839e8ed3161c2e3852b039e1da41af87ed085a091e27087b30e861ce412380f716a51da609085b306be172c30c87e907320fdc1fa87410f460cd43d48c070ed11e8e1c38dcf0f451e763dc879d05151ee60d4819d13c51e763ce84a10f7210a23f7c5870b961fa43a088a708fe2b5a3dcc7cf02e20bbc3dc47e18e1628da3dcc5af0b0e172c3f387e91b6e1d0423f883f0f711e762e38e8b0f391ece27085870fda18945a947a9866a189459d47a19cf62db23cec4a108521e74177c4e105dd077e3a0870b03bd1e760b881210b0e18641fb8dcf0eb51e2e07b879c86ab0d5436988348ed71c2c5aa41798f9a054c0bc46f58d5228ca357c72117290e7e4f1839f14f91a265708a3d170918ee2e2840b18a909366028019849a006434c4623870e1f82310c3990501170e2708bbe885716bc2c38b8b09ee1a242428b8484f717142058f831e2a1e9c0ad83dd04f614ac319842a8a170d7c29541df96be18ec51b412f83aa0f7c3fb824d080a0b940ad8e2303c2077c22d812f17ba1bd40f3439f82a613dc4e380c101f20e7a24bc6a714650c86172838903aa0c844ea8620873f142c1cf84968b6303ec311455782461b142984247833a091a250c03501c20c3e3878b7e81c300d4070830f0b6212842ab87608b630c3c0708035035a25a2187c1b301c3038401a89c881c3038401a870b0212170c57787b30f5228845d984c1175a0f442d8830e81c300d4539870b08a62dac2d98e7b0e9a1d043d981090d5e288479c8aee806b03842e18035080e33842a2818c8ebb1c3c50a46f18e1e2e12251c70f15c1068e1b286f081c30384251897c81c3128c07081a31376171c3b087bb1d15038625180350b8e1704204810909da3e2438287610d1a1a3c27980e101322f6463e47578e1e26ea2d2c99108fe25ba0aec15d081d128e0d98109006a171c25185c108123e243828a4b02e21a3434784c109e6020c07087a08947042401a85c70b8210247c487050d1a1a3c2d2878701c2128a2d2c0350b8e13cc26085c108121c143618453021216943ab87bb0132020c63e47578eae1cce1eb806904060e3424945a5806a171c27984c11f12102408487cf0f760f742d2841d01520aac65446c181021cca154c71905511726525866d15090aa605482a88b4b0264279875d18f910062008e988b13138453d41d18b563b642f181d08947128c2c1c70f14d5128e0d78453094616cc2c3870f035e13fe35c85ca894716cc251437b803e0dec36044a38fce1fa46db87411cf61e42027c19d02e100d602780351cca1eec0d98760894306840d9897681a706b44b14035806a2c7c2e0804f006a161c06980bf08ee16ac4cd81090f1613b44fe84a31655034e3ad8035809e00d42af85830ab6161c2c485c90b8239bc05f86af0d0e034c53a884f175d00d60278109006a1f7c05f85ab15de28840818bac806b013c22985c10b4a11dc05f85ab0fde00d43b58a26806b0b04041824908fe040c1e884ff0e8a19a43b68bc104c61a844e6847f0e821fa43a187130e8a1c9c04184ed00d201ac61b84a30aca2dbc250853700691fbe05f85ab0b8211dc0848af7132227e43e4c4ed0102128e07c8733018215942b187450e861c9c3e684a28b4b013c2e08e6f0d0e04242d281c502e21f243f780e713722c7416b47ef82121a0c04184ed0b8e02646f38ada8f9307140b882c109da0ffc2e0881512011ee63858a288b4b1f24276870b15ea16c405585a48947128c3dc850c8ed713b42d8876a8fdb138451347e395ee1ad456e47b98cd21ee23efc70b1775021623f8085155d1f762d885ca8f9f1c2c57f47578b661c2c3ab8b768f931c2c4c947c38e162b623ddc5ab017d034e2e180d28d5f160c05f86ae81a7155c06987e28f671ecc2d58bba8f731a845e047b3817e2eea3d4c47717751e9604189d88f472c1431d89fc8ccb199424747a1813231f23c8c33508fe2b72104c37d04111e3e71d8c7c8f17020404189f08ebb020404189f28ccb19941df472b8342))) (q (q (ReplayFast.packedGroup 6 0x34c149800b1502000c248840d002a07144c6400381a609cc149800b150210a45db8e8307ae169c2108c2b0cd21a840088a3115f2162c2d989d1178e2efc01780028017002c24880348017002c1d4402f8b66152427287bc80070f4412483f702aa03e424c873f0e8a1d0c6db876d0f9a060c0c08e7b0a1e143405680af023a15ac27c81010bf60b8c0de87ab000615f4017826880170a4c005827289770b0476b400b834212842e0800b02120fdc2d987cf1dfe2cfc05382490582317a1d4c29301a629cc2e0800b02e105ae2a4874d0e8205ac70f429384e6034c2c1870f05250c9605e8bf48527171c3c38e831716161438e872a833b1014348870282170674085427384e62c12085c10b107d09ce0698273133610341498015163d0a4e3ad87f30525042e085847e840b0814700429387fe0c92139c70f162909c613982710525034e1d480d3133612ec00c8b1e89771714005875a896b1f1479f43a981a61c3c2e38b010752265400c8b0e82ef18dc11e4103810201fc56940d3820605dc38784bb01a6073c2d7809d0d0e13244cf89630b161c2c4d583eb134a268c24284b4899312ec0ef87f3097f1c2c5af410382ee132425f84c90b8a05dc38781df0996002c3b584dd02061f0a26ec70b1415132e56889ff02062cf2264c1770e1e12ee0738ac7097512fe4c48963020626920d9c6a31409034e0d980d287530a343c3424d83ba25d20bbc1770b8a102c0ad83a90212093225ac4b50f8211fa25ac4e9015613621d4c40b064b0f5c192841c86bb16944e441778b8a102c0ad85c70f4e3c547c1863b180a296403c878707c629e409f84a10b4e14ea070c0e10b521e542828176864b298c16b423f864a0bf209bc40b075208fc26e86cf026e0d741c4877a893f13a45a9449b958e077a24ac4e9144d09361268f1488ff13a43ee43db82b6102c04e8ce10f4e0f6c78a447d85c20fcc32c84be843f087c65a43db8c662c4a11dc5750af20f6c7b44211824608ea0a7c0f7029e0844123423b81ee08ec36285b504d608461088734889b047c1b98c0682d30fb41e2841102d21e6a132c26509fa19bc33a86ab095a0ada0b4c15302d10a361f1860c82d303dc170816884cb1ff427e84250d62098634782b684b31d045be81650ac20a32095c12b0cde19d428085250d5a17a2095c5a716661ff425a86b30d1e04aa0b4c77d0e8205a40b28303060e1584130825904c9111e3a98ed6884719bc33a845a81870e0c06143db8a3e1c1201ec3e90b563bb401e417982f215221c8caa71ca60e42175c4f70c7d00c6018809105d60f6c211842b97fe151443d44239cce167c1ed85bb0ba2153c27844018e5e265c054897287b727241ed85990a7a154427843db837e02dc03a8e670a3a027c4eb86e912de054c4e784f70b1a39cc34389cd1db612142da86dc874b25840ca897086eb13dc31e43698e1a275a1a0c5b51e450bae018834105d626ec4eb81ab158e25ba1a0cecf00610afe3838705157618e47cd86d10a723d720c2c3e3099502c605883691c7d02c64c083751339011622d81408063024402281bf008a02c44dd8991139216741a0899b057e0fbc0c2896f006211f433483790df60f8c4d441858b7a16741f48ed91e5217bc2f186130d02196c217818508990d064c883c51392179c04b83e307d22734346868f135225bc2d28bd90b2a1d1439382c912ca104c3348425139d061629c872081bb046c3cf8de503cd02c61a08045133626ec4e480dd07ce16742de835b1e522b1c13386fb0c2625f433880a706da0b144e489cd1db6152405887511b6e14943ba879913a207dc0c240dd933625bc2ca89bb07ce167409c86fb12fa19a416285f901b90d06022826d87ce179a041c39708020e52022c9d313920bbc022868313ae26443368083068225f4136859f07b630b4656839f81522732136c09917aa3202022c9c900ea275c2c983d912de3e3404087430f9a0e7c4be815b07fa16fc28e8bff1f06027c20e841b057a19fc26f84eb0ba2270c2cc854f139e27440ab86a309ee0efc1368509030e01121cfc9d712de3e3439f8db71b9e266c2a489cc868312e457e407590f616f473981590b3e35bc211853d00ea3caa177c9d705d71c344dd42bb82b20f9408b41df8366006418784a104f6077c2e284770f95077e00c8a2104f614ac1af80190942162c15d813d05d6077c12380190942171c2168b4e85d7073c5388b69013214bc08f8c6c8577162c1af8387176e29cc5a7828b8242091a13dc0190fbd09ae1b282478f161892108c55d0e3d077e091812114c100ce223844900650416082873e835f0ddc1e1841080331c3c00c41799b7202e61e283ef05d5006600a8019158e02e200cc1af0032161c2508a1517222b840d485af02f106be05c8019002a128450a8b910b5e04e42d18b8b09da1b020c4c49b092a18220bcc47f0e821fa427f40b98516006600a815b07fa00641ee80b91712290476c8f291e2637fc7a986131d821a040c4865f077e0d040a840b98366128400c8015017209ea082c7d11ba502e60e785af19c21b0c2e28477013a0ff42c380b9145a13b461b87e70fd21f442e98645092e046c0918a0903ce0cd4406877b0bbd02e60e785af0b8a11dc2c384ed186e02043e488a70fd22d5c3a0880d00d2145a027c73f02f21d0a00cc0150942) (ReplayFast.packedGroup 6 0x11fc5e2402785e2006407387e1013a1a1c3ad8027114201243e781a9039d01261f982e1079a054c79f807f04920b0439f8745140e1dc43b6856b0dd61bb425d829904c6027c05180a5037607cc0f381cb0236038a013c2f10032039c3f084530ec202dc2d786bb114d00660c08019004e38f473040278032373c0c080190fe6171c26084f3022900661ff818104760f7417880190a56009c73085ab1e523b640ba8dff02a20efc32f80730ace0e4a013c3dd0b8e114c74585ab1e52395c0ba40198092006408580bf13c6292c47981810f76004479486a112fa16c4532811d051e29ec0cb8a7d03ea1aac3478287004e027c15a82d100a701a452140278d8a048c1b283cb00a611fc2af855d0aae1f4c3eb87db0fa21df438c8747100a3bcc0f184d5043a06e437381cd0892009a029c6c507961f9c3f487eb1c2e1b8c3e8877d0e2e06e414885351de6078c3738053039a009a08cc74f1b6e1f543f383630aad02fe00c804903020cd40ed81191462289c05f8eff04a2169c343875105522882085c0190092060408589e3149629943dd8011027a25f409180bd14a617545f481d0821700640248181066a076c08581198f760042085c9fd146227e405f81c50b4e288200cc0490302114c085801913c623cc79480110d4225f42d8819704ca29f201ec5c70339006608584530092060417885c7023200440e0803d033a264400c8aee8383273400c812106fa2eb413281c1177900f60c08f291db2184c178803d07fe08ec1ee85c709d20674279861d1866178c02180c50d5615640e4834309262ae400c8986833b114c13285528233171c24a820309e6288404c878e8217012408589e303023ca476c82f1032e19bc211819d122a3d02085c453023a02f402481810baa042c0088a3082170ffc11d83dd05e2171c08586871cde03142b786cd18563c0408c842308de197c26084f31da21274661852305ae1b9464c8cc705f608e4021410b84262bcc47e810a8427084c274810a84272734593862f07ee0b04223410b8216157c15684d913361f1c39e829282171cac085899a809301245258f3f0e821fa42c5847f14f501260c085b3009216cc1098255017e168c2d387e309820382109c1db110e084a12acbbf16e22be42bd8250842716cc0ed80e115b90126024818105e2080c2e384f30982114c2c582f1042609540708af884ab0bac0708af68427114c1ff823b07ba168c6158f010d621aac2f18559067212b4062825506860ecc1598493013e0af43058a350ece084c546420387fe08ec1ee85a70842099433a866f18561afc15b8e4f05463c1a024c20303020bc415c827b023a012452588f301c109ee2c585c70bae09ea15cc3ff017e3bfc2d182b908de196c5e0427b8d3e0be43b38af88093076c586804915b9080e0c083dd1e0e0bd416b41c18b0a125c07d8442830305c40e087610d76068413d85b3114e1f8452880f317f6228430a8180838305c40d083ff0f9e1d841b387e106ea1d6c1d4801100d2080c16881c103b622821d4c1a10b66114c2e088a109a21c121bac3670fc2068406a80a707ee1d443ba84bb0d0e031477f86bb0d860044090833f0aba18621b3c5b30d7603821b1c55d08fd07961e1899882e73b840f2817286bb19842c0434f8cea19bc29243058e1e2d020efc2eb139d06a63b088a10fc206a42c581de85d30df40a741df824609aa0cbc97d003229ca09bc3f703bd03267c4868d019101260cb8136805300a402442e38b6a3722157c58f06e90ab62dc884e803b0f9400e42978b223e92149c199107d0a362c786f484770ec411d401989220062134c3c7082500760ac801c84ab0ee41a742378152199a118c0a9170d078e1e581c903c507d61f48ed90cde08da0f1c3630609077e17089fa83a30fcc17085af06ce1b1423e833b0ad61e320dec3c70592104a0c1c3ff0462398209bc57b19790056172844a80171e944ef8a4680070bc400180150016373c3ab400b826e005414b800a826f00541788dcf000502b62ae8e6c802b04dc00a827b0ec1005609b82f100060f8c00a82e51bee102411d8f310eae07440ef4015826e128400a82f1000602b40e8861d0d5d02b60ef80ad12fa16cc47d85cb0fd21d041ae413785e2000c2e381370f0e1ccc3b0418180d2080a09bc2f100063a0c2e3812b0aa504762d784ae8093012410a8bf903e904067478b2481c312d421340ad8b16161c4b44085845608b46954035977a03e45134015810a005429482f1000602b41eb840702b6027467082a3006902be1748128815b171c3ab8787051a126a042c0150a520bc4001840702b6171c042809d19c21a3c3d382ad096e0f8c3c3408585e2000c2038652806b1a3c25b4015802a128400881df13a1005600a803507d602da01ac015010a02bc01a82f1000602d405983d7080e056c4398eff026e02b434682ad05561d7c2fa81e304061aec12a40af810a00541eb80e1039e0bc400184df006a027c43987cf04060b1c48087e0815b0abc7358c2e810b00541eb82f10006169c55186f907ae101c0ad841b1e2e107201acaa3002b05f42e38787051a1282001c003002a14a42e3842d0ec100be1e88084802b0a4c1eb864f000609cc06980150a5204f409080bd014e326a00ac1710a52171c216400b80320c3a001c00b01a62a040d081cf04e6)) (q (ReplayFast.packedGroup 6 0x2c7c0c38a72839b1c345dd81cd078e000c0d8818308a62dac2a58bb3089a1ad453981df00e507365db8003039a29cc205815b030616f41c1816103621c3404e8ce117761b0c2ce8139030a2bbc04c807300fe0b2407b82eb029e076c5d9811b07de064458f82ab0cc20cc463441cd8306000c0e68bb30aa201ac5ce41df881606120edc3c70c5107463868bba839f16f41da824b049e1c0465c41cd81f2030a0e5c70d1509072603980fb145907161ef8320829f053c2ad82468383167443341bb87c235ac07187a70a9a3c5200cc653003106e63008e72836f069c1e38880802b0e2400a41ad82b60a84173845e835337347b58ee28297008c0a58ccf199906862e48a72833b27e46f38a20833704840918a64832f275c4e689b112fa25bc32e825083170d9417086a91021034e25c809080e7062c0398a5b02b616fc0698b5f0b3a06045a088e117fe147461c84c50c0e152c29d807908de129c2474181935206c40c5807314b6034c5af8383081a102c1008f150f4e02746708ad70e9224e470540d3831601cc52d818101a628220c0c18116b6062c0398a5b0e1a2d045ff851d032e39cc08d809f0d0e066c2a88b5316920b8c79d8666833705844d486ef16ae1af408986a301f20b520cbc18b0d8621ea0c0c18b00e6296c386842b1681034e25c819680e7034c5048195031606045ad80730a962d5a039c18116b6034c504807316820f1c2298b3b06da09744d441978e1a2d020c0c0731682034c504818b0b7a06043a68741068e2d3c3bf80d314121d343a08347169e1d3c3ea87510e32062c2de84ef16a62d2405481970d0e10bc19586c31676049c148418180e606045a041978ea21c6411b8b528063029c1fb817118a212ea001c0030061062e0018b5c8313000c4c2418380062ee2039c00316ba39cc34381bf16be21ec0c18ad71d6e0b4c039418396a6000c0698a090b2e05c43a287270e7e385c6db8b5d0b7a02a41288c4b16762d3c367859b16b6174433384ef169105761e8825a81a7000c5ae859f0b7a034c76c818316b637fc48a831b02b9061e1b5811f07e20b1405385268307000c5ae8075168226a406983e90bde2cec2f38b0507e2060c19e87510e9e36dc3ba87890f320b1405381f704a5034e0018b5d00ea034c5a04183833226a20c0c77316a505c60ca8f3882a305442414155942a066c4f141518aa2270204dc5bd0136174209bc70d146d04761258ad51bd9046635b82e50712077412683270782131a08ac6cb1df9013e07c859109ee16dc0aa804f0312064c060410b878e15c2084c4091971039e68d80d118ed038e2cf871480b301643d640e181c2295c3518a5c81c31a9439b40d581aa2b0c3528a9a81ab1a8c3538a9e81a71c345af40c5959202fe3868ab0815b062c0c683ab1859029616283ef033e300c65e409180060242051c24b07be0d6421c828280930f7c0ea81ff0d160c3201ec2c9149500b61648990804f0f640ad811704960b3c7448ce109a614fa00cc393083d000e01e8027005a000c00c85c70f0e0c142c1875d036e0f8c069809d0c1a162c1e386f10d1a1a3c1878281076e02040f78744804f009c01ec02d0006171c3c38ac70b05009e01680030032171c3c383050b061d741f180d3013a18340d6868d0d1e0c3c1db80810dee19a40138003170900b6001801900920c12001c0a3005a00f40c180028147028c0b8803d805a0f5c00c803c814700b4024c1a1000500f62d080d2805b00f4016801914b60fac24d89a8805b00b46e78019005a00f41ee80490f7600444d480a309260e2c0d085b316a62cec08c829281470064039c9a900d22a72024c0490032282424f85b301c100b601e801904e600b43f98b4f09da161c395402d803209cc06a8db70fce1d443ba874d0e82029c1fb803d0b66012479f84bb14121a1c3dd8011018a127c4d486c30059012600c8ad6807b006425f402d815a30da013c5870c86253423f401d86c2079200cc01d0b8e00643c38ac7004e1d740d681cf0b16128c79f87410fd211fc37840278b5e00642e38787003a2b1c3ae858b035a009c3f9830f09da2f2401640278b5e00642e38787003a2b1c024875c803b171c00c878700e63ca476c8613004e102400e80c902f9007601384090b8e00643c380731e523b64309858303421c3c0ed8b65007a092c3388261003900f638e85c70f0e3b643348583034216cc01e830f0b0e27b4344403d8b8e00f43c340278032028c0be81cf08a607b416c85830e1e009c58a80a70649028e00c85830b8e1e1c05187f3061e13b42c3870f0e562c52051c5c700321e1c0398ed90b06068438781db09461ca458a8b65038a1d4405383f7061e1dd421184bb0d0e3962039c0190eba171c2c181a10b661e1c03987f3061e130401687410fd2109a039c5b300931c3c38e80e10945009e2c181550e1e2d942518729026e2c5200cc2f107fe00640ad80e719c2027431c80271e2a1e9c1a8804907ba14ac78383db077e061c0848e51178101260d687e0804f006401383eb0936012403984a113a101ce00c802707d60f74670809d0c72056c1ff85290e42302436886970d3a2f041df868104de3c1a024c019004e0fac24d85c508ee0bc4073845312de077c4e840278032009c02487cf07b20b3c75f404980320bc407387e10b163cfc3a087e90e16) (ReplayFast.packedGroup 6 0x286409380ff1b9603cc0ae83d702da08340d6865282db0ff40ad8515047d057603981811432082407f8dcb01ee270a093c09100fa029c5d58209030228647c68b9c81df155407f820903022864093846701de3e345cd40ef80fa02447a180ef07ae07d2093c0ef07ae024403e80030aaa3d0c0fa40ff812201f40538baa81df024403e80a703021af407f811302d901f604881bf1386082404881811432049c1e6839d062603dc1be8ba502ca01f40ae8ae707b203bc58d83fb059e092c6bc8be10506071c13f82df06061e04396854b042903be4e1820903022864093839d06262e941be80f714da02441fb80ef0a962ea2093cb49012206fc0938a6d030228641048bab1b9603cc1eb809104762d9c17283870eee21ea11dc9c307ea060450c82091756372c07983d70122119c08f837310f61b0c11d8e7b0e9e1e2419d82df0eee0e340348ab4847716e45cf41278cd6024443d8e730c7206fc5b38a6d163a152c7238e41016e04f40938cf70dbe33d2105c1bf0121082604881bf041629b4104820117421cfc6db80b70526270a104c20b138608243a1873907fe094c5a583d70cd6106c5b3835f0475094e1058a6d1746060450c83d513861d0c3e680f9089a0abc5b38453016d08ee0c08a1914de2e9408f8aca8417082439f809117fe21ec105854509e2026a105ce730d0e21ec361851d013e2ffc08d859b0a7a151426f80b70ad22d141eb866b03e9075616981d50645082610587430e72024410481bf0429082610587430e7202440c08a190b2e270c5d3837d04120a2c08d8bff14d908560488181143227145d48209023604845ff8a6e841702440c08a190e861c4c2298b670d6a082c29b854b137d082e048818114321ad435086a51872152c5d242018a9602420b6c16d19b904ce040813283b70fd42b8418182d200bc5bc416980ea0242017c02f16321c34048816904a62eac4e185ed080a102c5b3818714d905a67878a1902d200bc1298091081a1fcc10a817d03b60fbc1058ae504021d343cd8cbd088229b41bc840b030a060210ac02f16320b142298b6706da00bc5848a19078e094c208879b040305a43f98ae50e82094c10a843f03023a0c5d14169840205a450c809114da102c0268f0e840308ec018416984022d9c017803104ae05a41a387450e4a020412982c50d2a2e8212bc09106b600bc1298091081a10140c2818104162c64572837904bd08061e3825307da0db40ed82c508221e6c3a083470061076e0178b1882d31c3458d402f8812024401785ed1e1d00be50c81691756024420481851692080401783f104a60de422087991b6e1dcc5d0416982d2137c017820104a60b2403f867f01522e820b4c70d01223c645d5402f881202442de820104ae094c38387050c721a345368de90e1a2eac14e818514322d2413483791746270c0b4842503b62d9c33483a3084600bc018420195ca024420482011e1d095616d83a705b9094e0d889c2849f093c36986df19dd093e67686d919e1076e6f481da81ff03cc6e280fe8247048c1b58c06829738ec50140238046051c0a542498242047c552424786de2cda11dc19f0e1a02445d58247143217b40018409080a08ec58c424787e20f1c2b88ba0835b06b415087f7001108ee0c38b6683eb0ff42df815b0b36168415f40a78b7e056c2ce8bff11c213142e881f5094e029a102c2e507f2081211cc6a308ce1cfc3a187710dc61c5c17b822d0dcd08de1eb862283ff07fc03942298e1a2e1206ecf1500aa1e9a00ec01d01ba0a120edc07f03b501ee03d83be843f27dc29b407980f20cc210ac1530786085210ec37d00e5085603f8258842738d471b42038d4e28ba0ffc6a50d4e2f2a0fbc031151a19b456441c980e603dc0e441f58b9e14ea0f9c38918b10286050877b0e1107be0f18a2683db07b465f8215197507b6114821e83cb2ce402141e385120f1c20887990f3636dc3a0835714fa2cac2a48bbc83bf0e0c34941d181623b7c4cf41cd87562f0a0c1c18308da12f20aac155034e064c53541af8e1a2b220c1c4bd08d2118c6cd414f8ae63d52053c5bf0c0e17cc2784031835e2dfc001818300ea28840188073034a029a09dc5ff1ba500c60d78b7f030600c428e809f17fe046c43d86c30b7a39bc34383ff07ae2c74329866b0b42106c55c82bd16d62c7c1af829a814f06bc5bf818300622ffc08d8075144206fc5dd85970006029c1358b6a814f06bc5bf818300622ffc08d8075144221ec361800308a62edc1be814e8063060c0d78b7f00ea288443d86c3037e2eec0018a73032600c4039839d0e7e1b8c09d8b6b08a62edc2db812105d100c60d78b7f000600c458f8873039900c653981d1014e000c0c181af16fe01d4510819310f61b0c2de8e6f0d0e00c421a8b6a83a306bc5bf83d707fe0af41618419071a2ae2018c183035e2dfc03a8a21037e2eec2cb85bd1cde1a1c0188aef000635d416981cd80d22ae20d7c0030306073451081df176e074458f83ef035e01cc1c181bb14e62d34052874f07360f141e4878904a62bbc5dd835b16d506be0c181cd14420f0c0e88b1f03be2edc0018377014a29cc16281b107de06bc3cd85d3158e2eec035828d173a15445d941d1839a28840c184090bda07420efc1df08a62daa0efc1cd1442000c0d881830e1a2eec1f485e7158e)))) (q (q (ReplayFast.packedGroup 6 0x273c019801d136209944cd80ab0a3100ce2a88268805327344be8029004e26ec048800305de1fcc4c8845313620db40bc899b081204547c481090d1a04ac2f6834f084a01cc3aa896e80530244001802909de009c0488f1905dd00a62aa89cd12fa16e401389bb07e2024400182ef122a026c3f9896f09be08ec4c8802d00fe3912013c06113a2024403a896f0006166c0df8e7310f6275c34386c3005214f428e8bff09be027c022811b139a009c2b48c29132100a6048807512de06fc4eb85970dd221ec3618e730d0e01844e88153108625f401480490b6e264436481710f5e266c39f8743095a36dc70b87d10f9a273411d85f7123605fc1d08125042a15444e784f706821a8c157852d0c0a121c24480fd0065018610089cf012201d44b7800308a626c435a807307ae07d4024c091037e01d44b78029132201fc0cb40458b7a166c0ad840b013a338431c87650b021a6c29c8a591e4211542898c57098500a6001859b0b7a174427780290ce619e402280611ce6373c024406180061fcc177402980061fcc0148dcf05dd00a601480030fe60bbc73980499576073c2de859b07fe21ec1ec8f0b1d6e106c16986390a8a037c1c985dd00c100a62de80030b3617446d88453065605042aa86c9005212cc1e9843b077a12b432484011cce2fb2014c1410d921b3400185bd0656114c3168257080a36c42cd8029095a011432680bd0802122c261804907b23adc17a841b04ea032c1a581ed0749012620080bd00ca09fc4e6402982821b2436680030b7a0cac229862d04ae0cb46d885f706a60a3c6e780650196012419781fd03b23a3c4e682cd03ae043c0c1802f1b8633646a18d131a0a0c040144061817a0afc0128f9b00c23e7a032c0031b623aaa02dc3ab00c901461408d7b0265001600280690269001604880bf000a012c1ad8ac88047044c0b64005811e035c04884ef0006012c0288005036206940cc8a15074e050a002c09100a2012c12582bd000a008c2df805a80470e5400280c702ba3292002c395011e035c0488051009613bc15e8005004602c420380b50166028c75480e705d9008e04780d70122014402584ef00060e9c7478d2302860574240854f19e602141244005811e035c04880510096092c15e809516063a3c69180b107ca393418b84ef0006008c2a880048163035c047810b01210256058808f01ae02440258051074e101c05985bf09de0af40c6809501cf153c0044095812a039a09ac987059626ea06bc15d072a035a085c4ef0cfa042a047c08f00d6000a047c18902ba0e5404780d781ae036c694408f872a057415e8145009636c42e683950caa01442cd815d011e12cc2548191080e04d417e4191818e3aac65282ff005d016e203805b0321051606b80e6816302c40a282cb03a10516058814515420d9454c41459dbe091a0a1ca6b0596290a085c2bd09de012c755805102160b2c5c28a6b142a2d9401883f504a215c43a683c10e2237b4334813282170144025814300622aa44f78a43157a0fb4085414384da2ab44f48a3b15662a8455583d503b5032e32a802e818f031c5c280a914d5031e1658abd0152290a02ec273038e06544f740518bb60832025c04b05960b1c570404b951a0b24558402f805e34d412e8d3c805f09840178d30808713bc048402b8196017402184751ac2012c23d8d5f00a23594063802b0bfa150c0018723092208d2063ccff019e031c0a48145190e0a4465b40cb84c601446b2822f1aba0dfc10781f90195015605e80bb00aa2ffa021c233008501760288d6504c2358402e80511aca096c021802f1abe050c259823c828701446b2802f1abe000c21e814284c735a402886d91ac9017602e8cf880a308cc02180511ac2120412e8d5f0c1e08f664380cf19fd08d6707826e8467036467f41438286337a028c4790466010c13180511e96357a119c80301970a4c65b4051841e0ccc67c8479047a08d46a982991ad201443b18ee9066e098c0658d5f196e08cc22c843719bd08f6715823c853311e40124293818e33fa148ccdf0a9a33e212fcda704be3692146c4cd0f2e07ec3c141718b2e06545668170831301b403581888517056c144c5c504b10a1e2f58bf2815f116c05742599e2a027467087a704b20d72142c87b0121052e04c814a850716f4048427f8306329a13dc62117e109ce0e38a42841b0834558426f88ba31aa017c46b005d01b6036802e84d713ac017426989ce00ba131c469005d0986232802e84bf118c017425d88c200ba12dc46d005d071e323802e834f38d40e34123834e048a102c387040906f60c9844c835706ac0de41d5871a075212cc5470da907060e08090822b170408a4185830a02420e8c37706d62a5a058c0b103a2260a12bc17d037e02da129c4db0aca135a11fc6650b0101ae035802e84770e7c4be42158cce00ba0a5c68300160684640402d805a26ea081c1030295083616582c31629082653581211721077e2ce809081df3b6407741c78a0e1cc41584183888a00ba0c0cce7029234ba0b6c6bd00360354673415d82ba0e141c08371135905760ef8a48824f120c0c1802e820b10cc01740ff8a6a158c299407d820a271a017c02f00fa2de2077ce11022501f603e8181143206944e1407d812203bc2a5809101de166403e851d17fe16fc1fe82090302) (q (ReplayFast.packedGroup 6 0x6601080470032049c02180948033011c1078163011201dc02184b3094a12c405a803f01ca059c3c98019005e0b74015402f841e1dbc0e683b107be14ec1cb818d1d563b8a015c20f00be00aa00cc20f02c601dc0728043007e12c406b806313c200bc20f816d003100be0b180770962035c4f08043007e059c07280b5094a022401780710776160429c8284805f018c03b84b101ae010c01f84b30f26083c0b180e5008e00841c98a1300ae00ba031c0770962035c021803f09661e4c107816702c6039402380211e8608dc017405781fe015a023c20f0caa00e60218076804b0f545cc4021804a11c4010403383920072010c0250066009401c8021008602c428381e508e2022405080ad036a395406681ec807311e40124021804211c40124021841e009409b80db00c6083c2ec844f08a200840fd8033817e15dc02180aa8043203c02180c9028a0c4401c8047091a07ac0f4802106120c54078834500660e52031c20f004a010c070813701b604a430b80c9028a09f42bf80b11c421cc4031850700f209c4301808280f3185c0648043041e09f403c4063804a083c021813701b603840948617019202c43988e2104fa20040318079852a0c6403c8a8880c7083c05181e1072e037c2ea806281c3022407041378086022431a84730c2204a4070c48b1b5607ec0a440db804a083c23880b10a0e263c02180a3026e053a051c27704ea0322012c0db014638ac10780e1131e009408482da81c3059c107805e81b70094142402b81b608ac112802a81b7036c015822d1ad9036e110829e819f039c0ff821880db0694030405d8226035400d8ce501b633aa017c6bd005e12cc03680e100ba033c64940e19a9a09846a1402f8d7a00bc070817480db01b406a4175805e01746d2825d1b3d01de04480ca80ab01dc150805481c301840ca80e080c3018435281b28093165c024416f87da371a0a9c25f04c2096c6d1404f809e137c06c409f89c600c2027c00302a605bc01884e3013e2f1453d8a270dd205d405b804f02f302cc5de41758062138c5e28153144e0f540b78a7b08a608045b681bd1779054e01884e302d205c40a9416f82de00c4271817282df000c0b7803109c6027c06980b3016202dc01acbc5177a00d451384671ca60aba0b7c00302ea00c427181a502de034c51341758062138c001819914f505ce1148bc482e31c345e2403f84f200fa0b7c1b1170903fe15280fe80670ff409e402980520bc407d803282db2a1c1c941678aaa058e00e810f816601aa055c089014100fe04680b5087a148425984a5007e1602025c0ab0096043a01fc03f01d21de459640a38c6a028a0afcae100fe28520aec1dd01360902099c1330f6e1efc6db873b04f5054e01884e317090246709809082a31ed4048414f851a024202ac055012105263c18090828b1e5c048414384ae0242053c0a7012105062f88090826f053c0484135839e0242098c5ed012104b60dc80908257061c04840e381c60242092c151012104260848090822b0a74048401380260242087c42f0121042e2f78090820f179c0484097812e024207fc8d3012103f66e2809081ef2ffc04840e798720242072c4570121037e28e809081bb050404840d99e32024206bc4c50121032e29e809081933b7404840c79ce6024205fce1b012102ee2dd8090816b173404840b38aa20242058c54f012102be2cc8090815b16fc04840a18ba20242046c5cf0121022e2cf80908113166c0484087834a067203cce5f012101c61eb832880df1024064404d858a2cd2025c6550136195a024c15f0de500b62058184803f38ec574807f143500361fa880a800f012411f40058122012c2d48005099e35ac04480ae800b012c6d885bf0b52034c1d583af031e0fa41f08f83031a001404685e1016a05bc0378a590262059c2558071071e069c093815d0caa0c742a88007005a07fc0c040079b1e036468d40058b7e0eac0c6804b0f2603940388005000e0032002c3e101a60e5c069800501a6012c1d583af031e0f842df818d002613bc7c180bb0426028432a8079131e007a025c0910376012c00180d3000a0244026838f00e20dec68d407181a60952026c003009602440698005080601c402682dd0d06349403481f68097021c048859f02e616fc00180d3015a2b1c3d3840b05ba1a0c1cb837b0142012c04586ff0161022e2cf87a701ba16fc0ac80b3020e0962025c2dd0096022a056c59f0b7e02b205ac59f0b7e02342f084a900de0394098816305f901e66c682611b2100366b583ab0b7e167c40d878502b6003403c8778816304b40fb8d92811705340a48ce2810f0244281808701160f942cf80af82ea102c00640ab8c62028e32a809b0c99027e13580308137192c04ac06b0039023e03d8bca810b04dc50a407b8e1a2e2a03ac15500ea05540f78b8480eb078c4fc89e302f227f2032c6a1038101861018a0a809301ec2c0404581f203ec4ed4033945e03dc014cb5901f2282a013c2e5049a02ba00ec0030122166c00e85bd004e01d4739887b0a7a399c3438e810d86151426f84ef139a147408d89d10306027c1298f3b01fd009e00e80271d0e25ba013c02713762b1c1b440279d9a007601389bb0122000c4e680290b7e0bbc20587f319721c1c2f6818513221b0c343896f00e600b403f83790356) (ReplayFast.packedGroup 6 0x960008019004a043c0d2808f0b2206dc1ab811b0e861d043e6879b0e1a2a140f3809d00562ddc3f2806702de05f415e804d00f201ba015c45301410066000802b0032018c535402b8032043c0d2802b00e600bc175801e806b02c4035402f8002018c53e402b8002006408787f3038200c435083470e861f34015802d14f900ae14b801f801e01aa00cc10f034a058400c8b8b02be164407c80c10e8601ac3e6803709ee003a00cc001004e043c0b08019005a061401e840900e900661e38027021e0694039801900fe2bdc1ab80f50e820e840688be480330584087803300e6069400f803100320f1c01381650e861d04389879b00d602c40be839104222bdc5b7844107420c1c35080dd0846054200fc019078e0584248808101320144334809100ca00cc6334019800229ec5798bbd005a06ac0394003827a02f42ea8c9a800302540bd802b008600c400c86870002025c05e40018006000404a802b008600c403d8669010200740ca81610152007c0598c650222026464b805701f2023a00fc0950056010c018801f003100ae0018195000202a40158ca900ee013a015c07702f60004001819502c2027c018867d010231f200fc687018d00660018195000202a42dc868504360e642b687c68007000c0b4801d003201a44f740198006031c34382850d8605ec733801d000202a42dc8019003e27f42a483f70ea21dd425d89f903aa179403981c30669007e00182850d8605ec733801d000216e4168887300e6070c19a8453075a21040fe810100b50066001820b003221cc0b186bc8033000c0638285041600741a9810f1c29000e0018a15003e0cd400e806b003205ec766801d00d602c40598011054e023a00fc01d000202a4229840501ba004409886c31cda01ac27b80b3011d00660bd8ecd016202cc00c80108007009c000819f07e21dcc3868db70f32110400f83350006007400087730ea21c6405485b908a61014015801102621a1c0618aff043603cc528803080070214001810a803f067c01383f100021dcc6db87990882007c0428003020e27f401f801c803f007408f819f004e0fc400087731b6e1e64220874f0f121c3401f801f15fe003415d810905be1d2a00fc01d007e067c01383f100021dcc6db8799088202a42dc83e91db23ca40838613159e19ec0188671013e121404386c30a4a070c0088073054e3a0c59540018002289c0b4817302621014204801d04ce2e1401f8b2680330fa45c582a70216099a001c3e907ce27e2000c095016600040ca816100062bcc1e8801d006a2ef45df81bd0155000e10580950006003e058817c800702540078043000600bc0bc400f801e00040ca816100ee007c0278c7c801f0254000816100720262006c70d1669000600c800102e20f9c0b8810700060e0c1e380d909e202c40598143014a00bc5904001814605cc1ec80190062000c0ca816102f62f1437e873f07fe0a1406381351b6e003429f82cf023a000433e800f12be045c768807c801b05ec59385d5197a003405b80ab88a62db2051c20b170900663f9808900320bbc065804300d5006675c828501461b1c00c8abc81471fcc0b08163032a02dc01a801c814307140be40078506001a04dc283040d024e1418f82810f0a0c12140838506160203ec69d061501d62068074805f064c017407b832a04ca03cc09b042d019e1e3812280cb077c077406383be04e202bc1df1265012e1c282388093101c0d64047841e06a201fc1b1025500a601f8a37008e0bc401f80290d7a044c35382d4808f2f2c01fc03f008e06942cb804917c61a94025821f0bca2dba025c069158101260d283cf0d4a0122023ca2d007f0bc435e8113007e011c35480fb05e20df46738e67071603dc0338284808f1aa407d82f10d7a1d6201fc6a9079e00fc0258335034a119c0238743006202dc3e6862b01620412025c6a901f60f3c1b282e11cce074c183878113c61cb408f81a2807f163c35480fb079e0bc435e811307fa33740d2803f066a062c5158086807f0bc41c9822719cd00de458850d00ca01ca017c5b7024203e42c883550732011c60386d700f900961e3802480570a0c1954017806e005c0494027804e080400e802708a61b84372838506e60df401582850416031c017828f007e0d4c70a80b10a82012c0a9403f850a0ffc063820b08a602ec058804b09e20d4c0448e1518c60afa017caa900e621cc586402b86e60e0c013845316c9009e013802b003a0e141b9837d00e62c74554402b804e00741c1837316c9009e01f8057005e10140c2802105ca0a0c19580dd0d921b8436d835f003a0e141c180c5005601ec36486cd00c610140c28b991722082450a8155162a165c01383b100f101ee36484ad03fa057203cc0af05060fdc30f833f0e9a13d43a08f5d0232116a013c405030a2e6436486cd00c628542cb8b910b6e1a1c013868d0cb6198c58a8b85096e0fdc6128b9702d603cc0f98ae080c70b940ac83e1021a146c53c824d03e60ce43ec402b8042018c03d8b91041213dc2c785b70a6200ac3e98a150ba60f846ea80f30c35018e5c98b8d09ee08c47364057805e1b8401f802d028200741c1805702fa007402fcb99142a2e2c1ea8e87008d015e0598166808f189c14b403f843a0072017c01d06fa19ac039402b82760a5a010c1cb14d5))) (q (q (ReplayFast.packedGroup 5 0x294a00ac00102c629f4001800b01fa27945228a5501f207c466940138006002c07e8e668023000c00580fd1cce01ac0008003001603f401c820b0295003e0b180030026107c00a80130006003c05380110d7a03dc00580fd07160d241a68017019e006c02e8809049d005e35e8003001603f46b88033049d0056009800305e6003a009c0110006003c1fc80931e8603dc06f80a702b6004c00a83d9059e0b4c00b815700aa0efa00bc0190d7a000c00580fd002e0604036804680330d7c1c28016802b004c001800f014e004400a80270d7a000c00580fd030201840d28cd71a020c0403940178d7a000c00580fd0036008c06a814d19b9005600183f901263d0c07b80df02b60e2c20a81571e060b5a009c011001e3d0c00180a7001603f42aa801305a609d413b8041019200a403940138006002c2aa80df014e03f4618803900520032008c003001e3d0c07b80df014e056c00583d7070e08dc1728d750a22012409782870c35003e000802714fa000c00580fd001e00441c589e3000206940358069016228e41758a3e8023000453e80110016004c0d28cd680270004005800301fa278a008c0010006002c07e8044801f19ac001400b8022059c005800f0166044a008c00b001e0804089400f82d2000a005c00302d200d40b380b3006a002c0018387071a2f4c7258001000603dc029400b806a059c01c800307ae3b1c01a8167001e02cc5e98ec9001619dc102812c801700d40b380b30222000c1eb8ec717a63b24005400f806a059c059800f063e000c1eb8ec7006a2f4c7648011002e004c005c20b0015004e01a803902cd0046001887309f617941698176801f000c1eb8ec7006a059c07381d501662f4c00b8ec90072002e000800b03421a0c6378147191d003600180a70d7a034c3418431020632040368c94800b2c740394003821e00040018021000a0034045828a801b00343208554801b00140218012800b000c00680848007000400c8015000629ac7948ed9000a045432080131bfe038c1118555134e0c7c24082448007000400781b1003200ec00a83e3005a041c53e8003002200c402785d5017a02c408284f11989000e1f18107021600b4294819b0005006600a800d000200b44f140158002003400a89e3001e05640ef8dff1e26103c3d88b3101d2105c2478082802b056c00a800f801e01aa00ac1df0511003e02180d8801b043c00c801f001e023c1c181a5036e0d5c015811b0e821e6c3868aff03561c6c05c807316ee0054006401f8032043c0b08b8b17321a8c02f801e801f006408781a5004a01cc386806b17960bac007402580320094015c069035d) (ReplayFast.packedGroup 2 0x373c1eb800c8013000c000806b0162037c004812700b2031a004c003000203dc00783fd012601ac058813f01d6002405980a7001603f423880cb011200a40928b5100e201ca000c00300223adc008800305a60b3c009800102c629f40078003001603f41058285018e026c53286c30d0e005452189e30096)) (q (ReplayFast.packedGroup 1 0x3f4065808900520a140028c09100d001e001800101ee003c1fe809300d602c409f80eb01da1a6405980a702b6002c07e808d008600a44af8c5d000e) (ReplayFast.packedGroup 0 0x74003800900d602cc058800300020ff4053800f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25048 : (runProg 6 (evenMask 217) (s25048,get4 s25048 0) p25048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h4 h8 h56 h60 h64 h72 h76 h80 h103 h108 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25048 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,Z5117,Z971,Z971⟩,⟨(R u93 Z1590 93),Z6154,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u8 Z262 8),(R (R Z4176 u56 56) u120 120),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1140,(R (R Z5299 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u108 Z1861 108),(R Z6941 u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z2783 u120 120)⟩,⟨⟨Z480,(R (R Z4500 u56 56) u120 120),Z480,Z480⟩,⟨Z1327,Z5510,Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R Z7400 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z747,(R Z4940 u76 76),Z747,Z747⟩,⟨(R u60 Z1431 60),Z5723,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7572,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4058 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z1001 4),(R (R Z5161 u56 56) u120 120),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6318 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u8 Z302 8),(R Z4224 u103 103),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1177,Z5352,Z1177,Z1177⟩,⟨Z1946,(R Z7068 u80 80),Z1946,Z1946⟩,Z2946⟩,⟨⟨Z519,(R (R Z4575 u56 56) u120 120),Z519,Z519⟩,⟨Z1354,(R Z5559 u103 103),Z1354,Z1354⟩,⟨(R u108 Z2177 108),(R Z7426 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3351⟩,⟨⟨(R u8 Z786 8),(R Z4981 u76 76),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u29 Z1473 29),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z7770,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4104 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1039 u68 68),Z5203,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1762,Z6426,Z1762,Z1762⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z352 u103 103),Z4296,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u8 Z1204 8),(R (R Z5399 u56 56) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1974,Z7112,Z1974,Z1974⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1389,(R (R Z5604 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u108 Z2223 108),(R Z7457 u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5015 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1500,Z1500⟩,(R u127 (R u109 Z2420 109) 127),Z3680⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4139,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1114,Z5249,Z1114,Z1114⟩,⟨(R u4 Z1822 4),Z6614,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z4408 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2032,Z7207,Z2032,Z2032⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨Z671,(R Z4905 u76 76),Z671,Z671⟩,⟨Z1414,(R Z5655 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2300 45),Z7503,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3500⟩,⟨⟨Z927,Z5068,Z927,Z927⟩,⟨(R u93 Z1532 93),Z6066,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2510 113),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R (R Z5123 u56 56) u120 120),Z985,Z985⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6238,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2532 49)⟩,⟨⟨Z282,Z4190,Z282,Z282⟩,⟨Z1145,Z5316,Z1145,Z1145⟩,⟨(R u45 Z1886 45),Z6951,(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z2803⟩,⟨⟨Z502,(R Z4523 u103 103),Z502,Z502⟩,⟨Z1335,Z5522,Z1335,Z1335⟩,⟨(R Z2157 u44 44),(R Z7405 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z771 u80 80),(R Z4953 u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1441,Z5733,Z1441,Z1441⟩,⟨(R u45 Z2332 45),Z7597,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4074 u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z1005 4),(R Z5170 u103 103),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6350,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2587 49)⟩,⟨⟨(R u8 Z309 8),Z4234,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1182,(R (R Z5359 u56 56) u120 120),Z1182,Z1182⟩,⟨Z1954,(R Z7074 u80 80),Z1954,Z1954⟩,Z2965⟩,⟨⟨Z534,Z4599,Z534,Z534⟩,⟨Z1358,Z5567,Z1358,Z1358⟩,⟨Z2189,(R Z7436 u80 80),Z2189,Z2189⟩,Z3392⟩,⟨⟨Z790,(R (R (R Z4987 u56 56) u76 76) u120 120),Z790,Z790⟩,⟨(R u29 Z1483 29),Z5777,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2364 109),Z7809,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4108 u56 56) u76 76) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u29 Z1044 29),Z5217,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1783,Z6462,Z1783,Z1783⟩,(R Z2651 u56 56)⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z4318,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u8 Z1215 8),(R (R Z5413 u56 56) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1984,Z7147,Z1984,Z1984⟩,(R u127 Z3038 127)⟩,⟨⟨(R u4 Z576 4),(R (R Z4659 u56 56) u120 120),(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1394,(R (R Z5613 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2235,(R Z7464 u80 80),Z2235,Z2235⟩,Z3458⟩,⟨⟨Z894,(R (R (R Z5025 u56 56) u76 76) u120 120),Z894,Z894⟩,⟨(R u29 Z1504 29),(R (R Z5843 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u64 Z2449 64),Z3707⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4154,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1120,Z5263,Z1120,Z1120⟩,⟨(R u4 Z1831 4),Z6905,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2734⟩,⟨⟨(R u65 Z441 65),Z4442,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R Z5473 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2039 8),Z7267,(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z694,(R Z4912 u76 76),Z694,Z694⟩,⟨Z1418,Z5674,Z1418,Z1418⟩,⟨(R u45 Z2306 45),Z7510,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3527⟩,⟨⟨Z932,Z5077,Z932,Z932⟩,⟨(R u93 Z1536 93),Z6105,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2514 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z5142,Z990,Z990⟩,⟨Z1627,(R Z6301 u80 80),Z1627,Z1627⟩,(R u113 Z2552 113)⟩,⟨⟨Z293,Z4207,Z293,Z293⟩,⟨Z1154,Z5330,Z1154,Z1154⟩,⟨Z1924,Z7011,Z1924,Z1924⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z507 u76 76),(R (R Z4538 u56 56) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1342,(R Z5534 u103 103),Z1342,Z1342⟩,⟨(R Z2162 u44 44),(R Z7412 u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3319⟩,⟨⟨Z776,(R (R (R Z4962 u56 56) u76 76) u120 120),Z776,Z776⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5739 u56 56) u120 120),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2336 45),Z7637,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4086 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1020,(R (R Z5179 u56 56) u120 120),Z1020,Z1020⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6366,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2602 113)⟩,⟨⟨Z320,(R (R Z4240 u56 56) u120 120),Z320,Z320⟩,⟨Z1195,(R (R Z5369 u56 56) u120 120),Z1195,Z1195⟩,⟨Z1962,(R Z7079 u80 80),Z1962,Z1962⟩,Z2989⟩,⟨⟨Z551,Z4615,Z551,Z551⟩,⟨Z1368,(R (R Z5577 u56 56) u120 120),Z1368,Z1368⟩,⟨(R Z2212 u44 44),(R Z7444 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3413⟩,⟨⟨(R u8 Z794 8),(R (R (R Z4998 u56 56) u76 76) u120 120),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u93 Z1487 93),Z5797,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2384 45),Z3647⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4122,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z5230,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1801,Z6486,Z1801,Z1801⟩,(R Z2677 u120 120)⟩,⟨⟨(R u8 (R u4 Z365 4) 8),(R (R Z4355 u56 56) u120 120),(R u8 (R u4 Z365 4) 8),(R u8 (R u4 Z365 4) 8)⟩,⟨Z1232,Z5432,Z1232,Z1232⟩,⟨Z1996,(R Z7188 u80 80),Z1996,Z1996⟩,(R Z3049 u124 124)⟩,⟨⟨Z618,Z4687,Z618,Z618⟩,⟨Z1402,(R Z5627 u103 103),Z1402,Z1402⟩,⟨(R u108 Z2279 108),(R Z7484 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3464⟩,⟨⟨Z907,(R (R (R Z5043 u56 56) u76 76) u120 120),Z907,Z907⟩,⟨(R u29 Z1508 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2485 u80 80) u128 128),Z3716⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4163,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,Z5279,Z1127,Z1127⟩,⟨(R u108 Z1846 108),(R Z6932 u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2769⟩,⟨⟨Z455,Z4462,Z455,Z455⟩,⟨Z1307,(R Z5483 u103 103),Z1307,Z1307⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7290,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z718 u80 80),(R Z4921 u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1422 60),(R (R Z5694 u56 56) u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2314 109),Z7531,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3536⟩,⟨⟨Z941,Z5088,Z941,Z941⟩,⟨(R u29 Z1556 29),Z6118,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2518 113),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4051 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z995 4),(R (R Z5153 u56 56) u120 120),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R Z1654 u128 128),(R Z6309 u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z297 u72 72),Z4212,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1170,Z5341,Z1170,Z1170⟩,⟨Z1936,Z7045,Z1936,Z1936⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z511 u76 76),Z4547,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1347,(R (R Z5547 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2172,(R Z7420 u80 80),Z2172,Z2172⟩,Z3335⟩,⟨⟨(R u8 Z782 8),(R Z4974 u76 76),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u29 Z1468 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),Z7733,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4095 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,Z5195,Z1028,Z1028⟩,⟨Z1749,Z6402,Z1749,Z1749⟩,(R u113 Z2612 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4258,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1199,(R (R Z5386 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1970,Z7087,Z1970,Z1970⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z559 u76 76),(R Z4625 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1382,Z5593,Z1382,Z1382⟩,⟨(R u108 Z2218 108),(R Z7450 u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5007 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2397 45),Z3672⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1101,Z5242,Z1101,Z1101⟩,⟨Z1815,Z6546,Z1815,Z1815⟩,(R u49 Z2682 49)⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z4378,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5441,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2001,(R Z7193 u80 80),Z2001,Z2001⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4714 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1408,Z5636,Z1408,Z1408⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z7495,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,Z3489⟩,⟨⟨Z922,Z5058,Z922,Z922⟩,⟨(R u93 Z1528 93),Z6034,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2506 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4170,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1135,(R Z5287 u103 103),Z1135,Z1135⟩,⟨(R u108 Z1852 108),(R Z6936 u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2779⟩,⟨⟨Z472,Z4491,Z472,Z472⟩,⟨Z1316,(R (R Z5495 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u45 Z2089 45),Z7308,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z722,(R (R Z4929 u76 76) u103 103),Z722,Z722⟩,⟨(R u60 Z1426 60),(R (R Z5713 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2321 109),Z7543,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3560⟩,⟨⟨Z960,(R (R Z5098 u56 56) u120 120),Z960,Z960⟩,⟨(R u93 Z1580 93),Z6130,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2523 49),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,Z5118,Z979,Z979⟩,⟨(R u93 Z1591 93),Z6178,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u8 Z263 8),Z4182,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1142,(R (R Z5303 u56 56) u120 120),Z1142,Z1142⟩,⟨(R Z1867 u68 68),(R Z6943 u80 80),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R Z2784 u120 120)⟩,⟨⟨Z483,Z4508,Z483,Z483⟩,⟨Z1328,Z5516,Z1328,Z1328⟩,⟨Z2133,(R Z7401 u80 80),Z2133,Z2133⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z748,(R Z4941 u76 76),Z748,Z748⟩,⟨(R u60 Z1432 60),(R Z5727 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2329,Z7575,Z2329,Z2329⟩,Z3570⟩⟩,⟨⟨⟨Z35,(R Z4062 u76 76),Z35,Z35⟩,⟨Z1002,Z5163,Z1002,Z1002⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6326 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2577 49)⟩,⟨⟨(R u8 Z303 8),Z4227,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1178,(R Z5355 u103 103),Z1178,Z1178⟩,⟨Z1948,(R Z7070 u80 80),Z1948,Z1948⟩,(R u60 Z2958 60)⟩,⟨⟨Z522,(R (R Z4576 u56 56) u120 120),Z522,Z522⟩,⟨Z1355,(R Z5560 u103 103),Z1355,Z1355⟩,⟨(R u108 Z2178 108),(R Z7428 u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3352⟩,⟨⟨Z787,(R Z4982 u76 76),Z787,Z787⟩,⟨(R u29 Z1474 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),Z7773,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3620⟩⟩,⟨⟨⟨Z88,(R (R (R Z4105 u56 56) u76 76) u120 120),Z88,Z88⟩,⟨(R Z1040 u68 68),(R (R Z5204 u56 56) u120 120),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1763,Z6450,Z1763,Z1763⟩,(R u113 Z2617 113)⟩,⟨⟨(R u8 (R u4 Z354 4) 8),(R (R Z4300 u56 56) u120 120),(R u8 (R u4 Z354 4) 8),(R u8 (R u4 Z354 4) 8)⟩,⟨(R u8 Z1207 8),Z5401,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1975,Z7120,Z1975,Z1975⟩,Z2999⟩,⟨⟨(R u4 Z567 4),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1390,Z5606,Z1390,Z1390⟩,⟨(R u108 Z2224 108),(R Z7458 u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5017 u56 56) u76 76) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5830 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2421 109),Z3682⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4146,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,⟨Z1116,Z5253,Z1116,Z1116⟩,⟨(R u4 Z1825 4),Z6662,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u113 Z2720 113)⟩,⟨⟨Z429,Z4422,Z429,Z429⟩,⟨Z1278,Z5462,Z1278,Z1278⟩,⟨(R u8 Z2034 8),Z7227,(R u8 Z2034 8),(R u8 Z2034 8)⟩,(R u60 Z3067 60)⟩,⟨⟨Z682,(R Z4908 u76 76),Z682,Z682⟩,⟨Z1415,Z5658,Z1415,Z1415⟩,⟨(R u45 Z2302 45),Z7504,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3503⟩,⟨⟨Z929,(R (R Z5069 u56 56) u120 120),Z929,Z929⟩,⟨(R u93 Z1533 93),Z6070,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2511 113),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,Z5125,Z986,Z986⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6246,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2549 113)⟩,⟨⟨Z290,Z4198,Z290,Z290⟩,⟨Z1146,Z5322,Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z6956,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z503,Z4527,Z503,Z503⟩,⟨Z1336,Z5527,Z1336,Z1336⟩,⟨(R Z2158 u44 44),(R Z7406 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R Z772 u80 80),(R Z4955 u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1444,(R (R Z5734 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u45 Z2333 45),Z7606,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4075 u76 76),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z1006 4),Z5173,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6354,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u8 Z310 8),Z4235,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1184,Z5364,Z1184,Z1184⟩,⟨Z1957,(R Z7076 u80 80),Z1957,Z1957⟩,Z2978⟩,⟨⟨Z536,(R (R Z4606 u56 56) u120 120),Z536,Z536⟩,⟨Z1359,(R (R Z5568 u56 56) u120 120),Z1359,Z1359⟩,⟨Z2209,(R Z7438 u80 80),Z2209,Z2209⟩,Z3393⟩,⟨⟨(R u8 Z791 8),(R Z4989 u76 76),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u93 Z1484 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2365 109),Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4114 u76 76),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u93 Z1070 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1788,Z6470,Z1788,Z1788⟩,Z2670⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z4326,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R u8 Z1218 8),Z5420,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1987,Z7149,Z1987,Z1987⟩,(R u127 Z3042 127)⟩,⟨⟨(R u4 Z579 4),Z4667,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1395,Z5615,Z1395,Z1395⟩,⟨(R u108 Z2269 108),(R Z7465 u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3460⟩,⟨⟨Z900,(R (R Z5030 u76 76) u103 103),Z900,Z900⟩,⟨(R u29 Z1505 29),(R (R Z5848 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2457 u44 44),Z3708⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z4155,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1122,(R (R Z5264 u56 56) u120 120),Z1122,Z1122⟩,⟨(R u4 Z1834 4),Z6907,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2752⟩,⟨⟨(R u65 Z446 65),Z4443,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z5475,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2043 8),Z7269,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z695,(R Z4915 u76 76),Z695,Z695⟩,⟨Z1419,(R (R Z5676 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u45 Z2307 45),Z7514,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3528⟩,⟨⟨Z933,Z5081,Z933,Z933⟩,⟨Z1553,Z6106,Z1553,Z1553⟩,(R u113 Z2515 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,Z5143,Z991,Z991⟩,⟨Z1637,(R Z6302 u80 80),Z1637,Z1637⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z294 u72 72),Z4208,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1155,Z5335,Z1155,Z1155⟩,⟨Z1925,Z7024,Z1925,Z1925⟩,Z2893⟩,⟨⟨(R Z508 u76 76),(R (R Z4539 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1343,Z5537,Z1343,Z1343⟩,⟨(R u108 Z2164 108),(R Z7414 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3325⟩,⟨⟨Z778,(R Z4964 u76 76),Z778,Z778⟩,⟨(R (R Z1463 u76 76) u124 124),Z5741,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2337 45),Z7638,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4087 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1022,(R (R Z5183 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1723,Z6370,Z1723,Z1723⟩,(R u113 Z2603 113)⟩,⟨⟨Z340,Z4247,Z340,Z340⟩,⟨Z1196,Z5371,Z1196,Z1196⟩,⟨Z1963,(R Z7080 u80 80),Z1963,Z1963⟩,Z2990⟩,⟨⟨Z555,Z4616,Z555,Z555⟩,⟨Z1369,Z5579,Z1369,Z1369⟩,⟨(R Z2213 u44 44),(R Z7445 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3427⟩,⟨⟨(R u8 Z795 8),(R Z5003 u76 76),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u93 Z1489 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2386 45),Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1812 u103 103),Z6510,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2678 u124 124)⟩,⟨⟨(R u8 (R u4 Z366 4) 8),(R (R Z4356 u56 56) u120 120),(R u8 (R u4 Z366 4) 8),(R u8 (R u4 Z366 4) 8)⟩,⟨Z1238,Z5434,Z1238,Z1238⟩,⟨Z1998,(R Z7189 u80 80),Z1998,Z1998⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4694 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1404,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1404,Z1404⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z7489,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,Z3465⟩,⟨⟨Z908,(R (R (R Z5047 u56 56) u76 76) u120 120),Z908,Z908⟩,⟨(R u29 Z1509 29),Z5883,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2490 49),Z3718⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4164,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,(R (R Z5281 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1847,(R Z6933 u80 80),Z1847,Z1847⟩,Z2770⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨Z1309,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1309,Z1309⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7296 u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3183⟩,⟨⟨(R Z719 u80 80),(R Z4923 u76 76),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1423 60),(R (R Z5698 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2315 109),Z7540,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3538⟩,⟨⟨Z954,(R Z5094 u103 103),Z954,Z954⟩,⟨(R u29 Z1564 29),Z6122,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2519 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4052 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z996,(R Z5157 u103 103),Z996,Z996⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6310 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u113 Z2557 113)⟩,⟨⟨Z298,Z4216,Z298,Z298⟩,⟨Z1171,Z5345,Z1171,Z1171⟩,⟨Z1937,(R Z7053 u80 80),Z1937,Z1937⟩,(R u113 Z2933 113)⟩,⟨⟨Z512,(R Z4558 u103 103),Z512,Z512⟩,⟨Z1348,Z5549,Z1348,Z1348⟩,⟨(R u108 Z2174 108),(R Z7423 u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3337⟩,⟨⟨Z783,(R (R (R Z4975 u56 56) u76 76) u120 120),Z783,Z783⟩,⟨(R u29 Z1469 29),Z5754,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z7735,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4099 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1033,Z5197,Z1033,Z1033⟩,⟨Z1755,Z6406,Z1755,Z1755⟩,(R u113 Z2613 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4262,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1200,(R Z5391 u103 103),Z1200,Z1200⟩,⟨Z1971,Z7089,Z1971,Z1971⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z560 u76 76),(R Z4627 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1383,(R (R Z5594 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u108 Z2219 108),(R Z7453 u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5008 u56 56) u76 76) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),(R (R Z5812 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2409 109),Z3675⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4131,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1107,(R (R Z5243 u56 56) u120 120),Z1107,Z1107⟩,⟨(R Z1817 u103 103),Z6570,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u8 (R u4 Z372 4) 8),(R Z4390 u103 103),(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5449,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2002,(R Z7197 u80 80),Z2002,Z2002⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4715 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1409,(R (R Z5639 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z7498,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3495⟩,⟨⟨Z923,Z5060,Z923,Z923⟩,⟨(R u93 Z1529 93),(R Z6042 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2507 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4172,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1137,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1137,Z1137⟩,⟨(R u108 Z1855 108),(R Z6937 u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2780⟩,⟨⟨Z475,Z4492,Z475,Z475⟩,⟨Z1321,(R (R Z5499 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z7312,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z724,(R Z4932 u76 76),Z724,Z724⟩,⟨Z1427,Z5718,Z1427,Z1427⟩,⟨(R u109 Z2322 109),Z7544,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3561⟩,⟨⟨Z962,Z5110,Z962,Z962⟩,⟨(R u93 Z1581 93),Z6134,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2524 49),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,Z5120,Z983,Z983⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6186,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2530 49)⟩,⟨⟨Z267,Z4183,Z267,Z267⟩,⟨Z1143,(R (R Z5308 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u45 Z1873 45),(R Z6944 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2786 u120 120)⟩,⟨⟨Z491,Z4518,Z491,Z491⟩,⟨Z1329,(R (R Z5517 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2136,(R Z7402 u80 80),Z2136,Z2136⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z750,(R Z4947 u76 76),Z750,Z750⟩,⟨(R u60 Z1433 60),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2330 45),Z7580,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4070 u76 76),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z1003 4),(R Z5167 u103 103),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6330 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u8 Z306 8),Z4231,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1180,Z5357,Z1180,Z1180⟩,⟨Z1951,(R Z7071 u80 80),Z1951,Z1951⟩,(R u60 Z2959 60)⟩,⟨⟨Z525,(R Z4592 u103 103),Z525,Z525⟩,⟨Z1356,(R Z5561 u103 103),Z1356,Z1356⟩,⟨Z2182,(R Z7429 u80 80),Z2182,Z2182⟩,Z3357⟩,⟨⟨(R u8 Z788 8),(R (R Z4983 u76 76) u103 103),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u29 Z1476 29),Z5772,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),Z7784,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4106 u56 56) u76 76) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1041 u68 68),Z5206,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1770,Z6454,Z1770,Z1770⟩,Z2628⟩,⟨⟨(R u8 Z355 8),Z4306,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u8 Z1209 8),(R (R Z5404 u56 56) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1976,Z7129,Z1976,Z1976⟩,(R u60 Z3009 60)⟩,⟨⟨(R u4 Z570 4),(R Z4644 u103 103),(R u4 Z570 4),(R u4 Z570 4)⟩,⟨Z1392,(R Z5609 u103 103),Z1392,Z1392⟩,⟨(R u108 Z2225 108),(R Z7459 u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5019 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u127 (R u109 Z2424 109) 127),Z3684⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z4147,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨Z1117,(R (R Z5254 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u4 Z1828 4),(R Z6886 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,Z7235,Z2035,Z2035⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z692,(R Z4910 u76 76),Z692,Z692⟩,⟨Z1416,(R (R Z5659 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u45 Z2303 45),Z7506,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3505⟩,⟨⟨Z930,Z5071,Z930,Z930⟩,⟨(R u93 Z1534 93),Z6078,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2512 113),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,Z5133,Z988,Z988⟩,⟨Z1606,(R Z6294 u80 80),Z1606,Z1606⟩,(R u113 Z2550 113)⟩,⟨⟨Z291,Z4199,Z291,Z291⟩,⟨Z1147,(R (R Z5323 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z6979,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u127 Z2828 127)⟩,⟨⟨Z504,Z4531,Z504,Z504⟩,⟨Z1337,(R (R Z5528 u56 56) u120 120),Z1337,Z1337⟩,⟨(R Z2159 u44 44),(R Z7408 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R Z773 u80 80),(R Z4960 u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1450,Z5736,Z1450,Z1450⟩,⟨(R u45 Z2334 45),Z7634,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4078 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u4 Z1008 4),(R (R Z5174 u56 56) u120 120),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6358,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2590 49)⟩,⟨⟨Z314,(R (R Z4238 u56 56) u120 120),Z314,Z314⟩,⟨Z1190,(R Z5365 u103 103),Z1190,Z1190⟩,⟨Z1960,(R Z7077 u80 80),Z1960,Z1960⟩,Z2979⟩,⟨⟨Z537,(R (R Z4607 u56 56) u120 120),Z537,Z537⟩,⟨Z1360,Z5572,Z1360,Z1360⟩,⟨(R Z2210 u44 44),(R Z7439 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3395⟩,⟨⟨(R u8 Z792 8),(R Z4991 u76 76),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u93 Z1485 93),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2382,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4115 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z5224,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z6478,Z1789,Z1789⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u8 Z362 8),Z4343,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1228,Z5426,Z1228,Z1228⟩,⟨Z1989,(R Z7173 u80 80),Z1989,Z1989⟩,(R u127 Z3043 127)⟩,⟨⟨(R u4 Z582 4),Z4668,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨Z1396,Z5620,Z1396,Z1396⟩,⟨(R u108 Z2270 108),(R Z7476 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3462⟩,⟨⟨Z901,(R (R (R (R Z5032 u56 56) u76 76) u103 103) u120 120),Z901,Z901⟩,⟨(R u29 Z1506 29),(R (R Z5853 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u108 Z2466 108),Z3710⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),(R Z4160 u103 103),(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1124,(R (R Z5273 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u4 Z1837 4),(R Z6917 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2754⟩,⟨⟨(R u65 Z447 65),(R (R Z4454 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z5476,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2045 8),Z7280,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z696,(R Z4916 u76 76),Z696,Z696⟩,⟨(R u60 Z1420 60),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2312 45),Z7516,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3531⟩,⟨⟨Z934,Z5083,Z934,Z934⟩,⟨(R u29 Z1554 29),(R Z6110 u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2516 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z992 4),(R (R Z5144 u56 56) u120 120),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1643,(R Z6303 u80 80),Z1643,Z1643⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z295 u72 72),Z4210,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1167,(R (R Z5336 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1928,Z7028,Z1928,Z1928⟩,Z2916⟩,⟨⟨(R Z509 u76 76),(R (R Z4540 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1344,(R (R Z5538 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u108 Z2165 108),(R Z7417 u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3328⟩,⟨⟨(R u8 Z779 8),(R Z4968 u76 76),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5743 u56 56) u120 120),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2338 45),Z7679,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4092 u76 76) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,Z5185,Z1024,Z1024⟩,⟨Z1735,Z6378,Z1735,Z1735⟩,(R u113 Z2604 113)⟩,⟨⟨Z343,Z4248,Z343,Z343⟩,⟨Z1197,Z5375,Z1197,Z1197⟩,⟨Z1966,Z7082,Z1966,Z1966⟩,Z2991⟩,⟨⟨Z556,(R Z4623 u103 103),Z556,Z556⟩,⟨Z1374,(R (R Z5582 u56 56) u120 120),Z1374,Z1374⟩,⟨(R Z2214 u44 44),(R Z7447 u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3432⟩,⟨⟨Z796,(R (R Z5004 u76 76) u103 103),Z796,Z796⟩,⟨(R u93 Z1490 93),Z5800,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2393 45),Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,Z5233,Z1091,Z1091⟩,⟨(R Z1813 u103 103),Z6534,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R u8 Z367 8),Z4362,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R Z1248 u72 72),Z5438,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1999,(R Z7190 u80 80),Z1999,Z1999⟩,(R u60 Z3054 60)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4695 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1406,(R Z5630 u103 103),Z1406,Z1406⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z7490,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,Z3467⟩,⟨⟨Z920,(R Z5049 u76 76),Z920,Z920⟩,⟨(R u29 Z1510 29),Z5907,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2494 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4166,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,Z5283,Z1133,Z1133⟩,⟨(R u108 Z1849 108),(R Z6934 u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2777⟩,⟨⟨Z465,Z4470,Z465,Z465⟩,⟨Z1310,(R Z5486 u103 103),Z1310,Z1310⟩,⟨Z2083,(R Z7301 u80 80),Z2083,Z2083⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R Z720 u80 80),(R Z4926 u76 76),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1424,Z5700,Z1424,Z1424⟩,⟨(R u109 Z2317 109),Z7541,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3540⟩,⟨⟨Z957,Z5096,Z957,Z957⟩,⟨(R u29 Z1565 29),Z6123,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2521 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4055 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z997 4),Z5159,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6313 u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z299 u72 72),Z4219,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1172,(R (R Z5348 u56 56) u120 120),Z1172,Z1172⟩,⟨Z1943,Z7056,Z1943,Z1943⟩,(R u113 Z2934 113)⟩,⟨⟨Z513,(R Z4560 u103 103),Z513,Z513⟩,⟨Z1349,Z5554,Z1349,Z1349⟩,⟨(R u108 Z2175 108),(R Z7424 u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3339⟩,⟨⟨Z784,(R Z4979 u76 76),Z784,Z784⟩,⟨(R u29 Z1470 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2358 109),Z7742,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4100 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1036 u68 68),(R Z5200 u103 103),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1760,Z6414,Z1760,Z1760⟩,(R u113 Z2614 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4270,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1201,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1201,Z1201⟩,⟨Z1972,Z7095,Z1972,Z1972⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z561 u76 76),(R Z4631 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1384,(R Z5600 u103 103),Z1384,Z1384⟩,⟨(R u108 Z2221 108),(R Z7455 u80 80),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5010 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1496 93),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u127 (R u109 Z2411 109) 127),Z3677⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1108,Z5245,Z1108,Z1108⟩,⟨Z1818,Z6586,Z1818,Z1818⟩,(R u113 Z2713 113)⟩,⟨⟨(R u8 Z377 8),(R Z4392 u103 103),(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5450 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2003,(R Z7199 u80 80),Z2003,Z2003⟩,(R u60 Z3061 60)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4716 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1412,(R (R Z5643 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z7501,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3496⟩,⟨⟨Z924,Z5062,Z924,Z924⟩,⟨(R u93 Z1530 93),Z6054,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2508 113),Z3733⟩⟩,⟨⟨⟨Z247,(R (R Z4174 u56 56) u120 120),Z247,Z247⟩,⟨Z1138,(R (R Z5294 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1856,(R Z6938 u80 80),Z1856,Z1856⟩,(R Z2781 u120 120)⟩,⟨⟨Z477,(R (R Z4498 u56 56) u120 120),Z477,Z477⟩,⟨Z1322,Z5501,Z1322,Z1322⟩,⟨(R u109 Z2115 109),(R Z7398 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3209 u125 125)⟩,⟨⟨Z745,(R (R (R Z4933 u56 56) u76 76) u120 120),Z745,Z745⟩,⟨(R u60 Z1429 60),Z5720,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2324 109),Z7567,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3564⟩,⟨⟨Z967,(R (R Z5111 u56 56) u120 120),Z967,Z967⟩,⟨(R u93 Z1582 93),Z6138,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2525 49),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,Z5122,Z984,Z984⟩,⟨(R u93 Z1593 93),Z6194,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2531 49)⟩,⟨⟨Z281,Z4184,Z281,Z281⟩,⟨Z1144,Z5313,Z1144,Z1144⟩,⟨(R u45 Z1885 45),Z6947,(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2787⟩,⟨⟨Z492,(R Z4522 u103 103),Z492,Z492⟩,⟨Z1330,Z5521,Z1330,Z1330⟩,⟨Z2156,(R Z7403 u80 80),Z2156,Z2156⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z767,(R (R (R Z4948 u56 56) u76 76) u120 120),Z767,Z767⟩,⟨Z1440,(R Z5730 u103 103),Z1440,Z1440⟩,⟨(R u45 Z2331 45),Z7582,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4071 u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1004,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6338 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u8 Z308 8),Z4232,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1181,Z5358,Z1181,Z1181⟩,⟨Z1953,(R Z7073 u80 80),Z1953,Z1953⟩,(R u60 Z2962 60)⟩,⟨⟨Z531,Z4595,Z531,Z531⟩,⟨Z1357,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1357,Z1357⟩,⟨Z2187,(R Z7431 u80 80),Z2187,Z2187⟩,Z3359⟩,⟨⟨Z789,(R Z4986 u76 76),Z789,Z789⟩,⟨(R u29 Z1477 29),(R (R Z5775 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),Z7805,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4107 u56 56) u76 76) u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1042,Z5213,Z1042,Z1042⟩,⟨Z1782,Z6458,Z1782,Z1782⟩,(R u60 Z2648 60)⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z4314,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u8 Z1213 8),(R (R Z5408 u56 56) u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1983,Z7146,Z1983,Z1983⟩,(R u127 Z3037 127)⟩,⟨⟨(R u4 Z573 4),Z4651,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨Z1393,Z5610,Z1393,Z1393⟩,⟨Z2231,(R Z7463 u80 80),Z2231,Z2231⟩,Z3456⟩,⟨⟨Z883,(R Z5024 u76 76),Z883,Z883⟩,⟨(R u29 Z1503 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2435,Z3688⟩⟩,⟨⟨⟨(R u8 (R u4 Z152 4) 8),Z4148,(R u8 (R u4 Z152 4) 8),(R u8 (R u4 Z152 4) 8)⟩,⟨Z1119,(R Z5260 u103 103),Z1119,Z1119⟩,⟨Z1830,(R Z6902 u80 80),Z1830,Z1830⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z440 65),Z4434,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z5471,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2037 8),Z7245,(R u8 Z2037 8),(R u8 Z2037 8)⟩,(R u60 (R Z3076 u44 44) 60)⟩,⟨⟨Z693,(R Z4911 u76 76),Z693,Z693⟩,⟨(R u60 Z1417 60),(R (R Z5668 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2304 45),Z7509,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3506⟩,⟨⟨Z931,Z5075,Z931,Z931⟩,⟨(R u93 Z1535 93),Z6102,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2513 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,(R (R Z5134 u56 56) u120 120),Z989,Z989⟩,⟨(R u64 Z1621 64),(R Z6298 u80 80),(R u64 Z1621 64),(R u64 Z1621 64)⟩,(R u113 Z2551 113)⟩,⟨⟨Z292,Z4202,Z292,Z292⟩,⟨Z1148,Z5329,Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z6987,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u127 Z2831 127)⟩,⟨⟨(R Z506 u76 76),Z4534,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1341,Z5533,Z1341,Z1341⟩,⟨(R Z2160 u44 44),(R Z7411 u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R Z774 u80 80),(R Z4961 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1460 u76 76),Z5738,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2335 45),Z7635,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4079 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u4 Z1009 4),Z5176,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6362,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2591 49)⟩,⟨⟨Z317,(R (R Z4239 u56 56) u120 120),Z317,Z317⟩,⟨Z1193,Z5368,Z1193,Z1193⟩,⟨Z1961,(R Z7078 u80 80),Z1961,Z1961⟩,Z2982⟩,⟨⟨Z550,(R (R Z4608 u56 56) u120 120),Z550,Z550⟩,⟨Z1362,(R (R Z5573 u56 56) u120 120),Z1362,Z1362⟩,⟨(R Z2211 u44 44),(R Z7441 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3401⟩,⟨⟨Z793,(R Z4997 u76 76),Z793,Z793⟩,⟨(R u93 Z1486 93),(R Z5794 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2383 45),Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4116 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z5229,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1799,Z6482,Z1799,Z1799⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u8 (R u4 Z364 4) 8),(R (R Z4354 u56 56) u120 120),(R u8 (R u4 Z364 4) 8),(R u8 (R u4 Z364 4) 8)⟩,⟨Z1229,(R (R Z5427 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1994,Z7177,Z1994,Z1994⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z588 u44 44),(R (R Z4679 u56 56) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1401,(R (R Z5621 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u108 Z2273 108),(R Z7480 u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3463⟩,⟨⟨Z906,(R (R (R Z5038 u56 56) u76 76) u120 120),Z906,Z906⟩,⟨(R u29 Z1507 29),(R (R Z5858 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u108 Z2472 108),Z3715⟩⟩,⟨⟨⟨(R u4 Z165 4),Z4162,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1125,Z5275,Z1125,Z1125⟩,⟨Z1845,Z6927,Z1845,Z1845⟩,Z2768⟩,⟨⟨(R u65 Z452 65),(R (R Z4455 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1304,(R (R Z5477 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2067,Z7281,Z2067,Z2067⟩,Z3158⟩,⟨⟨Z714,(R (R (R Z4917 u56 56) u76 76) u120 120),Z714,Z714⟩,⟨Z1421,(R (R Z5689 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u109 Z2313 109),Z7523,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3533⟩,⟨⟨Z936,(R (R Z5084 u56 56) u120 120),Z936,Z936⟩,⟨(R u29 Z1555 29),Z6114,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2517 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4050 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z993,Z5150,Z993,Z993⟩,⟨(R Z1653 u80 80),(R Z6306 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z296 u72 72),Z4211,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1169,Z5340,Z1169,Z1169⟩,⟨Z1931,(R Z7038 u80 80),Z1931,Z1931⟩,(R u113 Z2921 113)⟩,⟨⟨Z510,Z4546,Z510,Z510⟩,⟨Z1345,Z5540,Z1345,Z1345⟩,⟨(R u108 Z2166 108),(R Z7418 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3333⟩,⟨⟨Z781,(R (R Z4971 u76 76) u103 103),Z781,Z781⟩,⟨(R (R Z1465 u76 76) u124 124),Z5745,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2339 45),Z7706,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4094 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1026,(R (R Z5188 u56 56) u120 120),Z1026,Z1026⟩,⟨Z1736,Z6386,Z1736,Z1736⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z347 u72 72),Z4254,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1198,Z5385,Z1198,Z1198⟩,⟨Z1969,Z7083,Z1969,Z1969⟩,Z2992⟩,⟨⟨Z557,(R Z4624 u103 103),Z557,Z557⟩,⟨Z1380,Z5587,Z1380,Z1380⟩,⟨Z2215,(R Z7448 u80 80),Z2215,Z2215⟩,Z3433⟩,⟨⟨(R u8 Z797 8),(R Z5006 u76 76),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 Z1491 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2395 45),Z3671⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5240,Z1095,Z1095⟩,⟨(R Z1814 u103 103),Z6538,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z4370,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5439 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2000,(R Z7191 u80 80),Z2000,Z2000⟩,(R u60 Z3056 60)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4696 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1407,(R (R Z5634 u56 56) u120 120),Z1407,Z1407⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z7493,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,Z3488⟩,⟨⟨Z921,(R (R (R Z5052 u56 56) u76 76) u120 120),Z921,Z921⟩,⟨(R u93 Z1527 93),Z6030,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2505 49),Z3721⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4167,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1134,(R Z5286 u103 103),Z1134,Z1134⟩,⟨Z1850,(R Z6935 u80 80),Z1850,Z1850⟩,Z2778⟩,⟨⟨Z471,Z4471,Z471,Z471⟩,⟨Z1315,(R (R Z5490 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u45 Z2084 45),(R Z7304 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R Z721 u80 80),(R Z4928 u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1425,(R (R Z5703 u56 56) u120 120),Z1425,Z1425⟩,⟨(R u109 Z2319 109),Z7542,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3542⟩,⟨⟨Z959,Z5097,Z959,Z959⟩,⟨(R u29 Z1567 29),Z6126,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2522,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4056 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z999 4),Z5160,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6314 u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2575⟩,⟨⟨Z300,(R Z4222 u103 103),Z300,Z300⟩,⟨Z1173,Z5350,Z1173,Z1173⟩,⟨Z1945,Z7057,Z1945,Z1945⟩,(R Z2942 u125 125)⟩,⟨⟨Z518,(R (R Z4574 u56 56) u120 120),Z518,Z518⟩,⟨Z1353,(R (R Z5555 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u108 Z2176 108),(R Z7425 u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3341⟩,⟨⟨(R u8 Z785 8),(R Z4980 u76 76),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u29 Z1472 29),(R Z5761 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2359 109),Z7756,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4102 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1038 u68 68),Z5202,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1761,Z6418,Z1761,Z1761⟩,(R u113 Z2615 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4278,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1203,Z5398,Z1203,Z1203⟩,⟨Z1973,Z7101,Z1973,Z1973⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4634 u56 56) u103 103) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1385,Z5603,Z1385,Z1385⟩,⟨(R u108 Z2222 108),(R Z7456 u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5014 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5824 u56 56) u103 103) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u109 Z2412 109),Z3679⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,Z5247,Z1111,Z1111⟩,⟨Z1821,Z6606,Z1821,Z1821⟩,(R u113 Z2714 113)⟩,⟨⟨Z406,(R (R Z4406 u56 56) u120 120),Z406,Z406⟩,⟨Z1254,Z5459,Z1254,Z1254⟩,⟨Z2030,Z7203,Z2030,Z2030⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4904 u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1413,(R (R Z5648 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z7502,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3498⟩,⟨⟨Z926,Z5064,Z926,Z926⟩,⟨(R u93 Z1531 93),Z6062,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2509 113),Z3735⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z4175 u56 56) u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1139,Z5296,Z1139,Z1139⟩,⟨(R u108 Z1858 108),(R Z6940 u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2782 u120 120)⟩,⟨⟨Z478,(R (R Z4499 u56 56) u120 120),Z478,Z478⟩,⟨Z1323,(R (R Z5504 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R Z7399 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 Z3254 127)⟩,⟨⟨Z746,(R Z4939 u76 76),Z746,Z746⟩,⟨Z1430,(R (R Z5721 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u109 Z2326 109),Z7570,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3566⟩,⟨⟨Z969,Z5116,Z969,Z969⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6146,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u49 Z2526 49),Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25048 ok25048)
