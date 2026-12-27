import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s19169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864783493069537320) (lf 57349) (lf 57349)) (node (lf 64325255864357) (lf 8707836055084459556872) (lf 64325255864357) (lf 64325255864357)) (lf 6510338079) (lf 3326247)) (node (node (lf 1946263563) (lf 109962840309806) (lf 1946263563) (lf 1946263563)) (node (lf 2105537) (lf 7969660050658608447502) (lf 2105537) (lf 2105537)) (lf 16443547813) (lf 3285391)) (node (node (lf 3825393685) (lf 1080969471202066496) (lf 3825393685) (lf 3825393685)) (node (lf 44535388872717) (lf 8560172038198548529174) (lf 44535388872717) (lf 44535388872717)) (lf 1957999) (lf 1008905279020490804)) (node (node (lf 31338833174565) (lf 972885277557686299) (lf 31338833174565) (lf 31338833174565)) (node (lf 102762974726248130400632852) (lf 1153035866164822072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1024123) (lf 9371756723147742019612))) (node (node (node (lf 4630585349) (lf 7895990184446622285868) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669479) (lf 6051198665889813790732) (lf 135802102669479) (lf 135802102669479)) (lf 12986944728738600517712) (lf 3293509)) (node (node (lf 1171471) (lf 9298239972726016966702) (lf 1171471) (lf 1171471)) (node (lf 125357748953220) (lf 7969741115451901263886) (lf 125357748953220) (lf 125357748953220)) (lf 2023655) (lf 3473789)) (node (node (lf 221203) (lf 1080973869248577608) (lf 221203) (lf 221203)) (node (lf 8707854109071898132676) (lf 8560118002699601379364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911023) (lf 13422362691)) (node (node (lf 101716168335497) (lf 6124958618387998687240) (lf 101716168335497) (lf 101716168335497)) (node (lf 14967038103) (lf 8707836088069808390212) (lf 14967038103) (lf 14967038103)) (lf 141304359002305) (lf 8265105201110486532124))) (node (node (node (lf 2617319431) (lf 8855301941074556616748) (lf 2617319431) (lf 2617319431)) (node (lf 101717107974313) (lf 8781388846397831544844) (lf 101717107974313) (lf 101717107974313)) (lf 876645) (lf 3391829)) (node (node (lf 5435924489) (lf 112162266251316) (lf 5435924489) (lf 5435924489)) (node (lf 48933703852041) (lf 1153056754067488782) (lf 48933703852041) (lf 48933703852041)) (lf 1080992019110461608) (lf 864776894858919964)) (node (node (lf 15100797085) (lf 131955086458956) (lf 15100797085) (lf 15100797085)) (node (lf 62128917192781) (lf 1153040262869221412) (lf 62128917192781) (lf 62128917192781)) (lf 1153054011597586640) (lf 1144031961552699459)) (node (node (lf 59926403915789) (lf 7674521149379438624776) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159866687688) (lf 9003056057440805912656) (lf 123159866687688) (lf 123159866687688)) (lf 3416479) (lf 95668115193886))) (node (node (node (lf 335881) (lf 9298167914032467279916) (lf 335881) (lf 335881)) (node (lf 1417373) (lf 7969930265536739541004) (lf 1417373) (lf 1417373)) (lf 7852597349) (lf 3490145)) (node (node (lf 85771907383428) (lf 7379562420672666271798) (lf 85771907383428) (lf 85771907383428)) (node (lf 119310502109321) (lf 8560226080294565445652) (lf 119310502109321) (lf 119310502109321)) (lf 110016382146554406048989228) (lf 1134993975838007326)) (node (node (lf 99517413531813) (lf 131955757547606) (lf 99517413531813) (lf 99517413531813)) (node (lf 1080987069898653896) (lf 1153040263003439142) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2023543) (lf 7527046286976412385308)) (node (node (lf 7583686701) (lf 8560117987306438590472) (lf 7583686701) (lf 7583686701)) (node (lf 6510321741) (lf 9076870070726705397868) (lf 6510321741) (lf 6510321741)) (lf 3490077) (lf 123155906297886)))) (node (node (node (node (lf 1138821) (lf 105564391079976) (lf 1138821) (lf 1138821)) (node (lf 11363716797751741530132) (lf 9003074032256896827400) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 15101321431) (lf 3359035)) (node (node (lf 5167751181) (lf 963865983540953134) (lf 5167751181) (lf 5167751181)) (node (lf 680003) (lf 1153003977508569102) (lf 680003) (lf 680003)) (lf 7986815079) (lf 3277173)) (node (node (lf 5973155863) (lf 117660629778496) (lf 5973155863) (lf 5973155863)) (node (lf 100344237589254090412032012) (lf 9002947939163911618582) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175194347) (lf 1135006070465912884)) (node (node (lf 7046766631) (lf 5239505895649074839560) (lf 7046766631) (lf 7046766631)) (node (lf 65426915254295) (lf 9003074058645175894072) (lf 65426915254295) (lf 65426915254295)) (lf 1711436586065690716) (lf 105563585773596))) (node (node (node (lf 4630683653) (lf 7527082324569524437036) (lf 4630683653) (lf 4630683653)) (node (lf 135252279746710) (lf 8707529812508821061644) (lf 135252279746710) (lf 135252279746710)) (lf 1585320401323098192) (lf 3424585)) (node (node (lf 10671480971) (lf 7379517383576880857140) (lf 10671480971) (lf 10671480971)) (node (lf 1646727) (lf 7674728318260832927758) (lf 1646727) (lf 1646727)) (lf 62129453998121) (lf 3383707)) (node (node (lf 1279072873654468628) (lf 131954818023496) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8707854109071898083468) (lf 8560172045895129923620) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584211053) (lf 13690830915)) (node (node (lf 128104447385737) (lf 8707502788712033533960) (lf 128104447385737) (lf 128104447385737)) (node (lf 53332287348821) (lf 9003056050843736145988) (lf 53332287348821) (lf 53332287348821)) (lf 141304224686305) (lf 123155772080156))) (node (node (node (lf 9597689991) (lf 918828887621337132) (lf 9597689991) (lf 9597689991)) (node (lf 105565532881064) (lf 1153012773467504652) (lf 105565532881064) (lf 105565532881064)) (lf 942147) (lf 3424599)) (node (node (lf 82814444134824463330082835) (lf 1080962874132299828) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12101532535098593320968) (lf 1153003977911222292) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 7449976939) (lf 963856087936163868)) (node (node (lf 15033680028) (lf 9372081008709192351820) (lf 15033680028) (lf 15033680028)) (node (lf 7583965257) (lf 1153052357497307172) (lf 7583965257) (lf 7583965257)) (lf 135256306770130) (lf 1135039055815114819)) (node (node (lf 1433647) (lf 7674584199774221926408) (lf 1433647) (lf 1433647)) (node (lf 778323) (lf 1153051260938453072) (lf 778323) (lf 778323)) (lf 3383707) (lf 9371756724247253647390))) (node (node (node (lf 92368171745412) (lf 138550008840236) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362592303) (lf 1153035863212032012) (lf 4362592303) (lf 4362592303)) (lf 7315693605) (lf 3228003)) (node (node (lf 1237015) (lf 9298059833138968330294) (lf 1237015) (lf 1237015)) (node (lf 128107668906121) (lf 1153040261795479572) (lf 128107668906121) (lf 128107668906121)) (lf 132507057823949) (lf 1134999476013858856)) (node (node (lf 8412526040113556504708) (lf 139652339056726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16309215443) (lf 1153052357631524902) (lf 16309215443) (lf 16309215443)) (lf 69826975031351) (lf 9297933718055750565916)) (node (node (lf 925743) (lf 7674728314962298044424) (lf 925743) (lf 925743)) (node (lf 8389369941) (lf 1153055660998295662) (lf 8389369941) (lf 8389369941)) (lf 3440927) (lf 139648580960286)))) (node (node (node (node (lf 1204359) (lf 8855401018067335692328) (lf 1204359) (lf 1204359)) (node (lf 1499191) (lf 1153055654153191432) (lf 1499191) (lf 1499191)) (lf 1827031) (lf 3408193)) (node (node (lf 112710479093893) (lf 1144009971320127534) (lf 112710479093893) (lf 112710479093893)) (node (lf 97926681079912863791333380) (lf 7674584203072756809742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986798631) (lf 3342711)) (node (node (lf 5973155849) (lf 9298167925027583557696) (lf 5973155849) (lf 5973155849)) (node (lf 130305886871749) (lf 1153049058022850582) (lf 130305886871749) (lf 130305886871749)) (lf 17114734831) (lf 963875879145463872)) (node (node (lf 3825541157) (lf 7674476113383164837896) (lf 3825541157) (lf 3825541157)) (node (lf 12618104422856248672278) (lf 7969930296323065118788) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 14093884496544902398014) (lf 8855355975473992138780))) (node (node (node (lf 11074084997) (lf 98967589650476) (lf 11074084997) (lf 11074084997)) (node (lf 3825655861) (lf 8707538819708075819020) (lf 3825655861) (lf 3825655861)) (lf 15101305049) (lf 3293515)) (node (node (lf 11745353871) (lf 105565196386356) (lf 11745353871) (lf 11745353871)) (node (lf 1646665) (lf 8781587005880947834894) (lf 1646665) (lf 1646665)) (lf 13282160193960348811304) (lf 3539327)) (node (node (lf 1302559) (lf 9372081006510169096264) (lf 1302559) (lf 1302559)) (node (lf 1712271) (lf 8707800041680603316260) (lf 1712271) (lf 1712271)) (lf 7584161873) (lf 131948912214083)) (node (node (lf 1044928033423917192) (lf 6051198663690790535176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53332287332425) (lf 1153052359644790852) (lf 53332287332425) (lf 53332287332425)) (lf 1157564759124345056) (lf 138548935098396))) (node (node (node (lf 10134610055) (lf 1080958476085788716) (lf 10134610055) (lf 10134610055)) (node (lf 11585104751532353863706) (lf 8707691942095406694412) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 1990885) (lf 3391835)) (node (node (lf 1220629) (lf 8265105214304626065460) (lf 1220629) (lf 1220629)) (node (lf 13490495625) (lf 7674674278363839266836) (lf 13490495625) (lf 13490495625)) (lf 15906726091) (lf 1134992876326379548)) (node (node (lf 15033958556) (lf 1144031961552699476) (lf 15033958556) (lf 15033958556)) (node (lf 15101206733) (lf 7674728331454972461094) (lf 15101206733) (lf 15101206733)) (lf 68727329169461) (lf 16912449603)) (node (node (lf 61026049777679) (lf 6789149491433807593480) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827037) (lf 9003056061838852423768) (lf 1827037) (lf 1827037)) (lf 3277077) (lf 109961766567966))) (node (node (node (lf 109962438189188) (lf 98967723868206) (lf 109962438189188) (lf 109962438189188)) (node (lf 8523341879) (lf 1153040261258608652) (lf 8523341879) (lf 8523341879)) (lf 15906709733) (lf 3211625)) (node (node (lf 84023517546408279781031942) (lf 9298167919530025418806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15772262603) (lf 7674584207470803320854) (lf 15772262603) (lf 15772262603)) (lf 130307497500845) (lf 11544059948)) (node (node (lf 88859811084653856798556166) (lf 138554572243056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327403610195) (lf 8707746009480191049784) (lf 64327403610195) (lf 64327403610195)) (lf 140204310323383) (lf 7895990175650529263644)) (node (node (lf 7583834157) (lf 1153029265873731592) (lf 7583834157) (lf 7583834157)) (lf 8389369885) (lf 3195173) (lf 94569274638376)))) (node (node (node (node (lf 1335443) (lf 138549740404776) (lf 1335443) (lf 1335443)) (node (lf 65424633159703) (lf 7674485122781442850828) (lf 65424633159703) (lf 65424633159703)) (lf 1826975) (lf 3547567)) (node (node (lf 918820095354028164) (lf 9371909855430677545006) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 112713432342661) (lf 9002749776382260445198) (lf 112713432342661) (lf 112713432342661)) (lf 15638257831) (lf 3375485)) (node (node (lf 1261056277933637640) (lf 139650862661696) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 114912724033677) (lf 7674593222366639472676) (lf 114912724033677) (lf 114912724033677)) (lf 140203773485231) (lf 1135012667535679552)) (node (node (lf 7046897705) (lf 1152998479547695112) (lf 7046897705) (lf 7046897705)) (node (lf 14564384919) (lf 9002947964452679057476) (lf 14564384919) (lf 14564384919)) (lf 140754603065566) (lf 1080949679992766492))) (node (node (node (lf 13221601413) (lf 7527136367765052981292) (lf 13221601413) (lf 13221601413)) (node (lf 3825639465) (lf 7674584201973245181964) (lf 3825639465) (lf 3825639465)) (lf 17248821465) (lf 3490125)) (node (node (lf 122889) (lf 109963242962996) (lf 122889) (lf 122889)) (node (lf 57730333745221) (lf 1153040261392826382) (lf 57730333745221) (lf 57730333745221)) (lf 132506789388457) (lf 774704902311346204)) (node (node (lf 10671546511) (lf 8855401037858544992332) (lf 10671546511) (lf 10671546511)) (node (lf 1958031) (lf 1153035864822644772) (lf 1958031) (lf 1958031)) (lf 141303419347177) (lf 139646433132611)) (node (node (lf 3020251173) (lf 7969660047360073564168) (lf 3020251173) (lf 3020251173)) (node (lf 123709622509769) (lf 9002983999846767853648) (lf 123709622509769) (lf 123709622509769)) (lf 1157563658807279808) (lf 774706002963824670))) (node (node (node (lf 1237127) (lf 8855401020266358947884) (lf 1237127) (lf 1237127)) (node (lf 2072769) (lf 7969876222341210996748) (lf 2072769) (lf 2072769)) (lf 1990891) (lf 3318163)) (node (node (lf 5704687637) (lf 9298239976024551850036) (lf 5704687637) (lf 5704687637)) (node (lf 15638143177) (lf 7674728321559367811092) (lf 15638143177) (lf 15638143177)) (lf 68727060930637) (lf 86867056287774)) (node (node (lf 1368227) (lf 1144046255204073556) (lf 1368227) (lf 1368227)) (node (lf 16175079633) (lf 8781587019075087368230) (lf 16175079633) (lf 16175079633)) (lf 13724936101521842143284) (lf 7084306414808068325404)) (node (node (lf 15973343374) (lf 1153012773199069192) (lf 15973343374) (lf 15973343374)) (node (lf 1827019) (lf 1153051261475323992) (lf 1827019) (lf 1827019)) (lf 3375389) (lf 1080950779504394270))) (node (node (node (lf 9597722763) (lf 8265006131814288850990) (lf 9597722763) (lf 9597722763)) (node (lf 1581121) (lf 5534689832924518449166) (lf 1581121) (lf 1581121)) (lf 16443613413) (lf 3244397)) (node (node (lf 963870386419851410) (lf 7896125303430559924288) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1679437) (lf 8707691947592964833302) (lf 1679437) (lf 1679437)) (lf 8855504637150434525356) (lf 11677491246)) (node (node (lf 8486322021408760414342) (lf 882780298318929928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327403610133) (lf 8707800052675719594040) (lf 64327403610133) (lf 64327403610133)) (lf 1144050111280234678) (lf 9371729701549977747484)) (node (node (lf 925761) (lf 8781587002582412951560) (lf 925761) (lf 925761)) (lf 16980353229) (lf 3162407) (lf 95668786282536))))) (node (node (node (node (node (lf 155655) (lf 7896071247040891846696) (lf 155655) (lf 155655)) (node (lf 64325255864341) (lf 1153040260990173192) (lf 64325255864341) (lf 64325255864341)) (lf 8523604055) (lf 3424565)) (node (node (lf 42333143932939) (lf 112161863598126) (lf 42333143932939) (lf 42333143932939)) (node (lf 17248559289) (lf 6051207674188580175886) (lf 17248559289) (lf 17248559289)) (lf 15369543845) (lf 3309935)) (node (node (lf 5972877333) (lf 12885590080) (lf 5972877333) (lf 5972877333)) (node (lf 59928820162573) (lf 1153029266813255702) (lf 59928820162573) (lf 59928820162573)) (lf 69826572574767) (lf 12080021539)) (node (node (lf 22542605918217) (lf 140750642249755) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 9002983986652628320312) (lf 1761367) (lf 1761367)) (lf 1040507) (lf 7379517370382741323804))) (node (node (node (lf 2483134469) (lf 8855220876281263800364) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669463) (lf 6789068428839538032652) (lf 135802102669463) (lf 135802102669463)) (lf 1585320401457348696) (lf 3342661)) (node (node (lf 2080497675) (lf 138550143057966) (lf 2080497675) (lf 2080497675)) (node (lf 125358017388676) (lf 1153012773601722382) (lf 125358017388676) (lf 125358017388676)) (lf 16577781927) (lf 3506557)) (node (node (lf 1286173) (lf 13422461000) (lf 1286173) (lf 1286173)) (node (lf 8117504253868195217548) (lf 1153022670682914852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718383) (lf 1135017065582231619)) (node (node (lf 128105521160359) (lf 6789041405042750504968) (lf 128105521160359) (lf 128105521160359)) (node (lf 16577650839) (lf 9002983993249698086980) (lf 16577650839) (lf 16577650839)) (lf 141304358904033) (lf 8855401011470265925660))) (node (node (node (lf 1543626759) (lf 105564659515436) (lf 1543626759) (lf 1543626759)) (node (lf 106115288703145) (lf 9002749775282748817420) (lf 106115288703145) (lf 106115288703145)) (lf 942181) (lf 3424597)) (node (node (lf 663565) (lf 9298077846437966217268) (lf 663565) (lf 663565)) (node (lf 57729796874249) (lf 6789077440436839301140) (lf 57729796874249) (lf 57729796874249)) (lf 1049465172316979368) (lf 900805692213452828)) (node (node (lf 15101075615) (lf 9372026965513663807564) (lf 15101075615) (lf 15101075615)) (node (lf 6510223437) (lf 1153049058962374692) (lf 6510223437) (lf 6510223437)) (lf 7986913395) (lf 15033172035)) (node (node (lf 130303739076749) (lf 7969669054559328321544) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034163400) (lf 9076843033735778336848) (lf 15034163400) (lf 15034163400)) (lf 3449251) (lf 9371729702649489375262))) (node (node (node (lf 598025) (lf 131952938975276) (lf 598025) (lf 598025)) (node (lf 2072749) (lf 8560226075896518934540) (lf 2072749) (lf 2072749)) (lf 7047258181) (lf 3514795)) (node (node (lf 98966516703378) (lf 105565330604086) (lf 98966516703378) (lf 98966516703378)) (node (lf 128106595131529) (lf 8707800032884510294036) (lf 128106595131529) (lf 128106595131529)) (lf 132507057873101) (lf 1144001175226966046)) (node (node (lf 99517145063557) (lf 9298239994716249522262) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728595) (lf 1153049059096592422) (lf 1728595) (lf 1728595)) (lf 69826975260759) (lf 7895981168451274506268)) (node (node (lf 385065) (lf 9002839845076273135624) (lf 385065) (lf 385065)) (node (lf 8389402717) (lf 1153052362329145452) (lf 8389402717) (lf 8389402717)) (lf 3522845) (lf 131951999451166)))) (node (node (node (node (lf 1204357) (lf 109962437656616) (lf 1204357) (lf 1204357)) (node (lf 134702591025301) (lf 9076861008551869251592) (lf 134702591025301) (lf 134702591025301)) (lf 1843423) (lf 3391803)) (node (node (lf 42334217805837) (lf 1080959575597416494) (lf 42334217805837) (lf 42334217805837)) (node (lf 1613893) (lf 6125057700878335901710) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3162487)) (node (node (lf 3825377289) (lf 9298122889031309770816) (lf 3825377289) (lf 3825377289)) (node (lf 100344827885064449117683724) (lf 1153035863883120662) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507192090799) (lf 12214362166)) (node (node (lf 31338833174537) (lf 5460866824533992112136) (lf 31338833174537) (lf 31338833174537)) (node (lf 12618104422856315822162) (lf 9076861034940148318264) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 14020088513050675347548) (lf 109961632350236))) (node (node (node (lf 4630814725) (lf 810742496564248620) (lf 4630814725) (lf 4630814725)) (node (lf 1107986675685179542) (lf 1153002877862707212) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 15101321433) (lf 3457353)) (node (node (lf 11745222795) (lf 100067638165556) (lf 11745222795) (lf 11745222795)) (node (lf 1892567) (lf 1153029266276384782) (lf 1892567) (lf 1892567)) (lf 13282160193960349040680) (lf 3408255)) (node (node (lf 1279072873654468620) (lf 9372026963314640552008) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1712331) (lf 1153029267752779812) (lf 1712331) (lf 1712331)) (lf 62129856913489) (lf 1144026463994478659)) (node (node (lf 128105521160329) (lf 8781289765007005958152) (lf 128105521160329) (lf 128105521160329)) (node (lf 5973401685) (lf 1153049061109858372) (lf 5973401685) (lf 5973401685)) (lf 141304224686273) (lf 131951865233436))) (node (node (node (lf 10134560903) (lf 112161729380396) (lf 10134560903) (lf 10134560903)) (node (lf 516147) (lf 7231952416195958210572) (lf 516147) (lf 516147)) (lf 106994141370981130044981282) (lf 3473751)) (node (node (lf 10134659219) (lf 12080283700) (lf 10134659219) (lf 10134659219)) (node (lf 14027399365) (lf 7674584206371291693076) (lf 14027399365) (lf 14027399365)) (lf 7449960523) (lf 1008892084880957468)) (node (node (lf 123158188507292) (lf 1008923970718318676) (lf 123158188507292) (lf 123158188507292)) (node (lf 7584096337) (lf 7674674288259443916838) (lf 7584096337) (lf 7584096337)) (lf 68727329415253) (lf 1144046255204073539)) (node (node (lf 3154436111) (lf 8560027915313891016712) (lf 3154436111) (lf 3154436111)) (node (lf 778315) (lf 1153052360450097232) (lf 778315) (lf 778315)) (lf 3162383) (lf 7379517371482252951582))) (node (node (node (lf 109960357789828) (lf 139649520484396) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362592287) (lf 8560262104693537964044) (lf 4362592287) (lf 4362592287)) (lf 7852564549) (lf 3260771)) (node (node (lf 3691241495) (lf 12214501430) (lf 3691241495) (lf 3691241495)) (node (lf 8560262142083443753096) (lf 8707908119275567382548) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057823917) (lf 810742501865848876)) (node (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 1153055656166457382) (lf 14430134419) (lf 14430134419)) (lf 13798700558169410289718) (lf 9371720694350722990108)) (node (node (lf 4362444841) (lf 7969876220142187741192) (lf 4362444841) (lf 4362444841)) (node (lf 6241820701) (lf 1153056760509939822) (lf 6241820701) (lf 6241820701)) (lf 3490079) (lf 7084324435803647606824)))) (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (node (lf 31339772698647) (lf 1153056753664835592) (lf 31339772698647) (lf 31339772698647)) (lf 17114587351) (lf 3440961)) (node (node (lf 112711552835717) (lf 8855401021365870575662) (lf 112711552835717) (lf 112711552835717)) (node (lf 97926681115941660810297348) (lf 7969732108252646506510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040927463) (lf 3449251)) (node (node (lf 1261038683465875464) (lf 131954281152576) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 112713566560397) (lf 9003074039953478221846) (lf 112713566560397) (lf 112713566560397)) (lf 140203907735727) (lf 1008911876090257472)) (node (node (lf 2751766537) (lf 7969624018563054534664) (lf 2751766537) (lf 2751766537)) (node (lf 14564384979) (lf 8560226106682844512324) (lf 14564384979) (lf 14564384979)) (lf 14093884496544365527102) (lf 112160655638556))) (node (node (node (lf 13221568645) (lf 9297969755648862617644) (lf 13221568645) (lf 13221568645)) (node (lf 4362543159) (lf 1153003977374351372) (lf 4362543159) (lf 4362543159)) (lf 15101305041) (lf 3391821)) (node (node (lf 783713206178758790) (lf 9298023803242437673012) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 48933703852101) (lf 9076734911060837531662) (lf 48933703852101) (lf 48933703852101)) (lf 13282160193960214593576) (lf 711654507528044572)) (node (node (lf 10551960965571011592206) (lf 963882476215369804) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1958091) (lf 8781587017975575740452) (lf 1958091) (lf 1958091)) (lf 132507192107241) (lf 1335380)) (node (node (lf 1044936279962468488) (lf 6124985639985762959368) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510288981) (lf 8560262142076933308496) (lf 6510288981) (lf 6510288981)) (lf 1157564759124345024) (lf 139648446742556))) (node (node (node (lf 11208351879) (lf 11543412780) (lf 11208351879) (lf 11208351879)) (node (lf 1581237) (lf 9076626823570268815372) (lf 1581237) (lf 1581237)) (lf 1876131) (lf 3440987)) (node (node (lf 1946329107) (lf 117659824472116) (lf 1946329107) (lf 1946329107)) (node (lf 14564335817) (lf 7969822183543728963604) (lf 14564335817) (lf 14564335817)) (lf 130857723322570) (lf 1144000075715338268)) (node (node (lf 303139) (lf 15033172052) (lf 303139) (lf 303139)) (node (lf 16174948557) (lf 1153029267886997542) (lf 16174948557) (lf 16174948557)) (lf 64328208916533) (lf 17046683715)) (node (node (lf 131403384938639) (lf 7674593206973476683784) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810643) (lf 1153049062452035672) (lf 1810643) (lf 1810643)) (lf 3277079) (lf 8855355976573503766558))) (node (node (node (lf 1138699) (lf 7527136368864564609070) (lf 1138699) (lf 1138699)) (node (lf 4228243487) (lf 1153049057351761932) (lf 4228243487) (lf 4228243487)) (lf 16443580645) (lf 3260777)) (node (node (lf 118209782210711) (lf 131953610063926) (lf 118209782210711) (lf 118209782210711)) (node (lf 13758980235) (lf 7231952421693516349462) (lf 13758980235) (lf 13758980235)) (lf 139104127393965) (lf 11543273516)) (node (node (lf 88859811120682653817520134) (lf 139654083887216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327672078421) (lf 1153029269094957112) (lf 64327672078421) (lf 64327672078421)) (lf 140204310192311) (lf 8855220867485170778140)) (node (node (lf 925741) (lf 7969930263337716285448) (lf 925741) (lf 925741)) (lf 15101305037) (lf 3260709) (lf 7084333443002902364200)))) (node (node (node (node (lf 729663413244969092) (lf 139649252048936) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 93694038668630720082395158) (lf 7969633027961332547596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 17114587295) (lf 3178821)) (node (node (lf 918828891447050372) (lf 123156980039726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 125358017413317) (lf 9076536752677232869390) (lf 125358017413317) (lf 125358017413317)) (lf 16577847527) (lf 3391869)) (node (node (lf 1261056277933621256) (lf 9372081002112122585152) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 130306960629957) (lf 7969741127546529169444) (lf 130306960629957) (lf 130306960629957)) (lf 16040943791) (lf 918844280247222339)) (node (node (lf 7046766601) (lf 5460875831733246869512) (lf 7046766601) (lf 7046766601)) (node (lf 16577650899) (lf 9076734940747651481668) (lf 16577650899) (lf 16577650899)) (lf 140204243271902) (lf 10469670940))) (node (node (node (lf 13221666949) (lf 864785692092792876) (lf 13221666949) (lf 13221666949)) (node (lf 4362543145) (lf 7969732107153134878732) (lf 4362543145) (lf 4362543145)) (lf 17248821457) (lf 3244369)) (node (node (lf 5435940873) (lf 9371846808334429126708) (lf 5435940873) (lf 5435940873)) (node (lf 48933166948361) (lf 9076861011850404134926) (lf 48933166948361) (lf 48933166948361)) (lf 128108474212521) (lf 783712101566103580)) (node (node (lf 14966579351) (lf 117661435084876) (lf 14966579351) (lf 14966579351)) (node (lf 1071978771065159822) (lf 8560262117887677497380) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1085498367919587536) (lf 1080981565829988419)) (node (node (lf 3020201997) (lf 8707529810309797806088) (lf 3020201997) (lf 3020201997)) (node (lf 123159866687688) (lf 9076770976141740277840) (lf 123159866687688) (lf 123159866687688)) (lf 3162371) (lf 8855211861385427648542))) (node (node (node (lf 1368199) (lf 117659287601196) (lf 1368199) (lf 1368199)) (node (lf 1482925) (lf 8560172032700990390284) (lf 1482925) (lf 1482925)) (lf 1925283) (lf 3375457)) (node (node (lf 46732801187861) (lf 9372026952319524274228) (lf 46732801187861) (lf 46732801187861)) (node (lf 14564270217) (lf 8560172037099036901396) (lf 14564270217) (lf 14564270217)) (lf 68727060930605) (lf 963857187447791646)) (node (node (lf 88255274378863047984037892) (lf 16912449620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 123709085556937) (lf 1153035864956862502) (lf 123709085556937) (lf 123709085556937)) (lf 138554908754148) (lf 756690504942682140)) (node (node (lf 130853629116558) (lf 7231952413996934955016) (lf 130853629116558) (lf 130853629116558)) (node (lf 1728715) (lf 1153052360986968152) (lf 1728715) (lf 1728715)) (lf 3391773) (lf 10603888670))) (node (node (node (lf 13624254603) (lf 8855301942174068244526) (lf 13624254603) (lf 13624254603)) (node (lf 175926223028280) (lf 6051198666989325418510) (lf 175926223028280) (lf 175926223028280)) (lf 15906676933) (lf 3309933)) (node (node (lf 963870385950048390) (lf 8265060184905422045248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535388921925) (lf 9076626829067826954262) (lf 44535388921925) (lf 44535388921925)) (lf 9298240007368015970476) (lf 1135002771931029550)) (node (node (lf 8486322024707295297670) (lf 972852292208517128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135043605) (lf 8781587028970692018232) (lf 64327135043605) (lf 64327135043605)) (lf 1112522164304265398) (lf 8264952078723155656732)) (node (node (lf 3691421747) (lf 9002947931467330224136) (lf 3691421747) (lf 3691421747)) (lf 14832738461) (lf 3211559) (lf 810740297540993064))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265006128515753967656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987297813) (lf 8707908112678497615880) (lf 64324987297813) (lf 64324987297813)) (lf 6376054815) (lf 3424567)) (node (node (lf 3020136461) (lf 9298077843139431333934) (lf 3020136461) (lf 3020136461)) (node (lf 565315) (lf 6789077437138304417806) (lf 565315) (lf 565315)) (lf 1892455) (lf 3342703)) (node (node (lf 3825393673) (lf 8265105220901695832128) (lf 3825393673) (lf 3825393673)) (node (lf 59928551661581) (lf 7969930271034297679894) (lf 59928551661581) (lf 59928551661581)) (lf 69826438324271) (lf 12080930868)) (node (node (lf 3825541159) (lf 140750642700356) (lf 3825541159) (lf 3825541159)) (node (lf 48934106587159) (lf 9076770962947600744504) (lf 48934106587159) (lf 48934106587159)) (lf 2072701) (lf 8265006121918684200988))) (node (node (node (lf 4630618117) (lf 95669054717996) (lf 4630618117) (lf 4630618117)) (node (lf 135801968320663) (lf 7674512144379207122956) (lf 135801968320663) (lf 135801968320663)) (lf 1585320401457348688) (lf 3375433)) (node (node (lf 3154370575) (lf 139649654702126) (lf 3154370575) (lf 3154370575)) (node (lf 1761481) (lf 7674674275065304383502) (lf 1761481) (lf 1761481)) (lf 1892519) (lf 3539325)) (node (node (lf 1279038238836817932) (lf 1144024264971288648) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8707800064226900869260) (lf 7674728330355460833316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9372026984762366017710) (lf 1144024264971190339)) (node (node (lf 128104447402121) (lf 7674485120582419595272) (lf 128104447402121) (lf 128104447402121)) (node (lf 9076798002144061571222) (lf 1153040265016705092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304358904001) (lf 117658213859356))) (node (node (node (lf 2617368583) (lf 9298023798844391161900) (lf 2617368583) (lf 2617368583)) (node (lf 105565532897460) (lf 1153011673955860492) (lf 105565532897460) (lf 105565532897460)) (lf 843843) (lf 3359063)) (node (node (lf 663561) (lf 963869282075836468) (lf 663561) (lf 663561)) (node (lf 57730333745161) (lf 7674521155976508391444) (lf 57730333745161) (lf 57730333745161)) (lf 1080992019110232232) (lf 89620667334684)) (node (node (lf 15101075613) (lf 138552156323916) (lf 15101075613) (lf 15101075613)) (node (lf 7583965261) (lf 9076861023945032040484) (lf 7583965261) (lf 7583965261)) (lf 16443662547) (lf 1135030259721961539)) (node (node (lf 15906218125) (lf 1153003977105915912) (lf 15906218125) (lf 15906218125)) (node (lf 778333) (lf 1153049061915164752) (lf 778333) (lf 778333)) (lf 3514795) (lf 8855247890182446678046))) (node (node (node (lf 110512261111943) (lf 9298239971626505338924) (lf 110512261111943) (lf 110512261111943)) (node (lf 2072733) (lf 8707800028486463782924) (lf 2072733) (lf 2072733)) (lf 7047258149) (lf 3539297)) (node (node (lf 98966046916740) (lf 900819986669961270) (lf 98966046916740) (lf 98966046916740)) (node (lf 119311039013001) (lf 9002947938064399990804) (lf 119311039013001) (lf 119311039013001)) (lf 132507057873069) (lf 774711505823563816)) (node (node (lf 8412490009117514285188) (lf 9372026971011221946454) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839167571) (lf 9076861025044543668262) (lf 5839167571) (lf 5839167571)) (lf 69826975162455) (lf 8855211860285916020764)) (node (node (lf 532527) (lf 9076626821371245559816) (lf 532527) (lf 532527)) (node (lf 6510321693) (lf 9076897092324469669996) (lf 6510321693) (lf 6510321693)) (lf 3359007) (lf 9298239963929923944478)))) (node (node (node (node (lf 1335429) (lf 1080956277062533160) (lf 1335429) (lf 1335429)) (node (lf 12148056213) (lf 1153051256106614792) (lf 12148056213) (lf 12148056213)) (lf 17114603743) (lf 3350935)) (node (node (lf 112710479093899) (lf 11677630510) (lf 112710479093899) (lf 112710479093899)) (node (lf 46734412161093) (lf 6789140487533087719438) (lf 46734412161093) (lf 46734412161093)) (lf 7986864231) (lf 3228023)) (node (node (lf 5972860937) (lf 9371909865326282195008) (lf 5972860937) (lf 5972860937)) (node (lf 100344827939109294114947084) (lf 1153040261929697302) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175194343) (lf 1135007169977540662)) (node (node (lf 57728185999399) (lf 5534653800828964536328) (lf 57728185999399) (lf 57728185999399)) (node (lf 12617996333166656897046) (lf 1153051259327840312) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 141304224719085) (lf 9371846795140289593372))) (node (node (node (lf 9463472261) (lf 7896017206044386557996) (lf 9463472261) (lf 9463472261)) (node (lf 135252212498582) (lf 6789077436038792790028) (lf 135252212498582) (lf 135252212498582)) (lf 17248821471) (lf 3539273)) (node (node (lf 10671480967) (lf 864790090139303988) (lf 10671480967) (lf 10671480967)) (node (lf 1761415) (lf 7969930266636251168782) (lf 1761415) (lf 1761415)) (lf 108807456308923179341512744) (lf 3441023)) (node (node (lf 10537312397) (lf 138551887888456) (lf 10537312397) (lf 10537312397)) (node (lf 1827025) (lf 7969930278730879074340) (lf 1827025) (lf 1827025)) (lf 7584211049) (lf 117653516222531)) (node (node (lf 828755251310133384) (lf 1152999579059339272) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6510288983) (lf 9076861041537218084932) (lf 6510288983) (lf 6510288983)) (lf 141304224555201) (lf 9298239962830412316700))) (node (node (node (lf 11208302727) (lf 9371864818334892130348) (lf 11208302727) (lf 11208302727)) (node (lf 516123) (lf 7674674273965792755724) (lf 516123) (lf 516123)) (lf 1892581) (lf 3539287)) (node (node (lf 14161191059) (lf 1135006070466052148) (lf 14161191059) (lf 14161191059)) (node (lf 14564270277) (lf 1153012774004375572) (lf 14564270277) (lf 14564270277)) (lf 7181262891) (lf 10940022812)) (node (node (lf 123158188507292) (lf 1080981565829988436) (lf 123158188507292) (lf 123158188507292)) (node (lf 12396716473473078755400) (lf 8560118003799113007142) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 64329148440629) (lf 16912449571)) (node (node (lf 7449468967) (lf 8707601867903835865096) (lf 7449468967) (lf 7449468967)) (node (lf 680011) (lf 1153055658985029712) (lf 680011) (lf 680011)) (lf 3244303) (lf 100066161770526))) (node (node (node (lf 900812293645844612) (lf 9372080991117006307372) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8523358271) (lf 8707836057283482812428) (lf 8523358271) (lf 8523358271)) (lf 7852564517) (lf 3309923)) (node (node (lf 5838725143) (lf 8855401025763917086774) (lf 5838725143) (lf 5838725143)) (node (lf 12175328511995280900106) (lf 1153049057888632852) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 139104396091597) (lf 94568939421740)) (node (node (lf 88858040197222780681601030) (lf 138553498501216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16309182611) (lf 7674728341350577111096) (lf 16309182611) (lf 16309182611)) (lf 140204310421687) (lf 7527055294175667142684)) (node (node (lf 368681) (lf 8560172030501967134728) (lf 368681) (lf 368681)) (lf 8389369933) (lf 3522847) (lf 8264916056523206393896)))) (node (node (node (node (lf 1204363) (lf 131952670539816) (lf 1204363) (lf 1204363)) (node (lf 65424767508519) (lf 6051171644292049518604) (lf 65424767508519) (lf 65424767508519)) (lf 14967038111) (lf 3506497)) (node (node (lf 112711552966797) (lf 117659421818926) (lf 112711552966797) (lf 112711552966797)) (node (lf 97926681115943859833552900) (lf 8560027918612425900046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577798375) (lf 3187075)) (node (node (lf 1261056275651919880) (lf 9298239982621621616704) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 130305886871693) (lf 9076861016248450646038) (lf 130305886871693) (lf 130305886871693)) (lf 16175194287) (lf 12886237248)) (node (node (lf 7046766629) (lf 8707493781512778776584) (lf 7046766629) (lf 7046766629)) (node (lf 14967054551) (lf 8707800059272789360708) (lf 14967054551) (lf 14967054551)) (lf 141304358953199) (lf 9298077833243826683932))) (node (node (node (lf 10000375941) (lf 9371756731943835041836) (lf 10000375941) (lf 10000375941)) (node (lf 3825655849) (lf 6125057699778824273932) (lf 3825655849) (lf 3825655849)) (lf 17248821469) (lf 3440973)) (node (node (lf 122893) (lf 9371810779537410097204) (lf 122893) (lf 122893)) (node (lf 57729796874309) (lf 1153035863346249742) (lf 57729796874309) (lf 57729796874309)) (lf 132506789404873) (lf 756694358065217564)) (node (node (lf 10551960982613777399830) (lf 1080976068271833164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663119) (lf 9002947946860493013028) (lf 1663119) (lf 1663119)) (lf 141303419363565) (lf 688195)) (node (node (lf 1044936279962452104) (lf 6789068426640514777096) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5973385289) (lf 8707836094666878156880) (lf 5973385289) (lf 5973385289)) (lf 1157564759124213952) (lf 9372080982320913285148))) (node (node (node (lf 1171591) (lf 1135001672419541036) (lf 1171591) (lf 1171591)) (node (lf 1581229) (lf 1153022669072302092) (lf 1581229) (lf 1581229)) (lf 1925351) (lf 3490139)) (node (node (lf 3557007381) (lf 123157382692916) (lf 3557007381) (lf 3557007381)) (node (lf 15638077641) (lf 9076626827968315326484) (lf 15638077641) (lf 15638077641)) (lf 1941613) (lf 900806791725080606)) (node (node (lf 319523) (lf 16107044948) (lf 319523) (lf 319523)) (node (lf 15101206729) (lf 7969930279830390702118) (lf 15101206729) (lf 15101206729)) (lf 13724936101522781667380) (lf 1144052852273938499)) (node (node (lf 11745411214) (lf 7969741112153366380552) (lf 11745411214) (lf 11745411214)) (node (lf 1810635) (lf 9003074076237361938520) (lf 1810635) (lf 1810635)) (lf 3424537) (lf 112160789856286))) (node (node (node (lf 1006739467) (lf 864786791604420654) (lf 1006739467) (lf 1006739467)) (node (lf 8523341871) (lf 9076861010750892507148) (lf 8523341871) (lf 8523341871)) (lf 15638241477) (lf 3342697)) (node (node (lf 819742003734659206) (lf 138550679928886) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1925323) (lf 7674674279463350894614) (lf 1925323) (lf 1925323)) (lf 9298240007368016167116) (lf 1135001675037114412)) (node (node (lf 100617059377319) (lf 9372081028500401651824) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327403610181) (lf 7969930289725995352120) (lf 64327403610181) (lf 64327403610181)) (lf 1144050111280365782) (lf 95667980976156)) (node (node (lf 532521) (lf 8560226073697495678984) (lf 532521) (lf 532521)) (lf 16980386013) (lf 3309861) (lf 8264925063722461151272)))) (node (node (node (node (lf 1089541) (lf 7084333445201925619756) (lf 1089541) (lf 1089541)) (node (lf 93696104730989123407855638) (lf 1152999579327774732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1843297) (lf 3195205)) (node (node (lf 918828892453707914) (lf 9298167915131978907694) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 112163609419908) (lf 1153011674090078222) (lf 112163609419908) (lf 112163609419908)) (lf 1958119) (lf 3416479)) (node (node (lf 237595) (lf 8855355999663247949896) (lf 237595) (lf 237595)) (node (lf 121509793800333) (lf 1153012775078117412) (lf 121509793800333) (lf 121509793800333)) (lf 17114718439) (lf 109956800512067)) (node (node (lf 101716168335525) (lf 5534662808028219293704) (lf 101716168335525) (lf 101716168335525)) (node (lf 14430134423) (lf 1153035866970128452) (lf 14430134423) (lf 14430134423)) (lf 141304359002353) (lf 1134992876326518812))) (node (node (node (lf 13221798021) (lf 7896071249239915102252) (lf 13221798021) (lf 13221798021)) (node (lf 11511056563710617616424) (lf 8560027917512914272268) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 9445746397716005191888) (lf 3162451)) (node (node (lf 663567) (lf 7896125296833490157620) (lf 663567) (lf 663567)) (node (lf 57729259970569) (lf 1153051256509267982) (lf 57729259970569) (lf 57729259970569)) (lf 132506789159081) (lf 810737553593761820)) (node (node (lf 122056462221454) (lf 9298122895628379537484) (lf 122056462221454) (lf 122056462221454)) (node (lf 1712209) (lf 8707836070477622345764) (lf 1712209) (lf 1712209)) (lf 1153054011731837136) (lf 14362001475)) (node (node (lf 7315234853) (lf 1153002877594271752) (lf 7315234853) (lf 7315234853)) (node (lf 15034163414) (lf 1153040265822011472) (lf 15034163414) (lf 15034163414)) (lf 3293443) (lf 94568603549726))) (node (node (node (lf 73735) (lf 9371909854331165917228) (lf 73735) (lf 73735)) (node (lf 1482909) (lf 8707745985290935238668) (lf 1482909) (lf 1482909)) (lf 1089999768121016482) (lf 3408225)) (node (node (lf 83418980840616371454885892) (lf 138550545711156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15638012041) (lf 1153029266679037972) (lf 15638012041) (lf 15638012041)) (lf 62129722466349) (lf 1080950779504255006)) (node (node (lf 88255274414891845003001860) (lf 17046683732) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 132505178579145) (lf 8560262118987189125158) (lf 132505178579145) (lf 132505178579145)) (lf 138554908754100) (lf 8855193845887406506012)) (node (node (lf 4362461229) (lf 7674674271766769500168) (lf 4362461229) (lf 4362461229)) (node (lf 122060556353738) (lf 1153055659521900632) (lf 122060556353738) (lf 122060556353738)) (lf 3440925) (lf 1134993975838146590))) (node (node (node (lf 111060205011083) (lf 105564793733166) (lf 111060205011083) (lf 111060205011083)) (node (lf 1581241) (lf 6789068429939049660430) (lf 1581241) (lf 1581241)) (lf 15906676901) (lf 3162479)) (node (node (lf 963870386419851398) (lf 112163071557696) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 51132727140421) (lf 1153022669743390742) (lf 51132727140421) (lf 51132727140421)) (lf 9298226494919463764140) (lf 1144009971319988270)) (node (node (lf 1384489) (lf 828739301008433164) (lf 1384489) (lf 1384489)) (node (lf 102762974726248130400632900) (lf 9002947957855609290808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1144050110474928310) (lf 98966515908636)) (node (node (lf 1482805) (lf 1153035862943596552) (lf 1482805) (lf 1482805)) (lf 6510338135) (lf 3227943) (lf 98967321215016))))) (node (node (node (node (node (lf 1106053) (lf 8855301938875533361192) (lf 1106053) (lf 1106053)) (node (lf 11363446580124630417428) (lf 1153049057083326472) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8523603999) (lf 3277113)) (node (node (lf 5167620109) (lf 9371864819434403758126) (lf 5167620109) (lf 5167620109)) (node (lf 614467) (lf 7969669057857863204878) (lf 614467) (lf 614467)) (lf 7449944167) (lf 3482023)) (node (node (lf 5972877321) (lf 8855401031261475225664) (lf 5972877321) (lf 5972877321)) (node (lf 100344827939109294114947140) (lf 8707800033984021921814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13503521126143666995246) (lf 12080144436)) (node (node (lf 2751782921) (lf 140751984877656) (lf 2751782921) (lf 2751782921)) (node (lf 52232775720983) (lf 1153040264211398712) (lf 52232775720983) (lf 52232775720983)) (lf 1711436586065756252) (lf 8855301932278463594524))) (node (node (node (lf 2483200005) (lf 7084360466799689891884) (lf 2483200005) (lf 2483200005)) (node (lf 135252279746726) (lf 7969660049559096819724) (lf 135252279746726) (lf 135252279746726)) (lf 1585320401457315920) (lf 3408201)) (node (node (lf 9961448981879698046982) (lf 9372080992216517935150) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1892553) (lf 7969822180245194080270) (lf 1892553) (lf 1892553)) (lf 1908841) (lf 3359103)) (node (node (lf 10478164980977407000588) (lf 123158724870216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8707854109071898132620) (lf 7969876235535350530084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1974385) (lf 112155823800387)) (node (node (lf 101716168319113) (lf 7969633025762309292040) (lf 101716168319113) (lf 101716168319113)) (node (lf 1777753) (lf 8707908145663846449220) (lf 1777753) (lf 1777753)) (lf 141304358772929) (lf 9371909845535072895004))) (node (node (node (lf 2617434119) (lf 109962706092076) (lf 2617434119) (lf 2617434119)) (node (lf 105565532897448) (lf 7969741114352389636108) (lf 105565532897448) (lf 105565532897448)) (lf 876611) (lf 3408215)) (node (node (lf 1543675923) (lf 1008905279020630068) (lf 1543675923) (lf 1543675923)) (node (lf 12101460473106039078920) (lf 7969669061156398088212) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1080992018976014504) (lf 85767544659996)) (node (node (lf 12886196380) (lf 139651667968076) (lf 12886196380) (lf 12886196380)) (node (lf 6510223433) (lf 1153051257985663012) (lf 6510223433) (lf 6510223433)) (lf 16577880275) (lf 16107044931)) (node (node (lf 129753983254668) (lf 6789140484234552836104) (lf 129753983254668) (lf 129753983254668)) (node (lf 761931) (lf 9076861048134287851600) (lf 761931) (lf 761931)) (lf 3547567) (lf 98966650126366))) (node (node (node (lf 110512261111941) (lf 9372026947921477763116) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362592311) (lf 9002947933666353479692) (lf 4362592311) (lf 4362592311)) (lf 7852630117) (lf 3195235)) (node (node (lf 98966516703364) (lf 109963377180726) (lf 98966516703364) (lf 98966516703364)) (node (lf 128107132035209) (lf 1153035863748902932) (lf 128107132035209) (lf 128107132035209)) (lf 130307900154029) (lf 810740302842593320)) (node (node (lf 8412526037914533249156) (lf 138552827412566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 102158438002440724053245970) (lf 1153051258119880742) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 69826975162423) (lf 94568469331996)) (node (node (lf 7583834159) (lf 1153022668803866632) (lf 7583834159) (lf 7583834159)) (node (lf 6241820749) (lf 1153055660864077932) (lf 6241820749) (lf 6241820749)) (lf 3408159) (lf 138549069316126)))) (node (node (node (node (lf 1138823) (lf 11274977320) (lf 1138823) (lf 1138823)) (node (lf 1098979476296204436) (lf 1153052355618258952) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15101321375) (lf 3375425)) (node (node (lf 112711552835723) (lf 1135002771931168814) (lf 112711552835723) (lf 112711552835723)) (node (lf 42336097181701) (lf 7231862345302922264590) (lf 42336097181701) (lf 42336097181701)) (lf 7449927719) (lf 3252619)) (node (node (lf 5973155861) (lf 123158187999296) (lf 5973155861) (lf 5973155861)) (node (lf 100344827939109294114897932) (lf 8707908120375079010326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507192058031) (lf 105558753960000)) (node (node (lf 57727112241161) (lf 6789032397843495747592) (lf 57727112241161) (lf 57727112241161)) (node (lf 103367511432038939215151126) (lf 1153052358839484472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153060609204256988) (lf 918820091528314908))) (node (node (node (lf 10000343173) (lf 8855247897879028072492) (lf 10000343173) (lf 10000343173)) (node (lf 1515577) (lf 7969669056758351577100) (lf 1515577) (lf 1515577)) (lf 123709890961617) (lf 3162443)) (node (node (lf 11745222791) (lf 8855301945472603127860) (lf 11745222791) (lf 11745222791)) (node (lf 126458200129670) (lf 8560226076996030562318) (lf 126458200129670) (lf 126458200129670)) (lf 13282128667113555558440) (lf 3506559)) (node (node (lf 14832345237) (lf 139651399532616) (lf 14832345237) (lf 14832345237)) (node (lf 1958097) (lf 8560226089090658467876) (lf 1958097) (lf 1958097)) (lf 7584194665) (lf 123151745450051)) (node (node (lf 1044936279962468516) (lf 5534689829625983565832) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5973401673) (lf 1153051260133146692) (lf 5973401673) (lf 5973401673)) (lf 141303419248833) (lf 9372026939125384740892))) (node (node (node (lf 1122439) (lf 963864884029325356) (lf 1122439) (lf 1122439)) (node (lf 1007679) (lf 7969822179145682452492) (lf 1007679) (lf 1007679)) (lf 1925349) (lf 3359067)) (node (node (lf 14161207443) (lf 1144013269855010868) (lf 14161207443) (lf 14161207443)) (node (lf 15638012101) (lf 7231952420594004721684) (lf 15638012101) (lf 15638012101)) (lf 16040960235) (lf 10469531676)) (node (node (lf 15033958558) (lf 14362001492) (lf 15033958558) (lf 15033958558)) (node (lf 14027432137) (lf 1153022670817132582) (lf 14027432137) (lf 14027432137)) (lf 68727329300565) (lf 16912769148)) (node (node (lf 7449468943) (lf 1153011673687425032) (lf 7449468943) (lf 7449468943)) (node (lf 104576584825608356753915930) (lf 8707908156658962727000) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424531) (lf 105563719991326))) (node (node (node (lf 109962438189190) (lf 7084360467899201519662) (lf 109962438189190) (lf 109962438189190)) (node (lf 4228309023) (lf 8781623033578455236620) (lf 4228309023) (lf 4228309023)) (lf 6778560549) (lf 3178857)) (node (node (lf 5838921751) (lf 117659958689846) (lf 5838921751) (lf 5838921751)) (node (lf 1679563) (lf 9076861015148939018260) (lf 1679563) (lf 1679563)) (lf 132507057627309) (lf 11543085091)) (node (node (lf 88859811120685952419553314) (lf 9372081019704308629600) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 133055269986450) (lf 7969876246530466807864) (lf 133055269986450) (lf 133055269986450)) (lf 135805995245751) (lf 783712102706954268)) (node (node (lf 532525) (lf 8707745983091911983112) (lf 532525) (lf 532525)) (lf 6241755165) (lf 3178789) (lf 8855211866882985787432)))) (node (node (node (node (lf 1335435) (lf 9298239969427482083368) (lf 1335435) (lf 1335435)) (node (lf 65424767508503) (lf 6789041407241773760524) (lf 65424767508503) (lf 65424767508503)) (lf 2089183) (lf 3522881)) (node (node (lf 774704907278172292) (lf 9298122879135705120814) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 125907840344261) (lf 8781388847497343172622) (lf 125907840344261) (lf 125907840344261)) (lf 1908967) (lf 3219847)) (node (node (lf 1261056277933637652) (lf 138551351017536) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 130306155323589) (lf 1153052356557783062) (lf 130306155323589) (lf 130306155323589)) (lf 17114718443) (lf 12885450816)) (node (node (lf 3825541129) (lf 9002641686692668473352) (lf 3825541129) (lf 3825541129)) (node (lf 16577667287) (lf 8781587035567761784900) (lf 16577667287) (lf 16577667287)) (lf 140754603131102) (lf 1008892084881096732))) (node (node (node (lf 11074117765) (lf 100067101294636) (lf 11074117765) (lf 11074117765)) (node (lf 4362543157) (lf 7231862344203410636812) (lf 4362543157) (lf 4362543157)) (lf 15101272273) (lf 3457357)) (node (node (lf 5435940877) (lf 8265042163909842763828) (lf 5435940877) (lf 5435940877)) (node (lf 44535120437257) (lf 8781623034677966864398) (lf 44535120437257) (lf 44535120437257)) (lf 132506789404841) (lf 774708756574732316)) (node (node (lf 10551960982613777399822) (lf 13690896460) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1826959) (lf 9076734923155465437220) (lf 1826959) (lf 1826959)) (lf 141303419363561) (lf 138546787287107)) (node (node (lf 1417261) (lf 7674512142180183867400) (lf 1417261) (lf 1417261)) (node (lf 6510288969) (lf 8781623070961850581072) (lf 6510288969) (lf 6510288969)) (lf 1157564758318907584) (lf 7527046288075924013086))) (node (node (node (lf 11208417415) (lf 1144008871808499756) (lf 11208417415) (lf 11208417415)) (node (lf 1581213) (lf 7674728317161321299980) (lf 1581213) (lf 1581213)) (lf 1990887) (lf 3539291)) (node (node (lf 5704491029) (lf 131953475846196) (lf 5704491029) (lf 5704491029)) (node (lf 14027399305) (lf 1153022669609173012) (lf 14027399305) (lf 14027399305)) (lf 68727060930667) (lf 918821190502998046)) (node (node (lf 1351843) (lf 1135039055815114836) (lf 1351843) (lf 1351843)) (node (lf 16174948553) (lf 8560226090190170095654) (lf 16174948553) (lf 16174948553)) (lf 13724904574675183108148) (lf 6641584557038233780252)) (node (node (lf 15973343398) (lf 8560036922513145774088) (lf 15973343398) (lf 15973343398)) (node (lf 1827027) (lf 9076861052532334362712) (lf 1827027) (lf 1827027)) (lf 3522841) (lf 9298077834343338311710))) (node (node (node (lf 5033517067) (lf 7896071250339426730030) (lf 5033517067) (lf 5033517067)) (node (lf 8523341855) (lf 1153052355886694412) (lf 8523341855) (lf 8523341855)) (lf 15638241445) (lf 3178861)) (node (node (lf 963857191810515078) (lf 109964048269376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1663115) (lf 7969822184643240591382) (lf 1663115) (lf 1663115)) (lf 9298240007368016167084) (lf 963865983540813870)) (node (node (lf 8486285992611741450374) (lf 139654889193596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933972254741) (lf 8560226100085774745656) (lf 48933972254741) (lf 48933972254741)) (lf 1144050111280365750) (lf 9297942725255005323292)) (node (node (lf 925737) (lf 8707800026287440527368) (lf 925737) (lf 925737)) (lf 15101304989) (lf 3326245) (lf 8855220874082240544808)))) (node (node (node (node (lf 2483101701) (lf 7527055302971760164908) (lf 2483101701) (lf 2483101701)) (node (lf 101717107859607) (lf 5534689831825006821388) (lf 101717107859607) (lf 101717107859607)) (lf 12986944728738600517712) (lf 3227973)) (node (node (lf 918828892453707908) (lf 131953073193006) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1026932878649892996) (lf 7674593210272011567118) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040911015) (lf 3441021)) (node (node (lf 253979) (lf 112163608428616) (lf 253979) (lf 253979)) (node (lf 130305886822541) (lf 7674674287159932289060) (lf 130305886822541) (lf 130305886822541)) (lf 140203773452463) (lf 1080973869248479299)) (node (node (lf 92919941079177) (lf 6051171642093026263048) (lf 92919941079177) (lf 92919941079177)) (node (lf 16577716439) (lf 8560262135479863541828) (lf 16577716439) (lf 16577716439)) (lf 141304359002337) (lf 1144000075715477532))) (node (node (node (lf 1543577607) (lf 8265006130714777223212) (lf 1543577607) (lf 1543577607)) (node (lf 106115288719541) (lf 8707601870102859120652) (lf 106115288719541) (lf 106115288719541)) (lf 843877) (lf 3375445)) (node (node (lf 106505) (lf 8855355988668131672116) (lf 106505) (lf 106505)) (node (lf 57730333810761) (lf 1153052356020912142) (lf 57730333810761) (lf 57730333810761)) (lf 1080992019110461640) (lf 810733699330375708)) (node (node (lf 12953313437) (lf 9298167931624653324364) (lf 12953313437) (lf 12953313437)) (node (lf 5436448841) (lf 8781623046772594769956) (lf 5436448841) (lf 5436448841)) (lf 1153054011731804368) (lf 1135024762163740739)) (node (node (lf 7315234829) (lf 6789077433839769534472) (lf 7315234829) (lf 7315234829)) (node (lf 14564376776) (lf 8707908152260916215888) (lf 14564376776) (lf 14564376776)) (lf 3350935) (lf 9297933719155262193694))) (node (node (node (lf 73733) (lf 123156845821996) (lf 73733) (lf 73733)) (node (lf 2072757) (lf 1153029266142167052) (lf 2072757) (lf 2072757)) (lf 1876069) (lf 3473761)) (node (node (lf 810733704834072708) (lf 139650057355316) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 128107668906181) (lf 7969930269934786052116) (lf 128107668906181) (lf 128107668906181)) (lf 68726792233005) (lf 10603749406)) (node (node (lf 88255274414894044026257412) (lf 9298167937122211463254) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 132506252353741) (lf 8781623047872106397734) (lf 132506252353741) (lf 132506252353741)) (lf 138554908639412) (lf 6420241642551826022428)) (node (node (lf 385069) (lf 7969822176946659196936) (lf 385069) (lf 385069)) (node (lf 6510321749) (lf 9076861061328427384936) (lf 6510321749) (lf 6510321749)) (lf 3473693) (lf 117658348077086))) (node (node (node (lf 1155085) (lf 9298023799943902789678) (lf 1155085) (lf 1155085)) (node (lf 17248559289) (lf 7674512145478718750734) (lf 17248559289) (lf 17248559289)) (lf 16443547845) (lf 3244399)) (node (node (lf 1543675913) (lf 9298077853035035983936) (lf 1543675913) (lf 1543675913)) (node (lf 59928820162629) (lf 7674728322658879438870) (lf 59928820162629) (lf 59928820162629)) (lf 9298240007367613317292) (lf 98966985932852)) (node (node (lf 2751782949) (lf 828739305504964620) (lf 2751782949) (lf 2751782949)) (node (lf 102762089264516544363790356) (lf 9076734934150581715000) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9372058511608756486326) (lf 9297969746852769595420)) (node (node (lf 31339638464533) (lf 8560262102494514708488) (lf 31339638464533) (lf 31339638464533)) (lf 8523620447) (lf 3260711) (lf 100066832859176))))))
set_option maxRecDepth 524288 in
private def p19169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9fc0d284c308e6338c67b8c1e99c72cbc11182b1163e31fc671429193922cbc02d8291163d30e661c850699f7048c674c279028d323e2258c39967214dc29c8ce88cf71a3c33f462184460ac459784c50a4e130c22f8471166206fc1828c390c42196433d84e10992323a67cc223056201aa67bc02f00d933d62838cf38c0218343424c3988ea2c9422f8c3900520a52678c13901ed33be0168a3899db33945654ceb816a32dc51c46098d521824128422384460154548804f01722722170c2e1164933a659984c9166132d60aa81871969337e205843c987311d42398c39164933760be806e84472cbc11189c905ba337416e8b1f19d231fc5968cdf00d533a65788b1f05ba3386670806a983f2cb45928acb06ee2c7c59a820f183d339e0ac8c0a99c7338c5784ce5805e01aa666cc630a8615ac666860099c701b4670c02f02022b2a66fc02f021e2b2a66cc10319b133760d5806e99b32b2c667c02f00d1331e0168068996f00b40354c8f996e2cca13fc499034a0b8c6634223965e09fc1488b1f0446323c5788c7f165a0434565803519b2333c59a4cd988ce11ac5988cd91649323e05c8c8f1521335e01c8cd6997f0bbc19d4c6382aa318a167c215042632fc59b4291820a04445788c7f1659088e030805d044609fe05f8a388447336c1118b3704fe2c642488155191e2bc409c8c6b039205c42fd86970c3a31fc5968291059e2c9263fc49718fd323e24b810701fe2cb456582d9191e0abc177833707260f7461ec431078509fe05f8a39092e09fc61e8b1f02222cb463fc2d918fd0b3e23a8039059e0a8213fc27f19b702e4548427f95e2041c07f8105165a2b2c58f82d9006a04b464781a318e6131419c825b049213bc13f853c99b311c401c82cf19af0c7c14f4313863a0c4c1ee4cd587360f72111c0b9152212545968cb1020e2bc41d18223027203e2669c41107b930e61bd8b34885710ac1e0429180420a1405f8a3905220a4c17c8377191e2b2a24ac49505b230e2647c0350172323c5484cd1825a00d404c4ccf825a082c2ae4ccd8c1a1a42665c15902f11a2e34a868a9993125c1678cc788ea130a662c107165932e623a8cb899872ccc19c8a9098c712446314cc188ea0a8265fc3a315e132f62ed85e6997300ec65c4cbb893230f265cc2df054132de29b8b38996b072c0b84cb3820e2bc2658c111163d32be0968035189532b60b88c8b99161802655c00700220382654c4390785329e0868aca994b01640828af09947001c0088ca18416039264ec0070022327264fc4391671149622c8524993b04b40704c9b839a05c22adc4590ab53266142846b06ea0a4a62bc2d118ad325e19c8b32992b0ddc14943bd87860a941de4c9388fe0b82648c035191f04b46324c8d843231e2645c60d0cea12aa09dc13b18e13226025806c990f1284642c04f055d31a60168c68990711cc2614c7982aa31e2640c0fb001601aa63fc399055d31f6005800701e931ee00380f698f3122c023817298ef0ba40374c0b80b6302a07ec02d00d2003c04d40f981fa004407c455f847622c22aec0cb01bd13fe2a8879a89f7157c228855c889f13fc22784fa98eb089411181ae98e701e404b4c71819603da637c44d089e1492636c0cb01c931ae03c80b298d301e404d457d819601e400d45798af2115c2be46ad843a1ab4302c6930c09126e24d85950aed319e24182a298cb01e404c4c63842a05ca630c5f30d131a043444c5f8076038262ec4ad18b705c462cc6170cdd0df61be869f0c871a4c32142e185c2315e01982a098ab11742a383dc8d370b7c25f415f82a6301c0af45c18d36170432e842298a70a14148415b82a6056a628c04b00d5313e1428463056a0a422a2c54507b9313623182b9095d312e06580e0813f106c2cc409d813a002404f4c49823e09bc0758134988f137c2c443c78cc2198c30a430f881a311a185c30b078e0c3a623c5a70b310e3e1c780e78b8617a2071c11d08460de4094407181c6002c073406f80e2001c0374c4580760a72621c4250b2631062e2865a8bab1a4c2ea4c3f88ea0a6a61ec159043e068c0bc4c3b8a5a121c2584c39872e0aba61bc56b088612ba61ac473098130ce0a783f7028d30c624b82ae985b04e461680b2985f00ec0724c2d802a03da615c439029d109e2138793185302243b34c27819603ea33ec6950cf90cb6195832d184b0e741ee4c23890600f414f45f78cb218822f8c6970be116fe2df85f69843021c0448764983f080c4654c1787e60bbc1a883228bcb305c2f24c1d8a0207622e4c5e50b92196c212417b82b205ea60dc0cb01e930662918c14982f1aa432d4c1581620762609c6490849304620b85230b31303e0ac84a502f5174634085d08cf31a3c33c4c0d8d2e1872605c4a502f1191635486449813176c32e464997de19722e1c5c30c91301e31086590be9180e30186930bb9301630e86970ce1131e30186930d3d1316262844d098d10a621486a2980709dc3e54bf78b022fda600cbf904f52ffe30885db8d3a176a5fec3f109b616225fdc11d07e204a25fccbef0c212fde1f8858697eb11fc1504bf38bde185e34a85f88b8f171c30b4bf18196006a5f7c69d0d352fb630786a78d5217922f5c6af0bc3198c2f545c58d521a9a214c5c50bc1109e042808710950f1621483c5084d) (ReplayFast.packedGroup 6 0x16f4002416988b213da0b3c15902ed05960ab81688277055c0b3412f82ae0592078c4170315029e250822080eb015c65d407380b6303a01fc03f01e2012c03a827f163e04bc16d8b2d021e2b2c0658159005e006c039817905a22c9423182b1054a089407d8c71166e0844098813909122a4433a84af0cde19cc34a86810b96181c0538179007e03c403a827f163e04bc16d8b2d021e2b2c02582a5044a2cdc24482b105a22c94231813b01960564017801b05ee19d425786710d2e18740008c99059d029e01f802f01e2029c05a81e5147208f409681fd0ab904be01f80f104fe2c7c252815900960abc1cc839d07422cb40878acb005e032c00d82f707ba04bc6254075963205e40c48179007e01d41688b2505b62cb41588b19091603c44e48c4d159619bc06586950bf205e42458155007e03c402582a5039203dc0b98139008a2a4203acb19007e01d458f8cdd02f2122c0aa803f01e2012c0c68b2d05c20e641578c81093a08442e68b32831b05e4245818d06722ccc60d8b25057231344e4867115961a5c30e8667000230ba0c6c179091600fc078804b1522174c59282b9139233b203acb19007e03c4025818d190e0abc59b849d166601d4548806b001633c22e9c0450c0205e424581550396174c656418d81e20e6459681791632122c01f804b031a01ac019802f164a2b2c578c2b9139117360e6852d191605ba03ac179031a00fc078804b008a074463185fd0d1e1734035800b005a03dc51c813100e9180601f817908c2118c59a860116490b3e6258b35025e0b3a13fc1a104fd19d60cc81788ccf03c4065803f005e2ce2306c48b02aa199c0b941c9807e0b4459282db165a0ac415281790916084401f80f1009603ec00580cb1596316c4e440f1807e2bc4078804d03922c7c0808acb19ca072458f8af102122cb416d803e8c0311fc62b45ff8a2a14ea2e9c03f02f214bc598847b18ad072601f81c9165a03c40d082db00dd072601f80f10342013466c8af081e32bc458c81c901e22cb40818acb02f2011c0c480f1165a122c0aa85ff1522072c0b886010c1a19d42e9803f02f20b446268b248bff00fc017804f02f2122c03582b105a22c9423185fe9673326462145ff965e325a2e9c03f009e33aa078c03f008e013c0bc82db18fe2cdc10c818918f218042ff860d0d0219d42e98c9f167233b406380f102620a0c6154c9f82f2062401f82db05c2013c2458383055e1274599852d095507260e48b2d15e2042458f4c9b80660b4403643bd80520ef264ac015012d2cbe0c48b2e991f12243338c8c98ff0b6c1cb8c8698bb133c27a4c5b82fa01a2621cca1166901d603a80a6987b11ec66b42258196089261dc1fd01c930e630686008b2b16542bc4225844a03ea61bc02f18a10b8601f817908be118c1704c2f8312055461d81cd18b5307e1778326983700fc0198c0b809201aa597c155039a14b462e49c98052313460283bc8ccf316425746418d3a19021dec28508c63252167c54507ba033c1b7429382aa07440b84223850a0a4a105c15502e500fe4e4817903360ef4162820b0706199c167803f165e2c640838af100b20e8c59b810d1596302c10882229817122c0aa81730c02183433a8691186d2cbe13f8cb2859f199c4e483bd02f2129c0d8805b020e2bc410f810d1596088e60d813919b5082e0bc89c9077a0b140cd8667165e00fc0838af104fe2c6424582230c02183433a810d1596032c62684af164a118459a820b185d09fe0ac827e844705e42458155033605c411182ce965f199c0bc89c9077a129c0d8805b020e2bc410f8c27194d1a16055801a8ccf272465883bc8c43055464d403f808200fc0ac8b18877b0724596403f808200fc58c8af104ff087c6054223891632d20e4cc9f0779062e291859a82f3088c158818b02f227240278b2f035633dc5658cc9164a0a1424b862119de01b20bcc179030e2cbc11182b103922bc402c8c7f165a0aec592847504fd072633381790432072459b439f873e335233fc05918fd199e1118b2f0cfe11d459282bb165a0ac433382ad077d199e1118b2f0cfe11d459282bb165a0a142388b3108e62cd422f81790082055424b82b1055e12542088393166e12442a181730bf61a5c333844b187a13241ee8333166519fe11182b10cfe2cb415d8b2504ff09fc6534337866e0f7233fc17902aa010433f8b37092205cc2fd86970cce088c1588b2f092e12fc0c5868500b22bc407f8acb194632e459a8b250a8611ac1428c8e8d0b05e40aa80410cfe2cdc24881730c021834342822305622cbc24b84bf0a4e0abc2088393187a0f7419a833315222ccc0e58c388cff088c1588b2f092e088457881c983923312110c05907460aba0e4c22305620e5c1df41799632062c597849704460ac40d18c83166a016c0ac817904422cdc2a1821102ee07241578383098a130c293851508e22ccc598848d0992141c33f868f0d1a15aa167c1cd1985062e58f818b009e0b3c596810f19f200bc56542cf965e062c0278c7f15e2088c1588ce1163d09fe01d82a083172c7c4e48ca504fe2c6458f89c9165e125c11182b1055e0e0c1678c1f166a062c59b8495165a0aec59281ad1991062e0c580410922333260fc22305622cbc24b827f08e606b4261429187fe310a13fc22305622cbc24b805b0522)) (q (ReplayFast.packedGroup 6 0x10fc026806a80db0ef40268cf715de01b410181ff17ca2d140188481027501b6026837717be0664036843f806600c45d6843f16890dde1de804d00ce0ba40d28377093233dc5a28c8315de06445f282050ff90ef603384b1077a2f7c17481a50932320a1dec0670962324c5d681fd009a066421f83bd168910fe231802b02ba17c43338671087e12ac15a84870ab912c6026822f0962083c67282db00cd12c602683bd8062067c0344377835200c450a41e1805611bc0f081ff0c4616fc0ae41e186ee088a065c02b08ca0ef4111861b181a185c338817103c212b2033cbd700ce00740198031005e00b45d68b4515de29d41bb81bb019633740dd8a3d147202d455d43bd832a0ae451e40cb85620b7451e819517bd019e2958bd701962aec033817d0c19019e02584b116ca314415882d105ba0b5c5d68bdf178e118c2458531095a019c3388a75181a01e434783bd168a2bbc0ab8bf08963012c035815900960ac416882dd05ae2eb45ef8bc70a6210fc3388c0d077a12c4577857d14e9032e295804b17ae028462882b105a20b7416b8bad17be2f1c231861f0a622d9413f8b8b033210fc3388c0d0be20ef457780cb00d2067c32c46678a6214b42aec697178d14ae3548a75005a013c2958bdf05ba01aa295c04f0a561aa453a802d0aba2d94035861f8562199a2aec04f162a1aa453a802d17ae28d4034452b8d5229d4016804900d21aa453a8b1517ae05f434a8b450c3e28dc5b281a1034a2f7c158804905a214ac5d6868f090e2f84114855c946f0ac434a8b4502fa0b4416e8bad17be14ac245868e8c3f1aa453a8049196d124e249861e8d0f07343434695834e1a52354cb1517ae02d455d8a370d5129ee018806a8d5301243544a418062071a51ec46f02b6301c1114a3985661a4a51bc0c305ae2f1a51ac1a10d29285623b89c98276096c09746a980d600bc0818aee8d3b120c097469b85ba01ba333c2d105ae199a34bc32f17c11a560848b8a8d270cc45e3468f805611942568671181a17c4629815b05f206dc634452b85ae2f1c295868786722f82333cbc7175a06243288aba8cb32d140158c3b02b9194624586668653087c039844119cd063e245818f02e10c9619283d506511656277853a8abb074c24f817a888305d405880f880cf19442584065807e11040328659009a019c54182db15261574034802f020629ea2aec1a10d0d019e16e8a9505b609fc54682d1151e01345498595056205f403380c30a62285421f8671181a1a3c1de82f914f604b42ae825b01391a3e6278029195e29ea343c1091519165666785948d03108c0e4865c8ceb04b410746338d56164a300c3d707b60cea032c441007e019432c8a8b05620b7402782d1152a2a3c24581890a6218043194673883a053a336c3ad12c119ae17783208cd310740a4460d809601a22c7c3f50b1d18063388c0d0962331c50a406588820b740324595821e29ea032c03f00ca02f454a4065888200fc032817d05620b4405e8a8b151e011c3008463152e323c3068a9b0422165454e40658882019401f466788c614c4256866f0c2e18da032c1af00ca019c0be82db05a202f45418a8b15262a3c2458af114f6032c613824101c9195e09680708c57151c1b7461d87e60c82220c657088112c6012862a890b050c47b44418c9e19642428a8b09622a5401f8a830a62013c0c4848b008e321c3188a9b152e32340e686070bfa110430e4663883204f2317c1cb02e112c632c84b10cae2a2a258c4850cb22a0c01f84b10c9e2a54317804f190e18c4245803319262a6c54b806d15320864295817d08c2322c63c466188ea0a7a32cc0bd007d195e0268618896300fc25886558066013c035463b86760bbc03d80988c730ddc31c461f8a6e12fa259c2ef06450d9e1b3861e8963013c618863b164e0ad459d443f896610fc258465388f6307a327c04f186118f620d813c85e70bcc03e4485809630c4037803f00963144019802d02fa002c07d863d003a0abc30c8631090a193c54a8a15152e2a3c295862b0ca33014319464f82fa084431e80b7147a28d45208a37008a082c2958c590c6518f631780b7147a0ad451b463b857e0acc59446398c66118c0148671181a088a31bc0450396122c0b8463388c612b2318c49d055d18be54a82b5151d18ae1808c4e8c5311ec14f461d8cf6141a30cc4a5055d038e1f280e28c170144640460789162cba300c48b185d17e601e8c668bdb014461645e38b02311a2c5c4750d3504a608e8128826f047c09b42958b02162a0aec15302b904ae08e812a824b04740924127823a049a0b6c285052904d608f81348267047c099415582aa05b20b8c15502e105be0aa816e8b23160c2c845d78b022ff22c3c5810b0d16262c085888b27160c2c943bd85720ef22e9c6190bd9173e30c85e28b9b18642eb42218cc608822e5c6630cc116f6331863882f319640bc41738cb205ca2ddc6870c6d12be343862a81931a4c064444b8d2618a20e4c69d039105de34e8176879f1a7431942258d5208921b3c68f0c75063634a818c83171a540c540058d2a0012176c66d08950b86335844a859f19a422542518cae0f3a11ec653079d089632783ce844319541e741c98ca20f3a0c6c63d06cd062e31782ec82f318c417641778c160942064c5cf019100162dd800482e7) (ReplayFast.packedGroup 6 0x2f5c22e4c8f84ee101c64782f6997701845038195139d32e64ec8189140d316e4ec817f139d2f7e1f88bde937b040c4de487998b621e265ac04900d232ce00480b28bd709cc2f54cb1970e2c340828a02995b00bc10745eb8a0631642f582f6994f07e44b5460d98fa1832652cc97029d0876075821c99470ed44a94ca1880e312204ac09507f6307a133c267046609ea64fcc610aad32662b9859a992f145460a4c4b8a02312a251c4110c31014e07880530946075a649ccc9064902b628880ac9897028455d4171808e05c2358cc4b0d61323e2f58134991b106428a80b11575085e136821695170bdc5458b3099170c145b643d187a22722644c411157531662038c589907140429d42178d321a9410b8c4a815b105c2cc40a9815a02a2640c273026d31fe5f785888d0b02bc3424c6987e231a40944c47814a09cc6234c6988522fda1aec35d0b2902a6054801a98cf25ac42f8c410f512f5e17a84d2900b0fc45eb8c428ae307b440241198baa04622b6c5710ad9014e0eb81d900a6332a3f6c1f503de1fb262dc1e31009316605281368af71144226857a965b2cb462447f583ea07943fa4c53812a0542626c41b0b35147e28f845c8adb15b422e4c4b8b8e09ea623c405026d2a3626c8a8c98870fc454d4c418bae0fc42148a9a98771424286845c947b0d5c29f450f88220cea285c50b0a1e1172305c0350c150a462c182908ca30ad43284a0b84ea282a329c2ef0ca50b7e23a82de831f01040c7462f805628f2090c0450c5d032609080c8831b0a240c64179850e05e20c5c287031530b62038c2c8caf09c432b4c1b8816306a602c40b18092f861f98be08b0f0fa42c34637831218da607c419181d00de23e80368d3b00f434e461980b61862617c2770d4e17142038c2d026a158407483a481170fbc0454c2d84ee1642615c3e9184f035c09446578806195a60dc2ef06a20cea609c3f306be10f210bc4070d4e171409a82170b21070e1f781c2981f02c409e46538ca60c8a606c3fd07ca108a603c0f30cc530161f9835108790e3e1c7813487ab0cec1ea843c98071014076813497fb0eb41e24bf584e2300a5f9c423188216425f8c41b0b2d027e288809e97cb0fc40954be185de0d441934bdf82562f5e2e786a50b112f1e1ac843c82cb059419d4bad80761aa25c5c5c9026d2d961a98c1e8387021c095416580aa31aa01bc0370386059218dc31106360f725a2c03b05452cee23a8c568f9b03b407787cc8ff31fe40f288088c730ae431c460788c60ae43034b39805611bc0ad4b378672075218bc2cb062d2cd66098588825f00dc09744c188e21302097c47d038604ba599cbf302b52cc62038136965f0fc42c44b2d97da09ea033c05b00cd130629c84c089331264260417197e605c222cc45909f9008e0ca8022862f11ec18b829e9653115427e42df85be130a565c40115952c9e135827a8117022c0954b2589c613a422e4b1f87ca131a58cc3fd07fe243258ac3e5153630242114af187ca2a6c577cc0908490f661ed83d907492b2e09b85e58bca108a55dc353197d2a6e042812a95330adc15a8a06952f2e744f882c317552a560ba81da9523113422a84fd0a75178e29181da883f0f8420f85e2951f168c289c5130b311a7e1e983a487030e0434f42f784ee101c2c9407d85ee01f2292c4570a492a361f685888c5703343154a8b81423072541c5830b0224c253ac17503ad28e61f685e2946f14042c943818c860e0251ac4fb17b9139627584e508b9285613685908b0f15442c34a0b8a06164a4e4c3d9064d1aa623d82a08d430f6c19342098412161a34bc5c50b251a561f8869389aa1622347c2ab08b9107e35185cb083d1a1e2f58136898f03540944209898e0822333c929076a255232cc4df0f59195e2b485908c9f0c242dd85de8b7b16f4351430d8d4216ec186462182ea075230fc2dd0c9d182e0b2809500e115f6241803d1391157602b821f199514ae01c829c8047119401144b1890600f41504441872a0e4c1ee406d807201b218cc2a50881063e0e8818e805300a45058319018a1a4a240c03b17e90cde19a8336887f123c31043bd825a31ca18cc029141602e455d42e5886e0f0a115c20108da0572101c0391981059e24b813b85b2130a033c4a502cd00a60338029009e0b6c65b406d86320a72014ca7500ce00a4172806c805329d40378029171605f40d381ab03422d145ef8b6508ca008c2f786170c6e2aec198806d81862f1a026cc53180a12b2014c04d16ca00a42478be106720cbc55d80bd178d00a603680288047008c0dd815a80db019c0368b4508da11bc09d406d80da2f7c0268b65030a08bc03381a9087e2c5411582130ffd00a60368bdf009a2d940c2822f09022c54115821306ee17ec2f88029168a06a43ff402980da2f7c0268b65030a019c0148bad192632e45f28aef04060ef2014c04d16ca0614015802902ba056c57781fd0376195c53a448180da2f7c33f8066805300a40ff815c887f0ba401881a919110ef6013815c86ef011c109820a80db01345b2818500ce122c16d866706ee12ac33786170c6e01b455d804706722c545f08399039a05bc108860a86ef019c231846102772eb46498be480db122c31b81710d0e2aea026c06705b601b40cf8b45027607fc577804d19c904ee1bb8bdf0332))) (q (q (ReplayFast.packedGroup 6 0x2d0c0c48b1c84e309c41484d879afa2c7a54cca99152d2b1e0858ac697db359c5f68b26923b0d2c48e4d8584f2052a6c1c3ad01da17921e3c3c704f536066a080ac9aff09e469f446f81b211ba510cc09163d26ce1398d6a8c27046c2ea861304f526c611b827a852b288c5108201037a0a52030c061136605fc4d84d7d98120f1255bc343084911a62348ab69af706f459c41bb837629b269acd350d45057e015815e885310a45fd4d798c9e070a6bbc65d0bb630aa347c2730d1d193e043864e9aeb1774321837e9ae709b413d442988522cba6b8c4d500fe2f7a0ecc4cf03b1338e67180968ff7338c668475b81b203543ad47578ff6035c3ab4d6f89b60f8c2c44c0198022cba24ec49d08b90b9626c84db10950b4e16982e49adb08cc48941dd90c6227c0ee89129a77069c0374ab7837a056a51dc1bd147510be217844086830d0426c8ab6822f035c08b88788a07140c148468f869602943474b8b89b62ada347c40107c62e2a237c0eb189208c4347415f88de057a630c1091389110e01583750402110c1154a15840a2b42358c6b11429278e1ff8d3b142924d61ba89e290a3214426f893487af0f5c21e491d868e0d0c48e415f82be05b25e6c03f179a08045c0444398c2110a65ecbfb197a04d26b5c4c7197a300a356c1fb0d59331625b853a8703161c2a8838096bf3324335465187de3312055c1890ca101f6055807c966b007c01f40cb8916032a55bc3e316691a5e1ff8697084527fe1cc8d6093d727ac15a89fe95432d7c55081cd156d35a65ff812a9a6f029469b4d6784d6300a640c0a5190135960e1876a9ac702e405a80bd1321262606280c31311358602c82ae9a73003c0038096853f00e414f49a79a72358406289a69ac334e45564d5f992e34c25aec3e107be24da4eacb5d13fe06244ea4d5d889a0aba69dcd3b0d5d1a5e34b865a9ab701cc60386188137005c04b4015802a002c04d4d5984da0a426abc2bd1721355601c82a09aa727cc58280ff15bd29960de81bb14c93546611829b188a11fc107455b820a2c1223cc4790ab613f26a7c9f3017e29826a6c0c313252d760c3819b16b9352e2b489088f1f0f941f083df0f1d2fce4c780c313b92d364c889f7060a27a24e8c3ff17e506165a68185031206644e84185969a275c0c289e088b3114422c4b2984ba107467b40b3889a2ca2004c009000e02ca6a4c3e307ca0f7c3ce4c8b99162de26a3c8fd1086022c3c44d4588f60a6a2f2c4010bca04d26a1c2af08ae0dba1cdc39b066d248e1d983b71245350612e85a51a7f10740a84d3d87c60f843eb487783be21da40ecd2d103923fe1f183e111fd34ee2e584249a7302e405e89f2903b20740f181df0fd5207640e81ed0fe52d7e0e781cb16bd0256277835301290ec648183b111ed34de1398aca9a6334c443e81e3101134d62e583c49a670eb41d9894e9a6307d43fc4d2f876e018c1a382c69a5b0794695c1ef104934a61d689089a37077c43e484583be2112659c87d069f077c421426f8bb62fbc5f28b2f00fe346a10ec26f04390c86177834f0641329e0248cb300d501466538050944b2644530810d144931960168c64994f005400880b298b309d462c479781aa1e5a089c271080e03ac08981348c13329c3044d278162053a692c0f3181d348e1b483dc9a43341c65b4d1f89423152304c609121d08762f4860503f608c410e460984ae182268ec0cf07b9346e26a81c69a3300d406f4d0584ee3412681c26d1a05345e16b806a9a270db42a449999a26030c06289989a2b2ad405c89fc9a2729a405f89fc9a230054005809895171a9c2e28a8a841315441f480d90411081e1188206825304a421485869a1f08dc5ff84c69a1b055c0ac81ae8c1318240a8435786ae3432304c2550c111ab607786ac9a1b12f42a0460982a2096430446038c0604922cec59d013d342e0ba822c913705d444d85e10d5e0bdc28081d691372cc405086208c1318240a44117822e1772304c89b12d906e613881b90c111ab613885690d5a195a633c5a5013d226e44d8c9718cd1e5e06c87969a1311dc0e3412987d6036c0944a8b84ee2a2a546c1c308522a322acc5db02511556005801100d1147e0ca819313c1110e2ac84430aa9146628c851e9a0f003c003809a9947101c13b8134966309dc59845bd9946249a185c30b0b7a28e2682c27b17da328255dc5151575106e20d80b1181e0bbc29180f106760d3c053483f816234122b8c571107d341628a81da900b137c4024d038d62164a680c25d19ed33fe0ac81d699fb1a140ec468785ee09dc203868699f3146c290845c893f02c4607849f00ae075267bc25302a1127e0ec81d5093e332a678c41b0b360e8c31e4cef8bb62a6a676c36b07b91a3e2f481178baa045a17ac33b05ea1a3a44dc89b10bd33ae02c80fa99b30bbc1a9833b0a123362089c5e90baa044a070c0cd01c1338e00a80e081eb09e40a8405180a203d2670c04900d1337601c8c7299b731ac0038c7297f32fe45fb489b83be226a66cc3530676143422e8b2508fe0c8266bc5a5015933562ec8ccd84ea1a9c62c4bff97fe09ea1c7c405071d309e635800718c921e61f58c268feb1fd443c4c5b80c2316a2b6c4170b32165c28b856c998b021c0934b4d832e066c0c38b4c823304642f44cc389de0d4c29e4bd789ca) (ReplayFast.packedGroup 6 0xfd421e85a90ff61b0254cc1d30ea12a5e1d38ad314871cd439ec28505120fac06b8d7510f1074e0f881d3152d1c2e0fc86dc83a71b0439e8409148607c436f87530e6a21e42ed861103ca099c37c870b0ae6326460380f303a608b239ec1f1152e1cf439a83ab0e21290e577840315322b4c39a811d0246290a577c73d0d8209b40f88ad30e6a060c11981e50e161be469286de95a707c454b4a9983e20fc41f486c702821b6254bc6df151f050436749538792191c1c6471187e20a1414480d71aea30aa360c717028607c436f46b382860514359464f850a0a1c0e183ef0c9d16ee203827718060eac4a941f18b760fd4360820b0b5a16a415281f10e2207e439d41f18e8e1c5c6c8870703e21aee12d86f28b770a943a8873d0e6a101408f8289050e0eac2dd86ba94bb0fdc1054a438b020a2414382250bb230ac36749a5823e0a2414382510ba604d24a9c5e90b86086245bc4070ea51aee3238218852b320435d852305291fee0fc8746826f0fcc4d240b7823e0a2414382510ba6173c09b80b702551b061dc83a7050a0a243fd86410e7a101410c864d0ba6359c45b895304b2099436083eb147f035c1bf4a29880a086432685d31b15254e45b83b90e7a0e9c20282190c9a174c6b382590e1d22de1dc87fb0e7a0e9c20282190c9a174c6b388b712a61cdc38783f1028a1b1a4a9c11f05120a1c2dd83eb0e32051436848b7880a086432685d3023e0f241278c028ff70ee43fd84050e791fee32383a70e7a086614480ed0719007e10c801e8ed735042dc423f87da08fa1e4c28705120722092c0d517fe04921c0c3b30b0e0e0435183c90b960182118c231046622c23a7c05518611cce46a89530aa225b238ac18118c51c1601a87fa8dff30ac1d98d7c8deb0f8411f46f19a0222da255c34b15e105560e5804502a912761028c9f02b90656232819509550036006849c88a7003422946ed801a3152375c00d1a3d1ba60068cf88a33003428c46e7801a336217ac00d05e91b960068c3a8adb00342b64685801a1a12054c00d0151139600684e48a17003428546cd801a2c9222ec00d08b9006e006801a8d8b135464146bd9a82027a35bca9715322f1415e89fc8d6b0ffc02146ad8802010e1a58b8a800b031c02180048617137c185469f8016001c07d424b84962c7a2cccad301fe277a191c3fb064513b62d484ec8a3f0fac6c744f784621ab2020c0411b41032e0c480ca88b733fc67e42f588220bd2229cc3b17ad0f1e1e384228027004c55f81cb16d1005e0438bde801b003413184530246005a229c2610d990ba61f78d6882ff05fc0ca8b6285c70ffc5774295881a1662125c5db0cba303200bc00d0e9e1b3412d8016844f07bc43540698d3e10f200bc01700d231a20ccc241033108262d1809e83c3103454741598dfe092c104415797f209ea06fca03161a03fc574409b87c6108a04bc085024901861d98d9e801b0184006871480d31af4362406183de1bc2009c1cf039a2a8a006c259001a1bd412b86b704a61bac09486ec801b0a0412b8013001a055c0df8a44809b06fc026400d801a026a026c1bd1485005e00b870480330ad402640178aa21cca009c25704a6003400c8157002e025c00980df00c201a428f86b50dce1ba43728be507e203542e786a504fa0a52034c01302b2055c13e81ac80c3006400680df02b2055c0f6876b00c1004e006801300d2078413e8d0c83c3095c1298227035605f40068017012e116c22980130032055c03580df056212f417482e309ee297451f8a5114da07845144a198bb62fbc682498988162f1a37fc9890b0d1b1636280d50dfd1af606b80d90d7927261b1837e934b0d6c21e44ed87ea304c1af84ed1391262635285c713611dae37580d50d6d147e37280850d69089e36680850de106660ba8226832f358c4c489a5017e28620c8c089010e1daa085c19113822bd40858ac4832306444db810515a1064608080ff13b9026604c81910332065c4e5419181322c840cd89c68133064428f400f801e001c04c45df87de021c6b445bb8b020fa40e443cd87de035c6c7828d0bbe17742dd864306120f341bf4daf8d561abc2ed85e1025602d45984dad868e0f126d5c0e90a02323a6d4c3ad0845369e1fe8d9e981b0eb46064da5880232022e0c3ff07be17042c34da384da26c2687c40d0b4e165a66fc26d16670fc4687420b86aa337a0c1cbff10f1007e00f818300822ccc105468b8456150c2f7868b0ad536860c3843e893b133c24e4d9f87be108a498c407126136762ec86991a090c8e14c8091064534165f28b2f00fe13545f0493184ee1a9c2e28b310b2602842808c1a8b130f8c1ff8588877b00d41de48d98272329a1c0c3e9070122fe019829c9053236445f882909b220ba45fc4df09b622fa46cc8c31066137446c49258076330245dc2331a091e36498878d117604a44924d9b809632da6ccc3f11ad1365e14185b29b2b013c65b4d9387320efa2bac44d0ae9364611b8bec9b1f035c093475b8ffa08dc40447578eb61d5a63dc00b18f536366c68d8f14c20bfc52c4d8f86060c145c84d8d976a29b41808ba094170ffc5054ab78696140e13a8502847f0ffc55b4229847e08a26c5c277180533be677865c8b1317042c44d8987d20d9406c838093af064c0bf819513ad29160de8a449687)) (q (ReplayFast.packedGroup 6 0x12bc69782a50e39052e04d825901c60e3c388873881c7086411e838f0eaa02dc37082190136319c3a4834b078a197432083070e6d02de04d821907ca100405b80e301ce0b1c2118581049e196c32e85e50d4e176c07483090e3203b42638c490e7e1c2438685730451038e05b821908020e3c04d83e5023a0a2414387550b02094411083c90b9e1a8c32e8bf701c61ce205bc1f10262026c09180b70296361438b85a10499052e04d821907ca1004211865d0bb607c4098838f0136048c05b814b0b420eea0f8c2190802026c1f280b701ce0b1c0f88987059a0f0a1ddc8790e710c260988308872311fc14d424d871e093410c40e781ce08621c7c21907fe026c1f28289050e160c08e80e70d010c1e06b8306813702dc04d874280f701ec00d4345882e0d121c5c23702b10df62018d0284cf0f64287424d87661ce2046c08d0122006a11ec3b30e6d026e04d80e787661cd204dc0e70d9e026c10c823d07c6160c163837d0e2e0f8c14483ff084619942e382870b061a042c4824d13a21a5c224844504ce15ac346867b0a52111422381e50a0d0dfe12c814e847b08f43a84307850a0a241ef837e847b0994367409b8d9e026c132875081371d4c183809b047a1c5c1bec13f0dbd08f6183837d0e0e08f439a437d83f236043a343458b2e166c28885b8860f02dc183430984f202dc0a743079a021c0411e872e858f0a24143811f08021a0204dc40101350a5605b81508137047c14382890b020f8c0e4865d013508f61f4837c83e30a141448287130a260c34040e78e6a039c10c413381b208dc30940e781ce100c1c180b7050a0f7c09981f113020eec16d829512f107c6073813307be100c1c180b7047a0eec0f8829512f508f6073813307be100c11e829588460a14144865b0cba1914320838d01fe0dfa11ec2cd05a225ea0f8c04f1aba315a099c3df0806160c14482870d01039e07380b7050a0a2409986cb07be369c32e864106fe036467b86be8267099409986df027e0fa41be8285051207c41bf86410cba369c05b8701016e34020f8c21907fa07c46cf4219816e1d0a0f8c3e90b020a24143865b0cca191411285c7071a0934080827b0e2d04ce05b828505121d143aa86e107fa0f7c6cf865b0cba1914320838b06fe158406c8bf10e1204fc3b540e7816e0a24143811f01ce101407682190c9a170c2e98135049e08f41ef86cb04ae1c4a05bc0b7026607c40a282950d760b1c35986c90b761b4a163c29503e2050c18382c70dc50c1e09983eb023a0c1c1428289050e160c112863f147d0b1e1838295016e1d0407682c6860f0a5405b8307080e10143a04307852a07c40a180b70db6100c371429583e2051414a42c782660fac08e81f10d82160412c875482670b1c099870e83a7167c6084133860e02dc0e98289028a0a543a0872502861b8c20280ed075e0e34325864d095e174c37c8133188e0cfc1a480a10dfa1cac3a5840b15750a5612c80b703a6050c14a86db0daa1acc37083af07e2335c36e83490c4a1be436b8a190c4d0a5668785610b4e096405b81d305120a5439f862d01da0e3c1398c110df50a5618780b7052a335c291873b03d21bda14acd0f0ac2169c2028581023e0a2414380ed0722191c32681c90ba60fc414a4307860e02dc0e9872d0e3a0f3c51481430db10c1e163870e816f1cd405b83a7060e1c440f882590ea10c1e367814503e102de05b81f1858e1c5a05bc1450b9a074c05b83070de6193c361806303e10c1e05b85cd0c9e02dc2e681d30d861b1c03183070da216b40f8c1f106110c1e142828707da0c1c31a844b03e21be205bc33d0b9a10240e983450e160fbc19f871f0b5e335c21e814307ea0cfc36a87251506101c13b80b68e170cfc3614625850a0a1c6bc45cd83a61734602871b00c6189418446f38b5e1d1a2e6c5a70ea6051439485830b4e16b4144828702861b3c3a886f3023a1732379c8b70dbd1b1e26c82590da11b0614489528d7324c46ce462d8e7e0ebc39142c783a60b1c39081410c5a1c2a163c7fb058e1ca413c8147012a07bc379462d876a1cd2312c3b50e4d0c2614283088b9b36741f88224881b0bbc1f9840b181e02c460d8521184a35821f3c5cd0c590b1e3fd82c70b461b042068359087a0fdc04f8ce8879f0ed41d7872c8613280c32a8ba4858f0b1c312830886fb0a1414485870aa20df2184c1d3050a0a2414381410d8e0f9c39e8a8f067e1be431383cf0c820c241bf808901b21ae412d86be8c4b074c31282c70d8f074c38e8141151e1b1a163c2c70d771cd40e98625876a1c82163c75304da160c0fc86bb0e621b74203828507ce0a24143811f044a18fc1bf862503a61c7c4d280ff067e0b1a35dc6c10d76074c38e833f03a61c7414283591722195403189f28d770f9c3a9858305120a1c36f811f080e089434c870b04ca1d442c38a390d761c1a547c33f0c9d1be61428063058d1b0636081d3077d1b0636087530ff610242d1851303ca1be2521c29d0536001c6ae46c18d82290a39ec73d0d85290e0e986df0e420cfc3278a8e8d830e9c360870b94861b3a360c407023e09b42c18289050e097436082250c1e26c438346c187ce0fb4132873681cf101410c80e71acd07c61da86c683a70d5454b81d303e22a6437083f504161b040f885a90e152a662078a971532) (q (ReplayFast.packedGroup 6 0x124e63784928d1b35445c8468983be1eea33cc08701121d7a33bc773162a208a2d0c1df03d2219a0e5cb5903962ac2273c63f0b420a9466b892309cd049611b81248c5f0a0c04c45258a4a18ba2bdc4eb0af519b61d58d888cbf0b4432a46538092331a00cc4630031032e15c80ca87ab102c1ea460181421804617464f87c60f1a326c26904da221a325c0d5197919260ef88388c8f0ecc4ac43cb8766256a186c2e11472137c1e5830c8c8308cc41b463f8a2e32cc28b8d2c8c6b219c26c886c83bb077428181e910f918be637800c835f06bc53d81b289cf10741e184e6803f124400f462d8336061c5b145f98a7e14f423882a50556130a0b8cbcb161629a45e28b5b007e008c24381cd02e117362fc81b08893345406280bd1359056622481590b9918a61008a148c4f11c4684462586d20c6a309caa5017227722f2c3c5084a0edc1ff892e8a2f095428b456f8ade11722a4c3690ade15222e9c2bb0c5d17362248ab48b930ecc49045c389a2143a2ddc00f196d042e096810a8313274c0c489f48b4b0b1415c89e88b2f35dc030458986860d1c48f458783f207940fa87f68af712e429d457383ca161c438456d8d4e17145988c4b05ed155e019862889cf1074273451d86661102054c0a905e5145e1308d3e85e70bcc047801a8a2704045c344e786c224745de446b97862f045708b9306f611ac2a1849c8463139c11888e28a0b0ecc446438f871e1f6a281c1f909e3079444f44e7846208dc45544e19162245c2a88902895f21f40f4891288ff13c4273845c85e70bcc00d444b87260cda224c0bd016a29a2223cae7161604045c04445820e2dd220bcb8715fa041c4f3438181b20e021f7c20116810f3e1e780a887b307a43f943cf86d60cda1e6c3b312b90f264a2892d051a256a1ddc04f1a2d0e3e2a887c6843b08741e242ed82022c32127ca61016a2ab2114c08104b2052a0c5ccdd0cd5052e0a5808104c6062a0a5c0810296093c2d4826307ea102c1ac843d04520bb428a88030a7e12f41df4345813a29a2187c2ef0a8a1b9a0a5c24f029e325c0a5424f849e0c1e131808085db07d40f6883c849f0bb4127422984520c1a184c3f11b5e30b20a5c14b12110c1e41081e5107908fe0e18c09047d0bb60f781f3120d093e127883c82d311440b442e991a615444a742958b4a144a0b9c17305290b861f184250c9228e2163ccd50385034e20085c91b4902064b3808101a6062e0f7885a82eb141c33d82c68103034c0c5817504c209e40408147191a02c431081f903ea2042040c0d304c209e40a38081031605d420783f305de303c68e8cea859f119c148c5570d120a420eac261028d05d606981750102062c0ea81f50fbe25a4167889b10250b3e45d88ee83ab07840fc896082eb062c64b80810316034c0a08c19016207e40fa81d5127225943d1881102ea021c13688ed04660ba204dc4e10cf20b1a002c09b00090b1e04d82ce852b026c176429181360b820b9c09b02e5062e0a580d38316034c484428986be145460282d90a7d0a1e64a80f684a3040c5e940d381021e941288143050e020412887a502860a241a8840b07e60c3c687851d0a2e0a4417782950ada194c14b80d2852b15ec3764291810209443d2814305120efc60242898b4e0a1e6ce87df126225a2142cbe10d52305a128c93b04a202043d282850386173c35285af06b2145434a853c850b24ec0e185d90d4e050c66b88050fbe09544108c5910b909463d2893b151a2582073cbe101ce305a126c087067e0ed41e6421985de19ac1ee828b1391063606b8cbc831702040a2890882b3030c50e40e780121aa2056c5a301590206073808112be241468088d1046e05644a540e7849a06340738c970297079444a40e7831a052c073834b04c207bc42c40e7831a062c126821901620f8c60c81f901ce2592127c1f910b108660fc81e511250636040890883170934040890b031607e44b1418b9216079464b889682970544040c08112be093409f87a11a022344094894a810309340408c1912ce09340a5813f04aa086442d414b8102325c126408192ce0934040813f19ae052c0c686ff1112062c0c6c34b12c1062e37f81e91299052e3b881e90f4502064b3824d010204fc0a5889903d225920a5c3e307fe052c1a5866d0f46108c127865c82970f8c4b085031129020609f808112d1034e6b8866a81030ffc040833d0686034c0a587a507c609442ed865d1a66108a0a5c7a5112a24ec69984ef04ea0ffc1f18423029619742ed826f17ca058403f8c9281a71e941ff885b1a662c52040c285112a06dc1f183ff084a19745f785db0cb61714293858104ea0a442c885050f4a04740e18be518562fec5fb8b2f0102034c233854309c219dc0c5818d04490a161ff82850ee22bc4410428587c60ffc212865d0bb60a145788c2b109d0a160ef876284a330ac58f88c4843308641ff87a718822592127c5db18562532126c221029d08f61198b2c845307bc43b421980861e8c10c8b148443095c0a4421d8766254210cc3b3129907c610e8c4882970f8c2c486c50d2d039e60e8d58816f169c6084011855e00441b7409b816e026c091829481c715cc1a240b781ce038c05b86de81c7052c12c80e318ce086404d83e505120a1c2c0811d0d020ff414287110e5a1cc41a583c50cbe) (ReplayFast.packedGroup 6 0x1b3e3ee87d91ade1ee22b6c56d0cb50d4e17783530822059415586cb8d9a2d92364c1df10a91b1e03c801a8d8b0d4c33546c387c60f7c4ab46c18696034a35ec3e507be1e6235ac63310e11a560878109197918ce12986328d130184446426f87c609ba319c23f0ce517263bc87730ebe1ad43bb423f8a2e18cc5948d3f04b208fc41888dd0d2a172446b423f847e18cc66b8d3e847f145c11f45e5827e22d211fcb29047e18cc2f282591161179646f869507fe19e41f184230cba176c2f246798efe2c544194633965208fc09f88b088cf30ac42943b784c2054204dc467013508fe0f28871076e08fa137c3df111d08fe11f86bd0a0508fe0f288a304f210742da88a503f2227c11f87751a560254045423f84da0ffc0fc889f04f207bc11f8825110607d43fc8cc302c2140413786328bcb20c446e8c430ef90ede1328d7e86df0edc6d6416982d20dba2cec59d0b4b17942d283428bcb0acc15f82c113d916764f589f28ae7016407b449d81fe2b8a236c4530dca331208bc3ab022d116e3a7833a87c313ac2a0439f86560e7a1a1cb9317660aec4fa42958666309210ec46d0939022e04583e1043a23f413082948117022c09f83e08117022c12f8573043a0f8422d83428ae7022c6c08272811719cc12c808a883f005468380f68117022c10e83e1083e020422dc67905c219745f78945128235bc130884a883f0874045845b0ae6107c1f18d3d11fe3644461441f85c2196c353841e8ae724f447c88bd071624ca22dccd704e5107e47e8d670fa909ce5ae821d128e09cc1f0821d0116107a210c1e503de207a20fc93b05c219942e38da304ba2302139c21d128e0f8410e808b045209cc3ea813f11f90f863c7821d0f26022c10e893b05c219742ed8879126d0c3628a845a85c30ff46d4421d843a0c3460c83e10b3a140c17043e185c2087418683e11832140c60c82790116052c1d683fd084619745f786bd03ca228c2b9888c8687022c04042e18116145c1708d3f029634a4132834307fa107a1a0c1f310850c3620e814f05c30964186808b010209541f083ad06860ff4210865d0bb6070c12b834303220b841a087648b1321444ab430d99ae087610e830d0b12089a209c2790ce50c3610e827907c2022c1a1814b13c607bc2b4830d04c220dc10e8413061a09840fa83e10686278c2b081ef03ca066641281990fe1104e10e86f50cca171c6d181ef10621bd433285c71b4619742ed81c304c21df210ec413011608740a58b190bca099469f45e5875a0d0c20fc843083e245a209c25b08251626130830c88270c34132821d1162022c0a589170cda240a186cd3f043b0c3412b808b0a2e094c1a187b307c2104c2ed865d181a0872186c2570619147e0f987bc861b09641a1830d04aa147c2c4419183221da22c4c2550f620ffc17087668a3f0f841ff83ad084619742ed8087047e2bc428f430d8116145c1a183ff0f4a2bc442d42e39a96238a139c2771b05073e1398d828117022c0e78517052b07bc425423d84d608f20e7c1cf011623f20e7c30d0b120a540e78688852b162414a808b027e25041a583ff0a2e0b8a2c4c08b0faa145c14a808b08022504425804304b2251214ac295054a162214ac30d052a1794344c08b128d190667783c48bcb0ffc320813f0bc9190618682950116251c5ae83ff084a196c186808b15161f522f2c51701160b8e4258af10f25022e35f830d0116073e29180b119e1022e04581ef0a2e073c4354271846e237a0e7c6c1011607bc37a86650b8e145c3208d72832307cc3d6408b8686022c35f813f1232022c35f830d0d8204fc1f088e304e2140460a408b8116145c1f0825905c5022e28b83e101160ffc0c882a50bca19742ed8bef039e1a2451c87b481170f84212865d0bb6073c170808b0f61073e0e78d648d831afc692830c85c724641718d4689bf1eec26f87e48d7f10740a786bb84ae19a2359c26d0fd11a8e15289228abf1d6c11c855e8d2b0ecc46545f98a2a17e2209c4c7011620d214ac4130529196626e86588d1b137c4ba468997ca022c43644e784a601c2186c30d09ce220a33cc3e3128917261a58d351add16ae620879289cf0c340ef851710950c361a184e70b56172433c8089061a07cc450430d87c20c3233cc5c90a2e20922e4c63f09ce16ac0ef85170b9221a233bc3b310a517262e4813f07c2034c3de45c98ece2a3443145ab8b5618fc2e48cd7114917262d5851709ce0f841ff84250cba2fbc4518a391049147e28f88548b57145c2d582a503be0edc42345ab8b9218fc66b84e70b55172628b83e101a6077c3de45ab827e0f1432e85db0a2e16ac0ef8d648b57077c0e7c767047e21a20e5c1cb039e073454f452589b213743df44e7854a248c1a18265054a10741e1863f09ce14942e48517013a16ac1f0841d177a29c40a4819104ea1a5c1988c07157207440398b608b93099431f85250b560a9420e85170cf202741e18a708a5f0edc2e44525854a248c29282a5123a10741b082650a5d14961ff82a5123a0f1432d841d06c2145c273863f0786149433b8ccd0d1a04fc344468d813a3084530467784ca19da297c2a5083a0f0c273863f177a0a0c292892b0f5e25646c3828d0d1a236a292cbbd0a5e2ed42928bb70a5a2ecc23882ab097d14962928bb48a5f14bc2948bb3176e))))) (q (q (q (ReplayFast.packedGroup 6 0x10c3c2434d80861dea1a5c0430f510d1e021834c8687010c4b54341808625ba170c043124d0a1621a83dc84f3188419c8a7484e702c40a3426f8a2a29d2134c26d1b31095e622803b0509092e0698341122508fe02187ec83cf16742d281e706860adc5cf41e78586355a0e7c043121d06fe02185708323184c05e80c5134505fe269845c82f30e3c3f340db80861822069c1f904d1022e20583dc80c3214426d84d91091010e594808b01a6010c1398c8d0d7d010e06d817907fe010c2c2817f076601840df8255105505fe0bf804302f20ffc06d8517162a165c415404382f20ffc06d817f00860ecc46484ab0a2e20aa030c8ad03f22322021c17f02f2010c030866901a609cc1f283ff0846196c32280db0086022c60781910a2e073c1ce80a307f219e20e7cb1510590646069827307fe036c021808b04aa19e460780e908320bbc1fc83dd06c60e320bfc0db00861df20bcc0d301b6236c1a5804302f21e0446783b30c82145c41a40db81b61b6c1d680db83220ffc0bf804301b606443cd8043039d064606d804301a606441258081163e176c32e83c5068e0a943c641cf8b821ec20c8c04301a61e7c1c087b482ff0f94510842282eb07cc3b340db84b2018669f804381a609cc0458061191a036c0f780431652098437340db80c204fc594804300c2036c1ff88af069609944598b8b0a2e209a06dc0d30bc9028e1778cd280c3107412b814e8087034c13980610116010c13c80a280c3036c021823701a609cc1fd808b02ea0ffc6d18d030c2218542808bef0b9601840bf851704ca1b3c20a82ef181e02c4196833a82ff05d41ff80431b4618542e5806104da08dc11483ad17fa193c132834b12ad05d602180d303f225ca06dc0430262104a046c5150119010e12b80430116034c13980a3991a19ca021c0a307fe036c1c089010086145c41d40db84ca245a051c0a30702034c4ae40a38146034c12c89768147034c132891a812b13240ba408d88223224057808c81170254045823f01b618fc12c80a307fe05fc58f85db0cba1a220bfc08b0c7e096406d8095047e1dbc1c0877681b7022c09f8265012a08fc13783cb046e036c282868281b70254045823f01a60d9204ac09504b2036c1d686a30101036e04a8259011604fc6a480db07fe08fc211865d0bb62c7c12c87b107021e6a04ac41d02a205fc06982730116064404a82e104521064156808c812b034c139819104ca02540ef86dc832306441d68229054a0ec40f3852e8323036c1ff817f00c20f141a581e5120105fe069827302fe02541328190811b0fec1778ced05560f7404683690d95064606d808b047e19942e38da3108a0e040ef883a82ff036c32d85c5011608fc33285c71b46282c480838104ca245206dc08b047e036c1c080d30a2e077c42b40db81b6034c28b82590df5036e20e815101a609944bb408b81b6022c0bf87db07021f1a06dc08b0ce609643f340a381a61b8c3bc408b8cd20dfc06d808b0322073c44682f90a4e028c114840100c210442b641cf81b60dfc0c8827701160fec2008da50bc21abc2c985010752073c11482ef0822348c1a941cf839e025436443a99b4a1a9c32d840100c1064606981910d6a0d964538381112106460698da50d4e196c4ae840101a60f346cf417981a60f9437940db81b61f8c06d851702f21f0455b83df03be1ee20bcc51701b6034c2d087c281b706441e386b511160ecc1c080db114209943b940a384ee160c200811f07be0ea41b289d115961a5c3408565014605e21e3c1910a2e0dfc1a5840101a609bc212865d0bb60f1c2e481f904ae0f2e35a887f070221d21e3cb1f0d6906460c885eb078e1b0c13286bc878f064469b8da50bd61a9c32d84010a5e0eb403082a51299064606981910dae34dc069864683233694353865b06960f141e680d381a60f2c0c8823e80a7148c029426983de218a069c0d3083a054413282690796022c20d838107c60dbe0f2888c84d3022c2e787e707fa034c48b823704d209ec30a85cb0b9e1f9c1e3836f054a24b21e3c08b078e0ff620d88a2878f034c48b8967075a0ff413486d9078d173e0698917083a10046c8823d12ce038c47a43e381a6240a1e5c67301a71aec06981918836022a069c25919ae034c11f813f03220e0428b879b07022c7c2e786a512aa0d2c2eb86771b0d0646069813f047e335c28b8191163e176c32e897106960f2c1e240d381a61ad40bf8cd711ba0f8c34781e90f891a3e36088d681a7145c66b80d30dfe0e0434786ad0fb51bfe1c0895481a7335c4b8834b0fce228c36c80d28d1f1ef43478824839f0f8c0e746fd8a2a28f237dc1df10d91be669c8cb68def012c07b46f58b0616044bb45bd8b7a2462379c3df0f3d1b8e35a88910252229a319c5451a2516f61c182e28b4b0e9c2d2421d924616f20bfc1fd0c6505c60bf8170804f009c10e455994ca00fa0dfc8cd0086232206dc3df01b615620ddc1bb037e28ea0ddc1bb16791566200855908451a0e1ff86e28997136c4a441798996141c0bc86828dcf07e441746e384da0f1a370c50114e91b7e56f8205177118d631a884c8dbb0f8c1ef885486ff10741bf46db8d4608a236cc3df12b51b5e1ef895882ff05fc5a145598ab21972350c3d30d411b560f787ee8c5b18b465c46d382c632b2368cac71385) (ReplayFast.packedGroup 6 0x3c449482e106b206dc12c892d07e216bc04f892f15360b1c2ec88810d4e1454598853f0a7a028423881d909f903c60788259125903ee0a187d081e309541708847188203aa04fc2e101e2121407882e1013e168c2cf8929125a03ec48f8a8d0225027e10e809f01e31f4417080a311ee169c0788cd7125103c60f480f081f703ec494841b03d22202089c1410f1503ee07d8cd711ed03ee17081e106fd03c6608888081d705143c540e387a60f5a034c40900d103261c78a268087010c08e834c8147028c10e82e1019202b449740d983de211a064c1e51102226c0fa880a81470b8447381e5110207e449481e1117624ba03ac43913cd015e06482a5043e09fc064807501b2079c1ce805701c631f414e80e301460fec0a4405784fe01d406c80c9073a079c10f805718fa022c14e405784fe01d406c81e7043e015c252817b0162065c206852a81b3129410f805702f609fc06484a3073a0b8406c80b1182a0ccc142844881b303a40b5821f01b2015c2528ccb094624bc170822f17ea03ac07887d1194617a4302821b03f622e2078c2430fa222ec47b40eb97ea08bc3e584071946179c35385db0c1e03ac1218b2711c103ae12288a9028a1e0c32580eb11d216b421e40eb87ea239461588e881b3087c03980c9074603c2064c21f00e6032410f8c1901f10326064840b043e03641fa843d0506097c12240d980ae09fc30c80c9043e03641058c0507ee03ec1948d11032d03666cb821f01b201ca064c21f00e603241a180d9992e03e2064c52701b501de2a184c90ace0b3a02fc0e901e6045c040405d812a0f8c02e805f0aa205143d888790bb21a9c03b88a303c225dc65088f5113609541d881ed10d101de62c8cd712ed017e02e83e3026a05143cd405d89c209ac04a83e3046e01744ad81350f36079444681e112ba101c11e89b11a0623ac30785010d4e2cc40508261152a214c0f583a880bb138404a823704d6047c1f185510a9a154c06c874d03ca228c0f086f512ee101c10b88f503f6328423780eb022607c42f385e906e20dcc064805d00be159c0bb81c900ee13340b94217812a154427081e5114607d41378818826b256c09a82e9012a0f8c1f884c70bb21a9c10b84e10b5e09344ae8219111a050c0bc8ca111d6226c1ac85f8843309344ae83e3012a256c10b84e107e2131c2ec86a718b20862126c3e3012a256c126821799be25740f0836e826b02544ad830912ba085c3cd813519be138209ac95b042e1e6c1f8830912ba02541f18143026a05e210bc3e3042e05142704217812a085c1f1430987c602544ad81e1111a0c2427f814507950c261f181e1111a0f2c4ad83f1012a0f8c0a189b302f1093666b84e0842f364410b4219828605e210bc14102f102561f1809502f2050c04a8179042e13840c6c1e5192e21c204ac3e3042e23740c684e1012a1df413081ef10610636465814519ae1df446f82770d72063446082e9049a0a9445c421791ba232c1f483e311ae0f1410b817906121df406b88790bba190c5468429118213541f9840b0d720d4446f85a7180a0e9c10c4309878a05141f1421782860f8a04ac4e10a4e2374465854f0a960fa438183e303ca21c41ef81e11156237c10b8daf06120bdc597848d01290f7e27083cb078a21c40fa826f07610f2e0f284e0878b13841e1c1f911ad08fe46b89710aa225520dfc23f037d0ece28c81d687630ea440c43ad88a215d21d4c80f0aa21ff2045c3f305de022a1c7c38f021a040c4c6438f943e041c4c54381892e2a42149c48f05250dfe0f2888086a732dc5204341909616ac4a2400189220002176cb0d0a262ba210ec1f9125104c6098821d0212043c564421d85da2ba2098cb8701eb2b5c0818afc81c703d409f83fd1a0204c41a080e307c613ec12282a5078608745c1434184ca03d2098c0f504ca03d409f8d01054a0f0c10e85b507c628d207acd010702340409880f501aa081e2c283e318d106e615586cc81eb03d413183c681eb03d41b2411d81ae0e3a07ac0f501b6323429181df079503d607a83c503de09641d44087810e30a207ac0db01ea34041a682a507be09341c740f581ea04c408e81c3010e17641a983b10a460ecc1d6837f03f6081c66b851703720d02291c25902a10ec61a98d2502a209641e581df06fd0d4e12a8150826303d409883b106a5145e2c18581068108ee11d8912888b2bd422289dc895712ac4044505855a0aa41df44df88f62d1211ac23b046a238a26dcb7116f20c0452844cb8882350a255c23b04661ffa212c26d0d6103961b580e488470cc431e80a7065e3132171c2e30b7a243209ac2771ad504662038277023204d2030c06110a90ec61d8813f0695081e06a8603040d062e1a883f303162f8220ec3f30cd5106620c86d10222043c4d74419937e2bdc0868ac2882b18d420a84dd09951056346894288271d8426d8794880b14943db84db0fad100626f87d287ff1d9432c8790840f07ec06a820687fb073c11b83f99a020e021f2c47508f61502000c2150a861a2c2b580010d2230e438a418d880a03b40c6404380861e5a1f1c0430e650f7e02186f0879b010c3fa43cb808622721e3c04312d90f16021893e8767010c47843b180861f821d6c04312210ea602188fa871f010c4634381808623521bfc04310c10d96021885e86a7)) (q (ReplayFast.packedGroup 6 0x87c15d89fc812707c43c4409197ee2cbc621809a81030d4420583f3157614542d78989051202bc10b853e80f313940bf407588c60094111405f88121a9c3008b3080a704d440481ed1085014604081f503da210c04081f500f234c40a08051192e014a028cd31192e014404081f703ea098c48a405184b634c464b80750b0a02040fb8d3100a2235c11c805f181d020640481ef0fe2096c03c8d31028207e403a8c970eba235c0948263102d01e61db81be80eb357c171405180a2045c1aa814e80a71d640fb878680a301e404881e10102064402982bf0b46144410482470226330c028811d00ea042c613409180a60f32040c07900a601e408b82bf0b46144410482c680f301e408b82a501020aa466340798226091c08b8075054a052c2bc807916fd02060898247029615e408f807985d207d42de407580ea0cf4089811c80eb03ec04980750226031407d8117067a277c698807913b60764153808105c630d449a4081854a020203cc117052e0cf4062809113be0644673807903d6006c045836d019e0dac4df814b0712279425083b30afd07ae19e8055032101d608980fb00ea024e62981be80eb031403a40918126024440e81eb05d503ee089833d022e0c541d380fb03220474648810502720a9407c40fb817a030c19f80fb19c200bc5118103145a04e4306433f8ca6331c0258c9d03f50c5605e80c3022e0c5416d8aa70ca6293a18ac0c513be031419e819100ea349c1e6411780de044c08b8063062a06440a78247023a277429589db043e0a3c4ef89e108620c7e225874e862b091c18a806f086e044c03189df043a0d641714315822e0f346528360822f045c0a7c3cd093e053a08bc11705d60afc130849f028d045e037835f03220cfc0f083f30226091c18f8117023a102418a82ab02910cfe037835f09de06441f9831f86722d7c29d431d863e0c720c8c24702260642194ca61132209bc5314327817a02d418c4321940e0ad44f8431d8a72076218cca5714c60ad453041e185d6078440e4309881618c431d42ff8a0612ba15fc587057d0bc611f81f909c10bae17581f503ee07b442042eb85d607cc0fc87ea85d71b5440342e98ffe15a440d42e385c607e40fa880c85c724040fb880083a31324022848f03a233d2170c04f198d0b5609680a2857b313c1b382bc859f121c00c42cb87e60b3419042c986020c144fb428798f634e414340e799b6039a163ccb505b60f52162c21f13bd0b0e10e890285832ea410f8bd0857f0afc0f183d8857f078c40342b1856212b2111c2b104450af61588346813f0b2404f42bb8576027a15cc4a9013d0ade15e809e856b0ae404f42b3867e027a151c349013d0a4e15b809e851f0ad404f428d851e027a142c2c1013d09fe1d7809e84df0b1404f424d8586027a0c0c2bf013d00060c08000847b14dc2494045808a0a4a11dc2d5084508d6600827b0eda18441f68c7e843f0acc04f416b82d6111210ec3b5013d018e031809e8437101420041eb991a051a0cec6a107a20c9c1d282f10add05861ce83a10635041608281ea807b12c4165857d033a120c62b805b007a086c0b0821f0321058610d803d00fe12c416582cd0afa06742418c57088a03140b0421b807a12c416582cd0906315c10e821b02d6269c0878111195e26da10ec03d09620b2c166848318ae086c4d3810f021204441058caf017a267210dc21d007b12c4165857d033a120c62b8197007a0472106c20d023b04745f9403d89620b2c2418c57059a00f4106c20d018a02fc512420d841a043c10d420d936e030c4c5403d807a120c62b84b1059a0b2c068820d02d603140618993021208d2106c20d18d9087601e8483043a0a8a082c1050831087602d803d00f2006c25882cd0afa06742418c57063a0874082823b0831058601e84b105960b342be819d0906315c02d8191131e01e400d82a3063a08ec0b081ea8477033c19b42358962120c62b857d00b608d44c5898d02720a946384235843a26bc10fc139063231aa10ec079090633440b0c3bd02c2182a10dcd4d1a9d0866218844a842f125c22582ae841726dc05e899a83c707d40f141fb94fa040c54241e383ee078c43d41f181ae240a0f5c4190b32040c08389b48327041c0c985d315fd05ae0b581110ab5079e6a981e7020604344e041e795be2b1408389b683b3079c175809e82af055c48441c992aa035c3d5418384762052082c101021204144dc417b91ae08dc48941778606322a0b9c6b7013d05ae4f981091381055e1d58902810307842bc8c8d01f202040b5814b02e60b8c0a3826103de055a0b9cafb170a051c096810315a905ae1f985af13110206646835f09da020407c87cd145a030c57a415790d615a441b41499a461b3208bc579022e0b8c09ac1f503de1fc2095c6250d99047e52980c316fd047606280bf1499045e5bf80c513c9044e11a84aa81f702f40618a1681e3150c01340eb89b6292c17f8a4c81b30a3404f40a39a22346203bc23304da2ccc0c18c0102ae109403b8d02813f03ac47b80d901461e2c131892d01d623dc04f892f04b6337c45c40a381d623dc07880a30fa103c60a082e081d70b8407580f104aa211a078c08504b224b41f880f11252027c49782e1081603ec48f81430fa204ac2ec86a7166231640508abb110103ee17080fb05f2) (q (ReplayFast.packedGroup 6 0xc00080db06a212ec06d825904a6095421b81451052027400f8061084e291200fc3ef170d004e07d84b900d211cc23b800101b60d4412c84bb0026095421b8145013a01340308bdc802712e4239800301f6036c23884bb089a2e24219801f021202545894001822612ec07d806908ee11d4238847302fa00045d78be7168e00ac11585ef0c2e004c1988abc80272ebc0be832f06562f8c0228b67034a186450682bb00822f62000c0fb097201a40898473097611d423b800306620cbc00081a50c32027c195832f002614a450782bb17b6010621783fc80270d0c1a88122800305f40d681db0026187c1c1811f00022c745b58b69040206f4294882304b6235a000c0410002123c022811b02de029c10a8ac080032fa45a48abf000205545f58213014e2c5a020c5fb0bfa17c433d8d7b00822d2208fcb5315562ec40208cf30089046e247804506ee2a22089c4bb097203ec034800308ee11d42388b73171a2c8c0be8d7b0bde19f408981a513ce0aec5c3832f065618645c7842f0a520d0a089cb4f00820cbc5c740fb80d2000c08f8b8108ee000c08f806908e62f3423a8b9d08e22f2425c8113083a163c01f811b01f620a4090867514d1046e25c847308e211dc08f800300d2044c23a841d0236096c118817b03d209e40fc886e824303ec1a2411b8b1e094c12a8bc9179a20a2034c1130872044c21d8068812b0cb46b0406980d2044c23984710006047c23b8475097212ec0a7811b02420252091c94101b2255204ac03f16ea2ee4100825b012904862d381210ccd046e20e85a7029e046c3338941176a2e4406c8588823700fc031811b024307e4161411b976a2e444f980fb1a422982089c4b901b501a608d80690006047c23a8471097610ec5bc8b9508722ed4084810f05762c1c5718c3713ed01a625d8ca9023610ec23b811f007e044c23984bb08ea01a408d8471083a04840918bb904022e441e4809504b60b92091c21d12b6136449b412188e211d408d841d08ee047c01f811308e605f42c2826504c602740908b9101f62982090c09d084e299c2218a56823712e408d41138972044c08dc5b104b216da089c0690006047c23a84bb087603540d2852916f62cdc11e40fb860a03ae0e0884a80d312e403480eb11ae097c12985b281d707f425c83430006047c23b847508e211cc21d803f083a2df44a0862905aa03aa06acb6d16ea0aec4ee406989720d0c08f847708ea11c403480d511ae097c12d85b30876050c0a2841d0436027407d8941082a09dc20385591b1a1a5443240d5897211cc238847508ee047c1a181fd087600fc20e820103fe25045cc8ae5060a0b54533406988720d0a030c21d00c1007e21b8bd4800711c425c81ab0006007c06a80b900d2283206ac003097201a4089801f01aa000c0d181ab08ee05f44ec89cf1af617bc30b8045065e283a089c0b9003f03540018331097212ec08982bb003e01a455c401f897612e4001811b0226068c33f833108ee117c034843707822a745518a89072e06f400f8ac082370cc423880691579044e06a80030662068c0d5847708e205f44d0899f135235ec2f7867d065e01044d540d5800612e4198806908ea06ac04fc9f101722aaa034c283087616e403485b6808314a426481cd091e141a001c041013e047c0d584750cfe000c4f48ad901fe2bfa067c49d019d000e00184bb00c5000e020809f08ee047c0d5803f08e211cc4fb89fb136e06f4102837b02be000c1fc404188ee047c0d58475022600fc0d1847108e612e425d845108be05f408d80d5008227dc4f9846906ea17d42fb816d00060d0c04d81f90506073a020c11b05762d545da84690bde185c0208bb706722ab40aa8121042212445dd849b0135046e5c88b9513d22d4423481bd0bde185c0208b9706722aa40908491043a2e6c053819281470e54215409f823e08bc25d83a701a2129c031809f07ce046a034c23b04ca0532001c4bb01b20a3417c81ab023e11dc23884730972117c0be803f02fe028c00185fb0be22ce40ae81b70ab207f404e8d0707ee30c412280690246068c33f84950a3a342c0e5888c82ff0be423a847108e609942c78263013a2d3415d84391b19000e25d81ab08ea000c21884350135000e25d80d9014612e4034817d0976047c0d581a301b2028c00182f902fe06ac08f84730972065c33f81ab013a096c178870515ca27ec07f8b0882ff12ec06c80a30816068c0d5811f08e612e421e85b30bc6077412d812385e203564fd82bb177101a620583390e9e0cdc1cd831f073a01a42cd85b2800711dc01f840b01b20a342388473089a048c1fb806313ee0b244fd89d3132211a42f985d1000604b44db4003840a037400180c7087e27044fc82951ac1028e0d5811f08e211cc25c84bb048605fc313814505f2028c03189f713f626dc11f84d901a905fe17c847508e2051404e80631699053e2cf858e823f047c25c84bb029e05de1598940829f11c423a833d0972047c20e8342826b087c1498a0d0872280208fc4bb0545047608e8ba104de2e9a08ec2b705762f3a08bc293050a2e82089c03f166a00ac4f4410b8482083a075c4db02ee03aa07dc3ff0ece137420940d58f3a035446680d70efd033e5da89ff160d02be5e9824d1779026e04d8ba5177a0a4c501409b81362e7414289f08137) (ReplayFast.packedGroup 6 0x2b3c0d7c04f19c9067e10e885303de0b0a0b7c36b077d05860ec821b00ae05842e6415f833e00fa0adcc33032103260df8146809b0e3c064804d1325054613586b2829b0c640dd8181043e296a04ac09508d900b60de853e801f003c1578c31089a0a7c0ec8c65005a085209ac1550022048e18d86a9010e002c00384ca823b132c045411785de073422d410d809e18c40a681ec81ff2c2c1478b1081d707740e78190810f0c446a240098a2a0022041c30301d501b6027851d0c61009e036802702fe2832013c02702fe01b2013c02700da0aec1698bd880db009c036813f141a009c0368293027e2f22036c28b026a020c15d89f6805305540c9866a804f009c01480870326078410c8039019e330403640cf83260864177815508820042043c029004e021c0678a43065607c46228c3f179e043457540cf810e05fc5d740878052021c5ca8117027e2eba043ca430052009c155808713fe311461f8aeb01fe2c3a043cc3f00db05445df4029804e27bc5028475053611d46aa81e0804f033c4f7811d140206044fb80271412064c1c84027823a28040c089f7004e00a40c981791485009e08e8a01030227dc2a181931846273408e8a01030227dc0368c45132a26ec1bc8205004e068c15c894111ae096c12e8086823b04fc50640cf823a048c06780111485033e126826f0726022c622829b089a0b4c0674123849a09bc5da817f17b100460f0808b00720a84228844d0021047612684a7023a0b4c5ca410b892e064c0f482ef0982332410740fb892e068c00040f19232362c3e740dd84da300206dc1130431031e5e98ba5051e2ef204ac0030a7d020e5d08135176901a65498b3f1636074459e400580d202545e982b71749000e001858d09f6096c23c4003821606bc226813f045605fc23d81d9009e0abc06d847d08be05ec26a800300de01ac65b8ce5007e03c418c817d003a05bc22781b704c2056c2f785f30ba203ec1d1815317222c1456f86df07360dec0af80c701ba2ab40418004821706bc226813f045605fc23d81d9009e0abc23e845102f613540e081cb0a6a13ac65b8ce502160e6c19b823b073a076c0c0821f0245076e06181ba82170764672806f01b6076c603810b00b9076e0ec8cb700d615dc11d826718fa050421381bb01f7087407d41bb94b20a3c53541af8376072c0de822b02fe04fc0d782390aae036c0278619094a01bc0358cb703421b4c27081db028e08b42728c970a9201ca116c4270632325c11e41db81b6050402e41af827e05fc0bd822b037606f40e585350472155c02784d503b601bc0d7822d02820974130824508b229d465382f4845b08e4027806f035e155c0a3883f046a0e6c116823b196608f61598420846b0bd4603823d08b1076e0bf813f01b6013c0e581c1037a0abc6438229070208fc0ed806f047606bc13f825b04c208bc55084e10566193411a8884847f075c116c8d900de06bc116823d84b609120ddc22b02fe04fc0dd82399a8a07620ddc00302fe05ec11c8c8702de0e6c11e416f990e0e8c0b7817b037609940a3839b027908f627a8c5d0b8508e6115817f027e08e427a826309f108ee037806b01e305f406d801d006200bc0784239809e115426884cf055e143c605806f19ca197c00e803102fa036c078c03f01e22eec56f8b910a860dec01340f1843a11ac15a8b9b01e22b62115c4970a720002111c21d04fe253a110c45d0a16134a0bcc179073d028605080bd049d027e0e3809e80bf171417b850100bd036e06d82c103020a3c5d1421b836600f40da40d581aa086c14982c48437276c1428b6e817f086c53380bf13f5086e06280c3132d03ee3cd8937002e256a020c0fb0081086620e8040842f163c0204135826a0102040c08100810856184804080bf017c02040e781ce0102109c2cb0081084610c8040841f18740204137826e0102071c0e30081022e04580408317062c02040ad815a0102104c2570081081e4c4804084031ae402041d383a6010205bc0b7008107fe206804083eb24c402041f1885e01020f6cc1b008107ae609804083d3301402041e197c201020eec4090081073e1dc8040839b102c02041cb8b5201020e0c5a3008106fe20780408283050402041bd8b5e01020ddc5ad008106b62d380408287050c02041a586b601020d1c3590081064e1a88040832310f4020417f887601020bdc435008105e6219804082ef10c4020416f885a01020b6c3f7008105561f9804082a30a145e7414f8082102c37486eb0c6505360208c0b005a197c60b414586aa0102088c041087632c420b811118c1037e06f8145137a27120a2c10d020e2b2209fc4390081048e56d8b0102062e7a090ca5d0081047e60b8040823705140204001898a000425f411989720f82089c2ef08220522021cc31000e1982020c0410086088205cc0b9018a29fa07dc3f50b5210f206dcbc117320ad45dc409f83763634425409584de0aec5d540698642280a02ec05d02f101866558ce4809b03fc517404581da0462021c045009a0d2c6808043040d013609f8040808b010412c83c68083073c0a881ef04c20d9200fc4210c91004e0d281d680070a8c0bb400180020954238801301f612e403480030002036c1a884bb089a10dc2198145013a2e342138a6d021202545184013802603ec25c806908ee)))) (q (q (ReplayFast.packedGroup 6 0x2cac298804709161194158866f0c2e10fc31b8bb106722aaa015c1a7034205f40008019020601945668b1d025a14c4015808f017a2a8a047c33918ca2da417c82ce80cb069c00282d7003200bc0008047011e019430383391691023e0008075808e032c1d582288033001416882dd05ae2ef45d28bd300ea05f40d081a716c22d0429880c3091602ac0158a7100322ae417c80c480eb001416b8bbd009e331c036c0c314e100be152800480472f14051870501310016047806d00ea0014000809b1a7600bc169832f009e32dc051802314e2040c51540a384a22bb2011c0a3004617c433880a917620ad45ed40a9890e14b40ca40a396560ad45a0409b80da001404d802f805e0eea04dc06d00020b4c176810901e9023e03682d3000a01bc0d5809b0002023c176409b800a00bc1dd806c811f042405a406d800a06bc002806f00da06ac03a8001011e0bb4027861f196e08440ac406d800a01bc03a8001009e01ac6728cb70062023c06381770136111c03681a102e1026e03a8005009e32dc04d828f0186297a04dc005009e32dc04cc0c314e5023e0818add043e2b9a03ecd6d11e501d632f8005800a0b4c021c005077e001410884488077125c0aa821905de14cc089845a800b0014010c09b004200ec0218bc5050a281a021c26f030227f201dc09b004202bc5014021804207740c88155187d00860f48042800b03ec00281a30002037c240803b004209fc10e81070452281c50881dd096205e418b8461139e284c1d28027042e054c244854312aa256c07284d703fa0a42010c063140500060008b0b03260004585814500022c2c047802116220ad41378b03117e2712010c00116160084173807d00020b4c585402180022c2c1698001161605144e28b0d05760322000c02100022c0c16889c5059a037c03a80c1146500860548099004200045818497167627141428b0d0b16028c29980ce8147026424b80011606008459d89c5050a2c34051858b067a0554091853c813300840008b031622093432a89c48043000458182cd03d1000605d809902aa0084145833d0526271424b810d01b6000205dc02105b207a404c40a9815202ea01ac03519c5008601085311621008619e80ff1622026417c80d5138a008415e40d5813207a419e82db01fd026604c8b0d043e02ec0618a33017a2a24062c12118c902ee4e280c1146602ec5448c9101be026604c80c5138a09341498b11019330fc58140c5813202a60278cb7018628ca04cc2db018a271203ac035025a01d4382408f85a62c3203ecb0d00fa01bc1dd865f005e2c0c56482b5162206ac0878afc80fb2c344e282bb04de2c0c588892501bd019e0fd810f021229e2022c7cf008a242202dc0c9026d01560de81ea807b068c016401b80ce006c02a81ed000e0aa401e800d055a0042006c47b001900f622882a08037016c0be80671992035414b808b00360db401e8099030a0a0c08281e30dd2075a00dc06702fa332406a805b007a02640c282830532006c03e808f00a501f6033805b02fa332406a8299003600f404c8185050601f408580a903a9042e0be881c820b019c02d817d039a332406a82a705320a5c1778155037a022c08285450a8e344c186810b09de2072085c05b037a05f40e680671992035414c82ef02aa064c1538297020a151404585471a260c3400d8c1f011e2072082c1930d9a1b9429d40d580ce0bbc0e6815501aa110409a40d5832600f40be8067013227544eb80d5020a0a1425889ca820b2d5c0c3818881ab27540c0819b031102660278c9a80cf064c0aa817d09660b84033805b032604fc0ec406782fa125c082405b83d21414177815500b6019c166811c80cf07a40be8505007a064c0aa84b301aa331c62d405b83d200f40be8555011605bc16c862c807b00f40be8067013212942ae8c0f03aa05f4029803d82fa016c0858c9b094a041401e8193039a0554097862f032104be08582ef02aa0b342208618821705f40aa819300b6129408284b302160bbc220861905b600f409f8cba8217331c0ec41058216059c16f8471005102660be8099199205f404c84a50326055401484b308e204ec238869b032607340aa8191063a126204cc17d007a016c0c981550132326c66384b2807b00f406a405f8d4e068c6c5805f0451038e0c683c28103041419c812f05de05540a1811b039a0594040825518e6002c19b815f0502038a0afc211066e09640b4412f823609540c5411184fa0832026c1e70186013205cc0b90415004e0a18ca70a2a004a082c11b01df095404e40e19486076206ac029025e047a068c789122e138463440cd819a038462f8035023d009601283ab0706041c1c480ed0fb6050406889e50c56022a068c02f00eb0384045402587560e0c05a80d5020e0e1c07680ef070a1f6c0a08cab0e0a01c40fe80d102d62934667865f0c3e05f45b68b77004a118c03a861b0c46185c2df8c7902ba057c5a540d182821c1406880c3131e25fc4be865f149624dc17d82fd044a1764328879a81ab0eac57a8105025a0352082c70501ab28b449b830106062bcc26f8af8816b02d4082817f188a044406a417f816a04140c9816b01aa0a140c0803b1982278205ac65f036e087c05a810315ea05fc57e40b5836e087c0278cb719ca2b445118331016a29f20dbcaf30206) (ReplayFast.packedGroup 6 0x5ec02d806f00da14e429b874f00520cdc19a809d06d201e2007c00b028e00140018139027e05ec00881a3009a01c4104805b001e1d3c0b183ce801f04fc02d85390076071c0cf40038092302c65b80330062003c19c8075023e000a003c1cd0016051c09e800b028e001409f81c1000e068c00c89a7032e088c161807f01e61e6c4ae895b11d608cc13440198016051c002813f002205f40d1852700c2012c6288cb7006600c4007814d064e029c0618aaf14fe2acc1278aa9091218e2007ccb7027e14e401d802f033d00160d18005027205646cd8448801702b4003801912ba001c0a087db04d6002c00e800f027e017c30781ef1362001c429825b119500760e68141034614e402e815a8033001c481400f800a36ac03d400b800e002c03a8903000e079428a888c801700b40a081a3001e30f43548bad001600cc032400f839a068c0b6802d0322000c02d8d95023d002e00881a3187a1aa45d6803302c20132003c00b000e0efc007805303d1003e0d18007077e002c3a7806d190a01140078026800f002c036806f008a068c00e821d000e02742dd845306d20064010817b066e269a00cc01d008a001c2dd81a30071001e10e8007001600440d1801f035200641cc803b14e2030c5de403b834600ea00cc00b0022007c0d4821d000e068c00c8211000200ee29c809e80330044005801f03560114030821d03460064050803c803f007c0134039827e008200fc00b00da007410e800700de068c19a821100720cdc1038369037a14e422982211b1a007a01cc1a302f60082013c1a3032d00760e680070016068c01d4007839a002c0368c3f1982080c0aa8007055e0bbc0a480808017002c022865f003a047c01484ef0df10076005804f004e04fc011801c804f0874022800b0b76197c0d1814d018e000c0178426803b002c32f80450022068c1df8d95009e321408f814d0c62115c2268095084d002e0d1805b004204fc00e800b01c1007602281a3004206f40a3813f02f6016c155801d181e009c6ad807306720f3c01c805708f601d202bc1cd03460a6c09580b8804f016c25881b1002100760e68045034600840de8147027e05ec02d84b1002205f4293839d027203cc1ee808b016a021c199829d053614ac02b8245004e087400e845f013207f4034815d0bde185c0338083143629ac5238993031e29ba033c1a3084e0ca2010c05d0041016e0d181d9027e05ca022c1cd034601140e5805d008101160568067043a046c48b82611086011447e808901b20acc18540458236246403180bb039a050408d816d0022068c0468515077e011430c80b30322016c117865f036502ee08d8d1a8123070c048409f864a027a05cc155033902d60da80108167064c08b40af83460462055c011030502a601a86fc814700d41ae409b86ae004204cc1a30af5023e0d283228103064c60f407b834614f203ac1a30a7501be25c801080db12dc008406783de0874033806302660974130883080cf046c0a080670f9e05040a84067823609dc135891880bb364c002405b85de047c6ca81cd0346076429b845a80a7068c29b8116808f08dc46e4043871636443ed403f83e621a201ec067007a2a040808aa6807b019c5434035897a004200fc01f084221ca015c16d075a1bb200ac1a30a7d00460d180110a2a0054015853e802b04fc00a402b802a068c63b82d90085006e0de805a802b004428a801b007a005403a8052802b006c0088515039a068c01f804701fa341c00a81d9005600d419d404780f607340d180110a2a00f4036815a807f01ec0e681a30022145400d803d02b601b4008807b039a068c28a801b007a056c01f805d00de000c01381d90d3a018c12e82490abe011c4ee8083138d017601f801100f607340d18515003600f402082a504ba09242af814b00ba13ec5c1815707562fb43ed403f80f6004428a801b007a051a00dc1cd034601040088515007e046c0de805504aa14f400d809d08e2130c16e84e7022100fe01f814700f7050c0284075802214540d1859509de3324014406d837a0752035c1a30bfd019663d804c808f09242af898e802300440a18d308017002c04540119a62095400840438cfe04fc021402d9b260062008c0470022207400dc50d08ae068c0de802d0a7a12d405981b9022d00460238011103a06f4032806b0a12006c0aa81a309d20f94362401b8036073417781550236068c22e808b0a8a033412983b10eae02fc04080b880d706f40f4811b039a068c65f802d05b2039a032c81d002206f408d809d00b7068c4cc404784c6096440e401180de0b6c0088047037a0002023c147007f098402940118aaa01bc15286f68017002c35480108017002c0038d42806b0f6c1898015007201ea017c35300d500ae01c86c6804b0db404540238732001200cc13f000900060028121000a0b5c00c8001177a04c40e681370e0a01b2000c019026200bc00282d7000204245c080c314aa04b40848025060e00d200cc00505ae013c00080190206008c6678cc715ce030c5154023800a0b5c16e80010056028c01f80710486016c011403f82420012015c1a70342001416882d700020064017802b173a2d6c03a803e8057069c0d0800505a205f400c80650056011c0618a48808f000402380c30156181c50e833914ed0196002800116a6)) (q (ReplayFast.packedGroup 5 0x2001c003001202b41134003800209740008005000e096c001400783de0022001c0030012001c114840300021bbc03b883708ce002413680070452100c008817d0bb217142c881e50ac20662002c001001207bc12d8766800300240018007045200140058001001a337c336879a801b0024001826d04f618445f785db000e08a420184250ac615941be85270efa1c0c06e84c90121000600081bd0016051c004823701c5002e0048001000e08a400281bd00220504005823704621f1c0f280ed10e21b84647400b82820024001800704522fb402187c6800b00240018007045202b40058bed000a050402187c8801700240568270800b000c05687b311be04a44ae40038002072c0568977001a002400080070452072c001840304da23740238d9113621f9c3088d030282176c28087b10016028c0028124801b002400081cb03de096c434400b8002072c0e189448013002400080070452072c0de8003006a02b448c891704ea002c47e83ed001a1e240a080f10f9e179c0528bef0d0e14043498074801b001c1148403000600d40e180170bb213542e28a3700e9002e0048001037a000c056891904ea001c11484030396245c00580a30a02164c35586af0bb6178407881410f12024c5fd400b801200040de834e801300040de887d001200040de80111086002c13c88e2801700040de80ad1232001c11484f704b622c2004c001000e08a40e581bd000600d4056800900d6135400588fd122e28e400b86990f121a9c0a080f080170734001803500d600040de8abb05de13a427182a708ba0094139808f0d09002600081bd10f900160428868800300240028265000a002c0d1800302da03ac00085ed02b1002e0058001000a05040d1800302da03ac07c80350022107c12d809b002a13ec01b805918ea03dc6898011015e1b92005c1cd0002068c001800502da03ac2f68191039a05040b68003015a068c1778cbf061e0a9c284802b0ae60b3468986cd005100160028003001602740e2809a801707340d180010006002c0a3813903d60b6c22440058002002c0a381390009002e00182a5000209540a182870bda0012000c003006a005419c800105b6068c22440098152000a000c0030012068c01a809b002a00340004009839a068c0208003026e00d404d801508b209540ad83390cc5000600081d8800f0a94001c1cd000606f4004800700460152004c1cd0006001c1df8054800f000c08d80ef0006050c0de8011000e002c0098c0b00120052005c01b0005001e00181bd000b068c0ac40038016051c00281cb0016051c00280070006003c00c8c3d04060ce403a40198016) (q (ReplayFast.packedGroup 4 0x50c0a080930012050c0a0800700261e2447e8063181e03a432885dd0baa0b0c08a4013854a00240a181410f12001c47e814b0026024c32840138012050c00981410f12001c47e8a8d122e074c48c85d90b8a195c47180090162050c00981f70c422022003c009028605043c4809312060fac0458363000e049c00685d9083607fc607864512320a94074814b02ae100c1c640078012050c003891702821e2403f808503c213cc421400d8012050c00540078012050c0a0809300261614003825b01a1002600481f900190006000807c802f00041254015800225ca009c0011225004600087aa801f00044a0400d8002002400687ab04c20004069400d99f600260008009001a003c3f18013002a25cc05b889f03be004200ac0010f5608040fa89710bb2098c43181c9012d004e0078259000200240078941001a1eac4b8880500230954431400f828e003600080090236244a005c00105fd002600482610002002408d824a8013051c12a81470a3e09640ba800906822a3401f4009801206b401f8c41040221aa004c00b09aa07cc0048868801707a40c981e10316084c37c84488013310421480d710a5001e3c489171882210a002c00109e2244a001c69f039a064c65f85210a360bbc0aa82a905e600940a7847f052e00a2000c00304b6) (ReplayFast.packedGroup 2 0x120504003800103f20042000c0090286002c0008009028602c460781ff054a005c0288621000500060038009028600040fc800480030004003800903f2306400a4001800e09b4006800103f2003a000c0090162001c0a181f90bbe000431080aa800f00240a1800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19169 : (runProg 6 (evenMask 217) (s19169,get4 s19169 0) p19169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h64 h72 h76 h80 h94 h99 h103 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s19169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5366 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1322,Z6864,Z1322,Z1322⟩,(R u45 Z2386 45),Z3506⟩,⟨⟨(R u8 Z249 8),(R (R Z5548 u60 60) u124 124),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u94 (R u80 Z1648 80) 94),Z7046,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,(R u113 Z2557 113),Z3823⟩,⟨⟨(R u12 Z568 12),(R Z5734 u106 106),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1937,Z7356,Z1937,Z1937⟩,Z2787,Z4451⟩,⟨⟨Z991,Z6541,Z991,Z991⟩,⟨Z2159,(R Z7711 u64 64),Z2159,Z2159⟩,(R u45 (R u29 Z3115 29) 45),Z5126⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5425,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1395,Z6903,Z1395,Z1395⟩,(R Z2457 u16 16),Z3639⟩,⟨⟨Z300,Z5582,Z300,Z300⟩,⟨(R (R Z1762 u97 97) u106 106),Z7100,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u113 (R u99 Z2615 99) 113),Z3877⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5770 u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1971,Z7516,Z1971,Z1971⟩,(R u103 Z2832 103),(R (R Z4579 u60 60) u124 124)⟩,⟨⟨Z1023,Z6735,Z1023,Z1023⟩,⟨(R u99 Z2233 99),Z7749,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3294,Z5178⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1441,Z6955,Z1441,Z1441⟩,(R u49 Z2491 49),Z3708⟩,⟨⟨(R u8 Z366 8),(R (R Z5622 u60 60) u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1836,(R Z7172 u64 64),Z1836,Z1836⟩,(R Z2676 u124 124),Z4147⟩,⟨⟨(R u80 Z807 80),(R (R Z5811 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z2044,(R Z7551 u64 64),Z2044,Z2044⟩,(R Z2892 u88 88),Z4691⟩,⟨⟨Z1114,Z6771,Z1114,Z1114⟩,⟨(R (R Z2293 u76 76) u124 124),Z7805,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3331,(R (R Z5232 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z5501,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u94 (R u93 Z1534 93) 94),Z7009,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u49 Z2524 49),Z3762⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5653,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1859,Z7266,Z1859,Z1859⟩,Z2757,Z4247⟩,⟨⟨Z920,(R (R Z5857 u60 60) u124 124),Z920,Z920⟩,⟨(R Z2082 u72 72),(R Z7617 u64 64),(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2999,Z5093⟩,⟨⟨(R u24 Z1205 24),Z6833,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u45 Z2331 45),Z7844,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3456,(R (R Z5304 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5370 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1330 u30 30),Z6875,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u109 Z2409 109),Z3589⟩,⟨⟨(R u8 Z263 8),(R Z5566 u106 106),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7067 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2577 49),Z3847⟩,⟨⟨(R u12 Z575 12),(R (R Z5740 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1946,Z7374,Z1946,Z1946⟩,(R u103 Z2816 103),Z4463⟩,⟨⟨(R u24 Z996 24),Z6713,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2199,Z7724,Z2199,Z2199⟩,(R (R Z3182 u30 30) u64 64),(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5434,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1409 u89 89) u95 95),Z6912,(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,(R (R Z2461 u16 16) u64 64),Z3654⟩,⟨⟨(R u103 Z341 103),Z5588,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z7129,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,Z2647,Z3881⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5783 u60 60) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1976,Z7525,Z1976,Z1976⟩,(R u24 Z2844 24),(R (R Z4611 u60 60) u124 124)⟩,⟨⟨Z1031,Z6743,Z1031,Z1031⟩,⟨Z2243,Z7756,Z2243,Z2243⟩,Z3304,(R (R Z5184 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5474 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z6970 u64 64),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u49 Z2502 49),Z3719⟩,⟨⟨Z429,(R Z5634 u106 106),Z429,Z429⟩,⟨(R Z1843 u35 35),(R Z7187 u64 64),(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u49 Z2682 49),Z4167⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5816,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u8 Z2049 8),(R Z7563 u64 64),(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R (R Z2942 u89 89) u125 125),Z4715⟩,⟨⟨Z1148,Z6798,Z1148,Z1148⟩,⟨(R u45 Z2302 45),(R Z7811 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3341,Z5246⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z5506 u60 60) u124 124),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1555 29),(R Z7015 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2529 49),Z3769⟩,⟨⟨Z512,Z5670,Z512,Z512⟩,⟨Z1864,(R Z7277 u64 64),Z1864,Z1864⟩,Z2772,Z4306⟩,⟨⟨Z934,(R (R Z5861 u60 60) u124 124),Z934,Z934⟩,⟨(R u109 Z2121 109),(R Z7629 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3018,Z5100⟩,⟨⟨(R u24 (R u8 Z1211 8) 24),Z6840,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u45 Z2335 45),(R Z7850 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3463,(R (R Z5311 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5404,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1360,(R Z6882 u64 64),Z1360,Z1360⟩,(R u109 (R u103 Z2419 103) 109),Z3615⟩,⟨⟨Z291,(R Z5571 u106 106),Z291,Z291⟩,⟨Z1735,Z7087,Z1735,Z1735⟩,(R u49 Z2590 49),Z3857⟩,⟨⟨(R u12 Z585 12),Z5745,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1956,(R Z7387 u64 64),Z1956,Z1956⟩,(R u103 Z2821 103),Z4531⟩,⟨⟨(R u24 Z1000 24),Z6723,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z2215 u35 35),Z7741,(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R Z3234 u64 64),Z5161⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5440 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u12 Z1416 12),Z6927,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u80 Z2474 80),Z3668⟩,⟨⟨(R u103 Z346 103),(R (R Z5605 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1818,Z7148,Z1818,Z1818⟩,(R Z2653 u60 60),Z3886⟩,⟨⟨Z724,Z5788,Z724,Z724⟩,⟨(R u103 (R u99 Z2010 99) 103),Z7541,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,(R u24 Z2859 24),(R Z4659 u106 106)⟩,⟨⟨(R Z1038 u88 88),Z6750,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2253,(R Z7765 u64 64),Z2253,Z2253⟩,(R Z3311 u124 124),(R (R Z5190 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5490 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u29 Z1483 29) u30 30),Z6987,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u113 Z2508 113),Z3735⟩,⟨⟨Z459,Z5638,Z459,Z459⟩,⟨(R u99 Z1848 99),Z7240,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u113 Z2713 113),Z4183⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z5842 u106 106),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u103 Z2058 103),Z7589,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2965,(R (R Z4723 u60 60) u124 124)⟩,⟨⟨Z1167,Z6807,Z1167,Z1167⟩,⟨(R u109 Z2313 109),Z7820,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3417,(R (R Z5274 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z5518 u60 60) u124 124),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u29 Z1566 29),(R Z7021 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2549 113),Z3794⟩,⟨⟨Z538,Z5700,Z538,Z538⟩,⟨(R u109 Z1905 109),Z7312,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2779,(R (R Z4358 u60 60) u124 124)⟩,⟨⟨Z959,(R (R Z5869 u60 60) u124 124),Z959,Z959⟩,⟨Z2139,Z7692,Z2139,Z2139⟩,Z3043,Z5109⟩,⟨⟨(R u24 Z1216 24),(R Z6847 u64 64),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u45 Z2339 45),Z3489,(R (R Z5324 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5415 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1380,Z6893,Z1380,Z1380⟩,(R u109 (R u103 Z2423 103) 109),Z3620⟩,⟨⟨(R Z295 u72 72),Z5576,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1751,Z7092,Z1751,Z1751⟩,(R u113 Z2605 113),Z3873⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5751 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1963,Z7493,Z1963,Z1963⟩,Z2828,Z4547⟩,⟨⟨(R u24 Z1007 24),(R Z6730 u64 64),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u99 Z2224 99),Z7745,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R (R Z3261 u95 95) u125 125),(R Z5174 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5455,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u12 Z1427 12),Z6951,(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u80 Z2480 80),Z3677⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z5614 u60 60) u124 124),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1832,(R Z7157 u64 64),Z1832,Z1832⟩,Z2667,Z4131⟩,⟨⟨(R u80 Z755 80),Z5803,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z7545 u64 64),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z2877,(R Z4671 u106 106)⟩,⟨⟨(R u24 Z1096 24),Z6757,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2273,Z7800,Z2273,Z2273⟩,(R Z3316 u124 124),(R Z5215 u106 106)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5495,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u94 (R u93 Z1530 93) 94),Z6994,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u113 Z2515 113),Z3756⟩,⟨⟨(R u12 Z475 12),Z5648,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u99 Z1852 99),Z7249,(R u99 Z1852 99),(R u99 Z1852 99)⟩,Z2748,(R Z4227 u106 106)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5849 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2064 103),Z7608,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R Z2972 u60 60),Z5077⟩,⟨⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R Z6817 u64 64),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨(R u109 Z2319 109),(R Z7826 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3451,(R Z5294 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5537,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1606,Z7037,Z1606,Z1606⟩,(R u113 Z2553 113),Z3813⟩,⟨⟨(R Z561 u76 76),Z5719,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1924,Z7348,Z1924,Z1924⟩,Z2783,(R (R Z4411 u60 60) u124 124)⟩,⟨⟨Z986,Z5989,Z986,Z986⟩,⟨Z2152,Z7707,Z2152,Z2152⟩,(R Z3048 u124 124),Z5114⟩,⟨⟨(R u24 (R u8 Z1221 8) 24),Z6859,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,(R u109 Z2363 109),Z3498,(R (R Z5337 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5367,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1323,(R Z6868 u64 64),Z1323,Z1323⟩,(R u45 Z2394 45),Z3566⟩,⟨⟨Z256,(R (R Z5556 u60 60) u124 124),Z256,Z256⟩,⟨(R u80 Z1651 80),Z7054,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2558 113),Z3824⟩,⟨⟨(R u12 Z569 12),(R (R (R Z5735 u60 60) u106 106) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1940,(R Z7361 u64 64),Z1940,Z1940⟩,Z2796,(R (R Z4457 u60 60) u124 124)⟩,⟨⟨Z992,(R Z6565 u64 64),Z992,Z992⟩,⟨Z2189,Z7715,Z2189,Z2189⟩,(R u45 (R u29 Z3121 29) 45),Z5128⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5427,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1396,Z6906,Z1396,Z1396⟩,(R (R Z2458 u16 16) u64 64),Z3641⟩,⟨⟨(R u8 Z302 8),(R (R Z5584 u60 60) u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z7106 u64 64),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u113 Z2616 113),Z3878⟩,⟨⟨Z671,(R (R (R Z5771 u60 60) u106 106) u124 124),Z671,Z671⟩,⟨Z1972,(R Z7521 u64 64),Z1972,Z1972⟩,(R u103 Z2833 103),Z4583⟩,⟨⟨Z1024,Z6737,Z1024,Z1024⟩,⟨(R u99 Z2235 99),Z7751,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3298,Z5179⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5461 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1450,Z6956,Z1450,Z1450⟩,(R u49 Z2492 49),Z3710⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5623,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1837,Z7177,Z1837,Z1837⟩,(R Z2678 u124 124),Z4151⟩,⟨⟨(R u80 Z813 80),Z5813,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u8 Z2045 8),(R Z7556 u64 64),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u49 Z2895 49),(R (R Z4699 u60 60) u124 124)⟩,⟨⟨Z1140,Z6772,Z1140,Z1140⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z7806,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3333,Z5234⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z5503 u60 60) u124 124),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z7010,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u49 Z2525 49),Z3763⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5660 u60 60) u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1860,Z7267,Z1860,Z1860⟩,Z2763,Z4251⟩,⟨⟨Z923,Z5858,Z923,Z923⟩,⟨Z2083,(R Z7622 u64 64),Z2083,Z2083⟩,Z3011,Z5096⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),Z6836,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u45 Z2332 45),(R Z7845 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3458,(R (R Z5307 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5379 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1349,Z6876,Z1349,Z1349⟩,(R u109 (R u103 Z2410 103) 109),Z3591⟩,⟨⟨Z267,(R Z5568 u106 106),Z267,Z267⟩,⟨Z1712,Z7082,Z1712,Z1712⟩,(R u49 Z2579 49),Z3850⟩,⟨⟨(R u12 Z579 12),Z5741,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1947,(R Z7376 u64 64),Z1947,Z1947⟩,Z2817,(R (R Z4503 u60 60) u124 124)⟩,⟨⟨Z997,Z6714,Z997,Z997⟩,⟨(R Z2210 u35 35),Z7725,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R Z3183 u30 30),(R (R Z5154 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5436 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1410 u89 89),(R Z6916 u64 64),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u80 Z2468 80),Z3656⟩,⟨⟨(R u103 Z342 103),(R (R Z5595 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z7136 u64 64),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,(R Z2650 u60 60),Z3882⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5785,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u103 (R u99 Z2004 99) 103),(R Z7530 u64 64),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,Z2846,Z4619⟩,⟨⟨Z1035,Z6744,Z1035,Z1035⟩,⟨(R u12 Z2246 12),(R Z7758 u64 64),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3305,(R (R Z5187 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5478 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1473 29),Z6982,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2505 49),Z3721⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5635 u60 60) u106 106) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u99 Z1845 99),Z7207,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u49 Z2693 49),Z4171⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5838 u106 106),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u8 Z2050 8),Z7580,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2952,Z4719⟩,⟨⟨(R u24 Z1154 24),Z6800,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2303 45),(R Z7814 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3382,Z5248⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5507 u60 60) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1556 29),Z7016,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2530 49),Z3771⟩,⟨⟨(R u12 Z518 12),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1870,Z7278,Z1870,Z1870⟩,Z2773,Z4318⟩,⟨⟨Z936,(R (R Z5863 u60 60) u124 124),Z936,Z936⟩,⟨(R u109 Z2122 109),(R Z7631 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3023 u60 60),Z5101⟩,⟨⟨(R u24 Z1212 24),Z6841,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u45 Z2336 45),(R Z7851 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3465,Z5316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5405 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1368,(R Z6883 u64 64),Z1368,Z1368⟩,(R u109 Z2420 109),Z3616⟩,⟨⟨Z292,Z5573,Z292,Z292⟩,⟨Z1736,Z7088,Z1736,Z1736⟩,(R u113 Z2602 113),Z3861⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5747 u60 60) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1957,Z7389,Z1957,Z1957⟩,Z2822,Z4535⟩,⟨⟨(R u24 Z1001 24),Z6724,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u99 Z2217 99),Z7742,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R Z3235 u64 64),(R (R Z5162 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5441,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u12 Z1419 12),(R Z6931 u64 64),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u80 Z2476 80),Z3672⟩,⟨⟨(R Z347 u72 72),Z5606,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1829,Z7150,Z1829,Z1829⟩,(R Z2654 u60 60),Z4123⟩,⟨⟨(R Z746 u16 16),(R Z5796 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z7542,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z2867,(R (R (R Z4662 u60 60) u106 106) u124 124)⟩,⟨⟨(R Z1040 u88 88),Z6751,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u12 Z2255 12),Z7797,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z3312 u124 124),(R (R Z5191 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5491 u60 60) u106 106) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u93 Z1527 93) 94),Z6990,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u113 Z2510 113),Z3737⟩,⟨⟨(R u12 Z460 12),(R (R Z5640 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u99 Z1849 99),Z7241,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R (R Z2731 u85 85) u125 125),Z4187⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2059 103),(R Z7596 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2966,(R (R Z4727 u60 60) u124 124)⟩,⟨⟨Z1193,Z6810,Z1193,Z1193⟩,⟨(R u109 Z2314 109),(R Z7822 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3427,Z5281⟩⟩,⟨⟨⟨Z194,Z5533,Z194,Z194⟩,⟨(R u29 Z1567 29),(R Z7026 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2550 113),Z3797⟩,⟨⟨Z557,(R (R Z5702 u60 60) u124 124),Z557,Z557⟩,⟨(R u109 Z1906 109),Z7343,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2780,(R (R Z4359 u60 60) u124 124)⟩,⟨⟨Z960,(R (R Z5870 u60 60) u124 124),Z960,Z960⟩,⟨Z2148,(R Z7696 u64 64),Z2148,Z2148⟩,Z3044,Z5111⟩,⟨⟨(R u24 (R u8 Z1217 8) 24),Z6856,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,(R u109 Z2357 109),Z3493,Z5329⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z5416 u60 60) u124 124),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1381,Z6894,Z1381,Z1381⟩,(R u109 Z2424 109),Z3632⟩,⟨⟨(R Z296 u72 72),(R (R Z5578 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1759 u97 97) u106 106),Z7093,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u113 Z2612 113),Z3874⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5752,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1967,Z7494,Z1967,Z1967⟩,(R u103 Z2829 103),Z4555⟩,⟨⟨(R u24 Z1008 24),Z6731,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u99 Z2229 99),Z7746,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R (R Z3263 u95 95) u125 125),(R (R (R Z5175 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5457 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u12 Z1430 12),Z6952,(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u80 Z2481 80),Z3691⟩,⟨⟨(R u8 Z360 8),Z5616,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1833,Z7165,Z1833,Z1833⟩,Z2670,Z4135⟩,⟨⟨(R u80 Z757 80),(R (R Z5804 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u103 Z2027 103),Z7546,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z2889 u88 88),Z4679⟩,⟨⟨(R u24 Z1107 24),Z6759,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z2290 u76 76) u106 106),Z7801,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3317,Z5218⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z5496 u60 60) u124 124),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z6995,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u113 Z2517 113),Z3758⟩,⟨⟨Z478,Z5649,Z478,Z478⟩,⟨(R u99 Z1853 99),Z7251,(R u99 Z1853 99),(R u99 Z1853 99)⟩,Z2749,Z4231⟩,⟨⟨Z906,(R (R (R Z5850 u60 60) u106 106) u124 124),Z906,Z906⟩,⟨Z2067,(R Z7611 u64 64),Z2067,Z2067⟩,(R (R Z2993 u106 106) u124 124),(R Z5081 u106 106)⟩,⟨⟨(R (R Z1199 u88 88) u95 95),Z6829,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u109 Z2322 109),(R Z7829 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452,(R (R (R Z5295 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5538,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z7039,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u113 Z2554 113),Z3816⟩,⟨⟨(R Z562 u76 76),Z5720,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1925,Z7351,Z1925,Z1925⟩,Z2784,Z4415⟩,⟨⟨Z988,Z6001,Z988,Z988⟩,⟨Z2156,Z7708,Z2156,Z2156⟩,(R Z3049 u124 124),Z5122⟩,⟨⟨(R u29 Z1255 29),Z6860,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2364 109),Z3500,(R Z5345 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5368,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1327,Z6869,Z1327,Z1327⟩,(R u45 Z2395 45),Z3575⟩,⟨⟨(R u8 Z261 8),Z5557,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7057,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2575,Z3825⟩,⟨⟨(R u12 Z573 12),Z5738,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1943,Z7370,Z1943,Z1943⟩,Z2802,(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R u24 Z994 24),(R Z6567 u64 64),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2193,Z7716,Z2193,Z2193⟩,Z3158,Z5143⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5428 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1406,Z6909,Z1406,Z1406⟩,(R (R Z2459 u16 16) u64 64),Z3652⟩,⟨⟨(R u8 Z308 8),(R (R Z5585 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z7120,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R u113 (R u99 Z2617 99) 113),Z3879⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5773 u106 106),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1973,Z7523,Z1973,Z1973⟩,Z2835,Z4587⟩,⟨⟨Z1025,Z6740,Z1025,Z1025⟩,⟨Z2238,(R Z7753 u64 64),Z2238,Z2238⟩,Z3299,(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5462,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6958 u64 64),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u49 Z2497 49),Z3716⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z5632 u106 106),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1838,Z7180,Z1838,Z1838⟩,(R Z2679 u124 124),(R Z4162 u106 106)⟩,⟨⟨(R u80 Z819 80),(R (R Z5814 u60 60) u124 124),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u8 Z2046 8),Z7559,(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u113 Z2927 113),Z4703⟩,⟨⟨(R u94 Z1141 94),(R Z6778 u64 64),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u45 Z2297 45),(R Z7807 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3337,Z5243⟩⟩,⟨⟨⟨Z177,Z5504,Z177,Z177⟩,⟨(R u94 (R u93 Z1536 93) 94),Z7011,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u49 Z2526 49),Z3764⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5665 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1862,Z7269,Z1862,Z1862⟩,Z2764,Z4254⟩,⟨⟨Z932,Z5859,Z932,Z932⟩,⟨(R u45 Z2084 45),Z7625,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3016,Z5098⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),Z6837,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u45 Z2333 45),Z7846,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3460,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5399 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 Z1350 94),(R Z6877 u64 64),(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u109 Z2411 109),Z3613⟩,⟨⟨Z282,(R (R (R Z5569 u60 60) u106 106) u124 124),Z282,Z282⟩,⟨Z1723,Z7084,Z1723,Z1723⟩,(R u49 Z2586 49),Z3853⟩,⟨⟨(R u12 Z580 12),Z5742,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1948,(R Z7382 u64 64),Z1948,Z1948⟩,(R u103 Z2819 103),Z4507⟩,⟨⟨Z998,Z6715,Z998,Z998⟩,⟨(R Z2211 u35 35),(R Z7726 u64 64),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3195,Z5156⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5437,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1412 u89 89) u95 95),Z6921,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,(R u80 Z2471 80),Z3660⟩,⟨⟨(R u103 Z344 103),(R Z5601 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z7145,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,Z2651,Z3883⟩,⟨⟨(R u80 Z708 80),(R (R Z5786 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z7539,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,(R u24 Z2847 24),(R Z4651 u106 106)⟩,⟨⟨(R Z1036 u88 88),(R Z6747 u64 64),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u12 Z2249 12),Z7761,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3306,Z5188⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5480,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1475 29),Z6984,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2506 113),Z3724⟩,⟨⟨(R u65 Z441 65),(R Z5636 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u99 Z1846 99),(R Z7226 u64 64),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u49 Z2700 49),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z5839 u106 106),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R Z2051 u39 39),Z7582,(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2956,(R (R Z4721 u60 60) u124 124)⟩,⟨⟨(R u24 Z1155 24),Z6801,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2306 45),(R Z7816 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3385,(R (R Z5255 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5508,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1557 29),Z7017,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2531 49),Z3773⟩,⟨⟨(R u12 Z519 12),Z5694,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1894 u39 39),(R Z7282 u64 64),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2774,(R Z4342 u106 106)⟩,⟨⟨Z957,(R (R Z5866 u60 60) u124 124),Z957,Z957⟩,⟨(R u109 Z2128 109),Z7689,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3038,Z5106⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),Z6842,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,(R u45 Z2337 45),Z3467,Z5322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5412 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1369,Z6887,Z1369,Z1369⟩,(R u109 Z2421 109),Z3618⟩,⟨⟨Z293,(R (R Z5574 u60 60) u124 124),Z293,Z293⟩,⟨Z1737,Z7089,Z1737,Z1737⟩,(R u113 Z2603 113),Z3866⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5748,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1960,Z7390,Z1960,Z1960⟩,(R u103 Z2823 103),(R (R Z4542 u60 60) u124 124)⟩,⟨⟨(R u24 Z1002 24),Z6726,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u99 Z2220 99),Z7743,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3242,Z5163⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5442,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u12 Z1421 12),Z6946,(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u80 Z2477 80),Z3674⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z5607,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1830,(R Z7151 u64 64),Z1830,Z1830⟩,Z2660,Z4126⟩,⟨⟨(R Z747 u16 16),(R Z5798 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z7543,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z2868,(R (R (R Z4663 u60 60) u106 106) u124 124)⟩,⟨⟨(R Z1041 u88 88),Z6753,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u12 Z2257 12),Z7798,(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R Z3313 u124 124),Z5192⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z5492 u106 106),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u94 (R u93 Z1528 93) 94),(R Z6991 u64 64),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u113 Z2511 113),Z3739⟩,⟨⟨(R u12 Z471 12),(R (R Z5644 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u99 Z1850 99),Z7246,(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2734,Z4215⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2061 103),Z7605,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R Z2969 u60 60),Z4731⟩,⟨⟨(R (R (R Z1195 u85 85) u88 88) u95 95),Z6811,(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨(R u109 Z2315 109),Z7824,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3434,(R (R Z5282 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5535 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1568 29),Z7029,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2551 113),Z3800⟩,⟨⟨(R Z559 u76 76),(R (R Z5705 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7345,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2781,Z4362⟩,⟨⟨Z967,Z5871,Z967,Z967⟩,⟨Z2150,Z7705,Z2150,Z2150⟩,(R Z3046 u124 124),(R (R Z5112 u60 60) u124 124)⟩,⟨⟨(R u24 (R u8 Z1218 8) 24),Z6857,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,(R u109 Z2358 109),Z3495,Z5335⟩⟩⟩,⟨⟨⟨⟨Z35,Z5420,Z35,Z35⟩,⟨Z1383,(R Z6900 u64 64),Z1383,Z1383⟩,Z2435,Z3633⟩,⟨⟨(R Z297 u72 72),Z5579,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z7094 u64 64),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u113 (R u99 Z2613 99) 113),Z3875⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5757,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1968,(R Z7500 u64 64),Z1968,Z1968⟩,(R u103 Z2830 103),(R Z4563 u106 106)⟩,⟨⟨Z1017,Z6732,Z1017,Z1017⟩,⟨(R u99 Z2230 99),(R Z7747 u64 64),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3292,(R Z5176 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1435 u60 60),Z6953,(R Z1435 u60 60),(R Z1435 u60 60)⟩,Z2482,Z3697⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5619,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1834,(R Z7166 u64 64),Z1834,Z1834⟩,Z2673,Z4138⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5805,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z2030,Z7547,Z2030,Z2030⟩,(R Z2890 u88 88),(R (R Z4683 u60 60) u124 124)⟩,⟨⟨(R u24 Z1108 24),(R Z6763 u64 64),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7802 u64 64),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3325,(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z5498,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z6996,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u113 (R Z2521 u97 97) 113),Z3759⟩,⟨⟨Z484,(R (R Z5650 u60 60) u124 124),Z484,Z484⟩,⟨(R u99 Z1854 99),(R Z7256 u64 64),(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2750,Z4239⟩,⟨⟨Z907,(R (R (R Z5851 u60 60) u106 106) u124 124),Z907,Z907⟩,⟨Z2068,Z7612,Z2068,Z2068⟩,(R (R Z2995 u106 106) u124 124),Z5084⟩,⟨⟨(R u24 Z1203 24),Z6831,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7831 u64 64),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3454,(R Z5296 u106 106)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z5539 u60 60) u124 124),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u94 (R u80 Z1644 80) 94),Z7042,(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,(R u113 Z2555 113),Z3818⟩,⟨⟨(R Z563 u76 76),(R (R Z5722 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1935,(R Z7352 u64 64),Z1935,Z1935⟩,Z2785,Z4419⟩,⟨⟨Z989,Z6057,Z989,Z989⟩,⟨Z2157,Z7709,Z2157,Z2157⟩,(R Z3050 u124 124),(R (R Z5124 u60 60) u124 124)⟩,⟨⟨Z1307,(R Z6862 u64 64),Z1307,Z1307⟩,(R u45 Z2383 45),Z3501,(R (R Z5349 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5369,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1328 u30 30),(R Z6873 u64 64),(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u45 Z2398 45),Z3585⟩,⟨⟨(R u8 Z262 8),Z5558,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7061,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2576 49),Z3830⟩,⟨⟨(R u12 Z574 12),Z5739,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1945,Z7372,Z1945,Z1945⟩,(R Z2810 u39 39),(R (R Z4459 u60 60) u124 124)⟩,⟨⟨(R u24 Z995 24),(R Z6651 u64 64),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2196,(R Z7717 u64 64),Z2196,Z2196⟩,(R (R Z3181 u30 30) u64 64),Z5144⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5432,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1408 u89 89) u95 95),Z6910,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R (R Z2460 u16 16) u64 64),Z3653⟩,⟨⟨(R Z326 u39 39),Z5586,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z7121,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,Z2628,Z3880⟩,⟨⟨(R Z693 u16 16),(R (R Z5780 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1974,Z7524,Z1974,Z1974⟩,Z2840,(R Z4595 u106 106)⟩,⟨⟨Z1029,Z6741,Z1029,Z1029⟩,⟨Z2242,Z7754,Z2242,Z2242⟩,Z3300,Z5182⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5470 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6964,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u49 Z2500 49),Z3718⟩,⟨⟨(R u1 Z408 1),(R Z5633 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1840 u35 35),Z7181,(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R Z2680 u124 124),(R Z4163 u106 106)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5815 u60 60) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u8 Z2048 8),(R Z7560 u64 64),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u113 Z2933 113),(R (R Z4711 u60 60) u124 124)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z6795,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u45 Z2299 45),Z7810,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3339,(R (R Z5244 u60 60) u124 124)⟩⟩,⟨⟨⟨Z183,Z5505,Z183,Z183⟩,⟨(R u29 Z1554 29),Z7013,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2527 49),Z3767⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5669 u60 60) u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1863,(R Z7271 u64 64),Z1863,Z1863⟩,Z2770,Z4262⟩,⟨⟨Z933,(R (R Z5860 u60 60) u124 124),Z933,Z933⟩,⟨Z2107,(R Z7626 u64 64),Z2107,Z2107⟩,Z3017,(R (R Z5099 u60 60) u124 124)⟩,⟨⟨(R u24 Z1210 24),(R Z6838 u64 64),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u45 Z2334 45),(R Z7847 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3462,(R (R Z5310 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1357 u89 89),(R Z6880 u64 64),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u109 Z2412 109),Z3614⟩,⟨⟨Z283,(R Z5570 u106 106),Z283,Z283⟩,⟨Z1725,Z7085,Z1725,Z1725⟩,(R u49 Z2588 49),Z3854⟩,⟨⟨(R u12 Z581 12),(R (R Z5744 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1950,Z7383,Z1950,Z1950⟩,Z2820,(R Z4527 u106 106)⟩,⟨⟨Z999,Z6720,Z999,Z999⟩,⟨Z2212,(R Z7729 u64 64),Z2212,Z2212⟩,(R Z3205 u125 125),(R Z5158 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5439,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1413,Z6925,Z1413,Z1413⟩,Z2472,Z3661⟩,⟨⟨(R u103 Z345 103),Z5604,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z7146,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R Z2652 u60 60),Z3885⟩,⟨⟨(R u80 Z710 80),(R (R Z5787 u60 60) u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z7540,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,(R u24 Z2853 24),(R Z4655 u106 106)⟩,⟨⟨(R Z1037 u88 88),Z6748,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u12 Z2251 12),(R Z7762 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3310,Z5189⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z5488 u106 106),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u29 Z1476 29),Z6985,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2507 113),Z3733⟩,⟨⟨(R u65 Z447 65),(R Z5637 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u99 Z1847 99),Z7238,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u113 Z2708 113),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u103 Z2057 103),(R Z7587 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2963,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u24 Z1158 24),(R Z6805 u64 64),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2312 45),Z7818,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3405,(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z5510,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u29 Z1565 29),Z7018,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2532 49),Z3793⟩,⟨⟨(R u12 Z522 12),(R (R Z5695 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7285,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2776,(R (R Z4357 u60 60) u124 124)⟩,⟨⟨Z958,Z5868,Z958,Z958⟩,⟨(R (R Z2133 u97 97) u106 106),Z7690,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3041,(R Z5108 u106 106)⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),Z6843,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,(R u45 Z2338 45),Z3488,Z5323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5413,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1370,Z6890,Z1370,Z1370⟩,(R u109 (R u103 Z2422 103) 109),Z3619⟩,⟨⟨(R Z294 u72 72),Z5575,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1750,Z7091,Z1750,Z1750⟩,(R u113 (R u99 Z2604 99) 113),Z3868⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5750 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1962,(R Z7394 u64 64),Z1962,Z1962⟩,(R u103 Z2827 103),(R (R Z4543 u60 60) u124 124)⟩,⟨⟨(R u24 Z1006 24),Z6728,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u99 Z2223 99),Z7744,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R (R Z3260 u95 95) u125 125),(R Z5173 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5451 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u12 Z1425 12),Z6949,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u80 Z2479 80),Z3675⟩,⟨⟨(R u8 Z357 8),Z5612,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1831,Z7154,Z1831,Z1831⟩,Z2661,Z4130⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5799 u60 60) u106 106) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z7544,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,Z2871,(R Z4667 u106 106)⟩,⟨⟨Z1095,Z6756,Z1095,Z1095⟩,⟨(R u12 Z2260 12),Z7799,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3315 u124 124),Z5213⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5493 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u93 Z1529 93) 94),Z6993,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,(R u113 Z2512 113),Z3741⟩,⟨⟨(R u12 Z472 12),(R (R Z5647 u60 60) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u99 Z1851 99),(R Z7247 u64 64),(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2736,Z4219⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5848 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2062 103),Z7606,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R Z2970 u60 60),Z5075⟩,⟨⟨(R (R (R Z1196 u85 85) u88 88) u95 95),Z6812,(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,⟨(R u109 Z2318 109),Z7825,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3439,Z5283⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5536,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u29 Z1569 29),(R Z7033 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2552 113),Z3810⟩,⟨⟨(R Z560 u76 76),(R (R Z5714 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7346,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2782,Z4399⟩,⟨⟨Z985,(R (R Z5872 u60 60) u124 124),Z985,Z985⟩,⟨Z2151,Z7706,Z2151,Z2151⟩,(R Z3047 u124 124),Z5113⟩,⟨⟨(R u24 (R u8 Z1220 8) 24),Z6858,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,(R u109 Z2359 109),Z3496,Z5336⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5422,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1394,Z6901,Z1394,Z1394⟩,(R Z2456 u64 64),Z3635⟩,⟨⟨(R Z299 u72 72),(R (R Z5581 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1761 u97 97),Z7099,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2614 113),Z3876⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5758 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1969,Z7514,Z1969,Z1969⟩,Z2831,Z4575⟩,⟨⟨Z1018,Z6734,Z1018,Z1018⟩,⟨(R u99 Z2232 99),Z7748,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3293,(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5459,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1440,Z6954,Z1440,Z1440⟩,(R u49 Z2490 49),Z3707⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5621,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1835,(R Z7169 u64 64),Z1835,Z1835⟩,(R Z2675 u124 124),Z4139⟩,⟨⟨(R u80 Z806 80),Z5809,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u8 Z2043 8),Z7548,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R Z2891 u88 88),Z4687⟩,⟨⟨(R u24 Z1111 24),Z6768,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7803,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3328,Z5220⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z5500 u60 60) u124 124),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u94 (R u93 Z1533 93) 94),(R Z7000 u64 64),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,Z2522,Z3761⟩,⟨⟨(R Z506 u76 76),(R (R Z5651 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1858,Z7265,Z1858,Z1858⟩,Z2754,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z908,Z5855,Z908,Z908⟩,⟨Z2070,Z7614,Z2070,Z2070⟩,(R (R Z2998 u106 106) u124 124),Z5088⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),Z6832,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u45 Z2330 45),Z7835,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3455,(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨Z247,Z5540,Z247,Z247⟩,⟨(R u94 Z1645 94),Z7045,(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R u113 Z2556 113),Z3821⟩,⟨⟨(R u12 Z567 12),Z5723,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1936,Z7354,Z1936,Z1936⟩,Z2786,(R Z4442 u106 106)⟩,⟨⟨(R u24 Z990 24),Z6059,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2158,Z7710,Z2158,Z2158⟩,Z3051,Z5125⟩,⟨⟨Z1321,Z6863,Z1321,Z1321⟩,(R u45 Z2385 45),Z3503,(R (R Z5360 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19169 ok19169)
