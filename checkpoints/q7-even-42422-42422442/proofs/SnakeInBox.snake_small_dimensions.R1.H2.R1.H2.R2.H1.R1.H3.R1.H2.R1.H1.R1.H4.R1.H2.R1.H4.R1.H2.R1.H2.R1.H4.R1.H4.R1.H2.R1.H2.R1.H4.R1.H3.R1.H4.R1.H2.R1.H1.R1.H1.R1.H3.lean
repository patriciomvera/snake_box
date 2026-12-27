import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s23445 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860432) (lf 57349) (lf 57349)) (node (lf 130304007577771) (lf 1008900880973791260) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564270217) (lf 137999849668635) (lf 14564270217) (lf 14564270217)) (node (lf 16175194289) (lf 8707655917696434176020) (lf 16175194289) (lf 16175194289))) (node (node (lf 1006739467) (lf 864785690951942188) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 1080973872335487006) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 1130493676355878932) (lf 119311441748119) (lf 119311441748119)) (lf 8523800687)) (node (node (lf 5838659603) (lf 1144019869408149568) (lf 5838659603) (lf 5838659603)) (node (lf 12953526455) (lf 1080969475362652206) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 882802294390292528) (lf 6241755165) (lf 6241755165)) (lf 3359023)) (node (node (lf 1400995) (lf 864785690750451728) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 1080987068085829686) (lf 17114341567) (lf 17114341567)) (node (lf 843847) (lf 6789077433839769534472) (lf 843847) (lf 843847)) (lf 3473761))) (node (node (node (lf 7158066364012550996100) (lf 100060054863900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 918834384642424860) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758931085) (lf 972862740790706184) (lf 13758931085) (lf 13758931085)) (node (lf 16443662517) (lf 7969741119849947774998) (lf 16443662517) (lf 16443662517))) (node (node (lf 918828891447050372) (lf 918841538044854318) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025196665124454420) (lf 7379508371979579588652) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106603593) (lf 1130537656821645332) (lf 48934106603593) (lf 48934106603593)) (lf 3350935)) (node (node (lf 963870386419851398) (lf 131955087138892) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548467) (lf 8265105211006091182126) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 1130522266074546232) (lf 14967038111) (lf 14967038111)) (lf 3473723)) (node (node (lf 8412526040113556504708) (lf 98961684070416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1008911876090396736) (lf 581699) (lf 581699)) (node (lf 24160026696) (lf 6789041407241773760524) (lf 24160026696) (lf 24160026696)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 16107724828) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 1135017065582231580) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 828747552983023628) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577650871) (lf 7969876235535350530084) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745353871) (lf 131953476263988) (lf 11745353871) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 9371846803936382615596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007709) (lf 1071941933532561430) (lf 1007709) (lf 1007709)) (lf 3522833)) (node (node (lf 1261056277933621256) (lf 1135024764781297750) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362575925) (lf 7527172400960118521908) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 1130534361507938372) (lf 1990885) (lf 1990885)) (lf 3162439)) (node (node (lf 12416508041) (lf 1144019866924613648) (lf 12416508041) (lf 12416508041)) (node (lf 1026932878448541828) (lf 9298122893429356281928) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104396091627) (lf 7231916387398939181068) (lf 139104396091627) (lf 139104396091627)) (lf 3408255))) (node (node (node (lf 10134560903) (lf 918821190502998046) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783085) (lf 138554572242972) (lf 106114751783085) (lf 106114751783085)) (node (lf 1089988771729391762) (lf 792718756098211854) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1040507) (lf 8781541992974418231352) (lf 1040507) (lf 1040507))) (node (node (lf 14161436819) (lf 900825489529700416) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 9371954890327439704108) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 828753601303609382) (lf 1826971) (lf 1826971)) (lf 3490079)) (node (node (lf 10551960982613777399822) (lf 1144052854756982908) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 1080987067951611956) (lf 16980091053) (lf 16980091053)) (node (lf 827461) (lf 1130538760896692312) (lf 827461) (lf 827461)) (lf 3424597)) (node (node (lf 11745452171) (lf 1008923970718318608) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 1144046260438679628) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 6051207677487115059220) (lf 1957999) (lf 1957999)) (lf 107215269134352)))) (node (node (node (node (lf 1204357) (lf 139651063988240) (lf 1204357) (lf 1204357)) (node (lf 130304812916909) (lf 1008901980485435420) (lf 130304812916909) (lf 130304812916909)) (node (lf 5167996939) (lf 698139315229851656) (lf 5167996939) (lf 5167996939)) (node (lf 16577896691) (lf 7231952420594004721684) (lf 16577896691) (lf 16577896691))) (node (node (lf 7453250302387237781643) (lf 918841537910636588) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 1080976071358775326) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 1130500273425743892) (lf 135804116164807) (lf 135804116164807)) (lf 1148555360443547838)) (node (node (lf 30238650327059) (lf 109962102210632) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526453) (lf 8265042160611307880494) (lf 12953526453) (lf 12953526453)) (node (lf 138553499295948) (lf 972874286937866288) (lf 138553499295948) (lf 138553499295948)) (lf 3211569)) (node (node (lf 10773348927598900822020) (lf 963864884028997648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819226783) (lf 1144046258962284598) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 7969741112153366380552) (lf 7986798663) (lf 7986798663)) (lf 3195235))) (node (node (node (lf 4630585349) (lf 109955995164700) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 131953609588764) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 1071941932593037320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135041812513980596) (lf 7969786155846221561878) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 1135002771931029550) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 9297969755648862617644) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401673) (lf 792718756635082774) (lf 5973401673) (lf 5973401673)) (lf 3178761)) (node (node (lf 5972877333) (lf 1144026463994478659) (lf 5972877333) (lf 5972877333)) (node (lf 1564851) (lf 1080987067548958766) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 1130534360702631992) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 10847144912192639614982) (lf 1144013269854748688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 9371909865326282195008) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 6789068428839538032652) (lf 16040960235) (lf 16040960235)) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 139648916504604) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715651726) (lf 1008918473160097820) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1843401) (lf 882790748511567884) (lf 1843401) (lf 1843401)) (node (lf 9372058511608756486326) (lf 8781478932684030279718) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 26939175854089) (lf 1144013269854871604) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772698647) (lf 1080976072298299436) (lf 31339772698647) (lf 31339772698647)) (node (lf 680011) (lf 747687708499165220) (lf 680011) (lf 680011)) (lf 3424537)) (node (node (lf 221195) (lf 1144031966183538774) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 9298059832039456702516) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 1130522267014070342) (lf 1990887) (lf 1990887)) (lf 3375433)) (node (node (lf 12416589961) (lf 1008916274136809488) (lf 12416589961) (lf 12416589961)) (node (lf 12027736542807803314182) (lf 1144046260170244168) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104396091597) (lf 7305793435686459179020) (lf 139104396091597) (lf 139104396091597)) (lf 4496523280))) (node (node (node (lf 11208351879) (lf 963857187447791646) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607919) (lf 1080958479172468766) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327672045637) (lf 1130511268139532302) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056435) (lf 8781623064364780814404) (lf 2056435) (lf 2056435))) (node (node (lf 46731190509587) (lf 918839882200670272) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 7084360467899201519662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 891803996086911014) (lf 2056395) (lf 2056395)) (lf 3227941)) (node (node (lf 8191210140077751713934) (lf 105557411463184) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 7527136373262611120182) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 1130537662861443182) (lf 7852564549) (lf 7852564549)) (lf 3424599)) (node (node (lf 24741897609229) (lf 131956428505104) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 1135030259721961556) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114734831) (lf 7231799298206673846292) (lf 17114734831) (lf 17114734831)) (lf 109964249595920)))) (node (node (node (node (lf 1204359) (lf 94562496643100) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486564) (lf 864790088797028380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 1130494775062216712) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 9076626827968315326484) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 131954482970668) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 9298167906335885885470) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571270) (lf 1130504671472320532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523849793)) (node (node (lf 118208171532435) (lf 131954818703432) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 8265060175009817395246) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 1098975076504469552) (lf 6376054815) (lf 6376054815)) (lf 3506485)) (node (node (lf 15369347237) (lf 1144008871808172048) (lf 15369347237) (lf 15369347237)) (node (lf 4362543153) (lf 8265042170506912530496) (lf 4362543153) (lf 4362543153)) (node (lf 16040911047) (lf 7969786148149640167432) (lf 16040911047) (lf 16040911047)) (lf 3260777))) (node (node (node (lf 4630683653) (lf 10939432988) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 918839882200645660) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1827015) (lf 698136016963354636) (lf 1827015) (lf 1827015)) (node (lf 17114783987) (lf 7305793441184017317910) (lf 17114783987) (lf 17114783987))) (node (node (lf 25840603750411) (lf 819754099167117364) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025317) (lf 9371765739143089799212) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288969) (lf 1130504671606538262) (lf 6510288969) (lf 6510288969)) (lf 3326217)) (node (node (lf 3825377289) (lf 16106815555) (lf 3825377289) (lf 3825377289)) (node (lf 1466539) (lf 1144046258425413678) (lf 1466539) (lf 1466539)) (node (lf 1843421) (lf 1130538758749208632) (lf 1843421) (lf 1843421)) (lf 3506497)) (node (node (lf 12282290311) (lf 131953609588752) (lf 12282290311) (lf 12282290311)) (node (lf 46734412161093) (lf 918844280784126024) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444023324234301610) (lf 8707529812508821061644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251))) (node (node (node (lf 2617319431) (lf 783715955963707422) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622125) (lf 123151745450012) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174915785) (lf 972862741059141644) (lf 16174915785) (lf 16174915785)) (node (lf 16443449529) (lf 8781623047872106397734) (lf 16443449529) (lf 16443449529))) (node (node (lf 1225005488064806924) (lf 900819991971561526) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 65424633159703) (lf 131952938745900) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 882795697320525860) (lf 1827037) (lf 1827037)) (lf 3440925)) (node (node (lf 10478020865789331144716) (lf 131956429316192) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 8265060178308352278580) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 1130534361642156102) (lf 1925315) (lf 1925315)) (lf 3375437)) (node (node (lf 101166211170440) (lf 112155823800336) (lf 101166211170440) (lf 101166211170440)) (node (lf 127008023060679) (lf 1135019264605585484) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590573) (lf 6789068429939049660430) (lf 139104127590573) (lf 139104127590573)) (lf 94562496643088))) (node (node (node (lf 13356032135) (lf 1134996726899245086) (lf 13356032135) (lf 13356032135)) (node (lf 16174817457) (lf 7379508364282998194206) (lf 16174817457) (lf 16174817457)) (node (lf 102762974726248130400632852) (lf 1062934733740933134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 114852565098911132447113276)) (node (node (lf 46732801187861) (lf 963875879145463872) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 9297969756748374245422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1130533259983028262) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 15033958558) (lf 123151744991248) (lf 15033958558) (lf 15033958558)) (node (lf 4228309023) (lf 9371846809433940754486) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 7969633025762309292040) (lf 15906676901) (lf 15906676901)) (lf 3391835)) (node (node (lf 59926403915789) (lf 139654083887120) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 9298167937122211463254) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485231) (lf 6789140490831622602772) (lf 140203773485231) (lf 140203773485231)) (lf 10939432976)))) (node (node (node (node (lf 1335435) (lf 107214061027356) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 1008905279020367900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124496039062568972) (lf 882790748243132424) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 64329148440629) (lf 6789140491931134230550) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 80999653353768227677749252) (lf 1144008871808360492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538661720085) (lf 7527055302971760164908) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 972862741596012564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371)) (node (node (lf 819742003734659206) (lf 1144024269602144328) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1007679) (lf 1008901980485746734) (lf 1007679) (lf 1007679)) (node (lf 17114603743) (lf 1130511270958104632) (lf 17114603743) (lf 17114603743)) (lf 3506487)) (node (node (lf 99517413499013) (lf 131953072652304) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559217) (lf 7896125303430559924288) (lf 12953559217) (lf 12953559217)) (node (lf 15503777959) (lf 7969885227341442498568) (lf 15503777959) (lf 15503777959)) (lf 3178861))) (node (node (node (lf 11074084997) (lf 123156241842204) (lf 11074084997) (lf 11074084997)) (node (lf 97318524477583) (lf 1144019866924613660) (lf 97318524477583) (lf 97318524477583)) (node (lf 1958031) (lf 747682759690207244) (lf 1958031) (lf 1958031)) (node (lf 17114783959) (lf 6789149506826970382372) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671480971) (lf 98966985932852) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 7527172396562072010796) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866687688) (lf 1130512368188047382) (lf 123159866687688) (lf 123159866687688)) (lf 3244303)) (node (node (lf 1261038683465875464) (lf 139648916504660) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2056363) (lf 7379562419573154644020) (lf 2056363) (lf 2056363)) (node (lf 942187) (lf 1130522266879852612) (lf 942187) (lf 942187)) (lf 3227973)) (node (node (lf 12416508069) (lf 963875879145439248) (lf 12416508069) (lf 12416508069)) (node (lf 1026932878649893058) (lf 131954817794120) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68726792233005) (lf 8707538819708075819020) (lf 68726792233005) (lf 68726792233005)) (lf 3473789))) (node (node (node (lf 2617434119) (lf 864777994370547742) (lf 2617434119) (lf 2617434119)) (node (lf 1369129474381430828) (lf 1144031961552699420) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1728595) (lf 1130485979371716622) (lf 1728595) (lf 1728595)) (node (lf 16510550200) (lf 7969885249331675054128) (lf 16510550200) (lf 16510550200))) (node (node (lf 10134659219) (lf 131953610481718) (lf 10134659219) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 9298122878036193493036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 1071946881670430756) (lf 1810587) (lf 1810587)) (lf 3359007)) (node (node (lf 85837127663780156267462668) (lf 138554572824700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 1008905279020630068) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 1130533263338471512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490125)) (node (node (lf 3154485291) (lf 1144026463994478608) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 9371909871923351961676) (lf 1646665) (lf 1646665)) (node (lf 8855504637150434525356) (lf 6789140487533087719438) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 98960543219728))) (node (node (node (lf 4899086345) (lf 783720904101576748) (lf 4899086345) (lf 4899086345)) (node (lf 3691405331) (lf 1080963976730689566) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 1130538755930636302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1139548161054572732)) (node (node (lf 98966046916740) (lf 131954483134528) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543159) (lf 8264961095818015064110) (lf 4362543159) (lf 4362543159)) (node (lf 6241820749) (lf 1130538757541249062) (lf 6241820749) (lf 6241820749)) (lf 3326247)) (node (node (lf 303139) (lf 900806791724777488) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 9371864823832450269238) (lf 8523341855) (lf 8523341855)) (node (lf 1099008066820014244) (lf 7305577260705321746440) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3318163)) (node (node (lf 90673421238057828838834188) (lf 1144001175226662940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512009) (lf 1135039062526099552) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 6789194534027151147028) (lf 16040911023) (lf 16040911023)) (lf 123158389325840))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138551552344080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 131952938418204) (lf 97318390243469) (lf 97318390243469)) (node (lf 972888033719779464) (lf 698134917183275016) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177905) (lf 8781442893991406600212) (lf 16175177905) (lf 16175177905))) (node (node (lf 80396297311661228071944203) (lf 900814494413422636) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16308953267) (lf 9298059819944828796958) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415303) (lf 747682760227078164) (lf 135804250415303) (lf 135804250415303)) (lf 115457101795695841518534718)) (node (node (lf 3691241495) (lf 1144019866924638272) (lf 3691241495) (lf 3691241495)) (node (lf 12953526455) (lf 9298023799943902789678) (lf 12953526455) (lf 12953526455)) (node (lf 8389369885) (lf 1130511270421233712) (lf 8389369885) (lf 8389369885)) (lf 3408175)) (node (node (lf 1466531) (lf 900814488306286608) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 9298167919530025418806) (lf 12819292335) (lf 12819292335)) (node (lf 843815) (lf 7305586267904576503816) (lf 843815) (lf 843815)) (lf 3490145))) (node (node (node (lf 1089541) (lf 105564055535644) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 100061195714588) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906480269) (lf 1130522262853320712) (lf 15906480269) (lf 15906480269)) (node (lf 16980549861) (lf 8781397859094644441110) (lf 16980549861) (lf 16980549861))) (node (node (lf 112161729912970) (lf 1008901984982138926) (lf 112161729912970) (lf 112161729912970)) (node (lf 93091568025198314593222676) (lf 7527082324569524437036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401685) (lf 1130538756333289492) (lf 5973401685) (lf 5973401685)) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 1135019267223158860) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 1080981569990737966) (lf 1548459) (lf 1548459)) (node (lf 2089183) (lf 1062950677531951160) (lf 2089183) (lf 2089183)) (lf 3506491)) (node (node (lf 1368103) (lf 963869282075574288) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 131954280923200) (lf 614467) (lf 614467)) (node (lf 24160010312) (lf 5534689831825006821388) (lf 24160010312) (lf 24160010312)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 138549404860444) (lf 11074183301) (lf 11074183301)) (node (lf 7010555477762724118670) (lf 1144024264971190300) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679561) (lf 828739305504964620) (lf 1679561) (lf 1679561)) (node (lf 140204310421687) (lf 7969885242734605287460) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 783713206178758790) (lf 131954483036212) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 918828887621337132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 1130534358420930582) (lf 778323) (lf 778323)) (lf 3391763)) (node (node (lf 237595) (lf 1135024762163740739) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 900818887158333492) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 1130537660042870852) (lf 1876163) (lf 1876163)) (lf 3211591)) (node (node (lf 12416589989) (lf 918844280247222288) (lf 12416589989) (lf 12416589989)) (node (lf 1630279) (lf 9371909869724328706120) (lf 1630279) (lf 1630279)) (node (lf 139104127639757) (lf 7969786150348663422988) (lf 139104127639757) (lf 139104127639757)) (lf 3506559))) (node (node (node (lf 11208302727) (lf 89620801552414) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849709) (lf 139654083887132) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327135158341) (lf 1130500273023090702) (lf 64327135158341) (lf 64327135158341)) (node (lf 1007723) (lf 7969885260326791331908) (lf 1007723) (lf 1007723))) (node (node (lf 1220629) (lf 900825483422752832) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 1135039059036438572) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 1130504672680280102) (lf 1728715) (lf 1728715)) (lf 3522847)) (node (node (lf 10671546511) (lf 1144052852273938499) (lf 10671546511) (lf 10671546511)) (node (lf 1135012671898681516) (lf 9298167918430513791028) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 827429) (lf 1071986464089030764) (lf 827429) (lf 827429)) (lf 3539285)) (node (node (lf 8633859947400709554314) (lf 131955757334544) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 9372081008709192351820) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648378493627318318) (lf 6124994653782087483412) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 109955994902544)))) (node (node (node (node (lf 1335429) (lf 89620801110044) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 131953072652316) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679563) (lf 1130484879457419272) (lf 1679563) (lf 1679563)) (node (lf 16443662547) (lf 7305739396888977145876) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 94568939421740) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 9298077834343338311710) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 828743699054944276) (lf 118211661586583) (lf 118211661586583)) (lf 1148555359906676926)) (node (node (lf 47830836371475) (lf 109956800512067) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515701) (lf 1080973873409228846) (lf 1515701) (lf 1515701)) (node (lf 6510338135) (lf 1130522265537675312) (lf 6510338135) (lf 6510338135)) (lf 3244337)) (node (node (lf 88255274414894044026257412) (lf 1008900880973791248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 7527172407557188288576) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 6789194527430081380360) (lf 7986798631) (lf 7986798631)) (lf 3178857))) (node (node (node (lf 2483134469) (lf 112161125400604) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 1135007169977434140) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663175) (lf 1130534357481406472) (lf 1663175) (lf 1663175)) (node (lf 2023543) (lf 7231952421693516349462) (lf 2023543) (lf 2023543))) (node (node (lf 25839664226315) (lf 1135014320159031342) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322573461) (lf 9371756731943835041836) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287332425) (lf 1130500273559961622) (lf 53332287332425) (lf 53332287332425)) (lf 3211529)) (node (node (lf 3825393673) (lf 1144026468625399884) (lf 3825393673) (lf 3825393673)) (node (lf 1564843) (lf 9298167915131978907694) (lf 1564843) (lf 1564843)) (node (lf 6510338137) (lf 1098979474550980664) (lf 6510338137) (lf 6510338137)) (lf 3408193)) (node (node (lf 88859811120685952352403462) (lf 900819985864507408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 1080987068756918336) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 7231790286609372577804) (lf 15906726091) (lf 15906726091)) (lf 3195253))) (node (node (node (lf 1105927) (lf 139646432993308) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 131955086163996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1974473) (lf 891797947766325260) (lf 1974473) (lf 1974473)) (node (lf 16577896665) (lf 7969876236634862157862) (lf 16577896665) (lf 16577896665))) (node (node (lf 26939175837705) (lf 1144021519816441908) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424767508519) (lf 9298077842039919706156) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007699) (lf 792723704772952100) (lf 1007699) (lf 1007699)) (lf 3490073)) (node (node (lf 1302683) (lf 131956428505123) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 9371846808334429126708) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 1062958374113345606) (lf 1892547) (lf 1892547)) (lf 3408201)) (node (node (lf 828759099600830600) (lf 131954817695760) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821732469624815622) (lf 9372081006510169096264) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091565) (lf 7969876222341210996748) (lf 139104396091565) (lf 139104396091565)) (lf 89620801110032))) (node (node (node (lf 13355835527) (lf 1008895937332641822) (lf 13355835527) (lf 13355835527)) (node (lf 12953460909) (lf 9371720695450234617886) (lf 12953460909) (lf 12953460909)) (node (lf 64327135043605) (lf 891797947900542990) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 8707836089169320017990) (lf 2056427) (lf 2056427))) (node (node (lf 3557007381) (lf 105564055699520) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 7379508373079091216430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 1130512369261789222) (lf 1663131) (lf 1663131)) (lf 3309861)) (node (node (lf 15101075615) (lf 109955994845200) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 7896107283534492270646) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 5460866824533992112136) (lf 6778560549) (lf 6778560549)) (lf 3490135)) (node (node (lf 26941055082509) (lf 1135030259721961488) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899512329) (lf 138554572243028) (lf 4899512329) (lf 4899512329)) (node (lf 140203907735727) (lf 7305586274501646270484) (lf 140203907735727) (lf 140203907735727)) (lf 112161125400592)))) (node (node (node (node (lf 1335431) (lf 107213926793244) (lf 1335431) (lf 1335431)) (node (lf 8707655931444491223180) (lf 900818886352863260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 792718755695558664) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 7305793440084505690132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143965709) (lf 1135001675037114412) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 1135039058096914462) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 882790749048438804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8523620417)) (node (node (lf 100615985488007) (lf 1135017068199903304) (lf 100615985488007) (lf 100615985488007)) (node (lf 1007677) (lf 1080976072432517166) (lf 1007677) (lf 1007677)) (node (lf 8523603999) (lf 1130537658700693552) (lf 8523603999) (lf 8523603999)) (lf 3359031)) (node (node (lf 12148056197) (lf 900815587817930768) (lf 12148056197) (lf 12148056197)) (node (lf 11806208975238779568176) (lf 1080973874617188416) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911015) (lf 7969822176946659196936) (lf 16040911015) (lf 16040911015)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 5637693468) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 105558753935388) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1958087) (lf 698139315498287116) (lf 1958087) (lf 1958087)) (node (lf 16577880279) (lf 7969876227838769135638) (lf 16577880279) (lf 16577880279))) (node (node (lf 9961448974183116652550) (lf 864790095440904244) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025301) (lf 7379562415175108132908) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272279) (lf 882790749182656534) (lf 15101272279) (lf 15101272279)) (lf 3490059)) (node (node (lf 5972860937) (lf 16107724884) (lf 5972860937) (lf 5972860937)) (node (lf 1466523) (lf 9372080992216517935150) (lf 1466523) (lf 1466523)) (node (lf 1843417) (lf 891820488761327684) (lf 1843417) (lf 1843417)) (lf 3547567)) (node (node (lf 15503646887) (lf 1144014369366392848) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 1080976074177347656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 6493929530858903093260) (lf 1941613) (lf 1941613)) (lf 3187075))) (node (node (node (lf 4764803079) (lf 810737553727979550) (lf 4764803079) (lf 4764803079)) (node (lf 26941189365777) (lf 16106815516) (lf 26941189365777) (lf 26941189365777)) (node (lf 16175079629) (lf 1062934733606715404) (lf 16175079629) (lf 16175079629)) (node (lf 16510779608) (lf 7969822198936891752496) (lf 16510779608) (lf 16510779608))) (node (node (lf 1225005488064790536) (lf 918834384642531382) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 93694038668630720082395158) (lf 1135001672419541036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 891802896575283236) (lf 1810643) (lf 1810643)) (lf 3473693)) (node (node (lf 10478164980977407000588) (lf 1135030262339436640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 1080976072835170356) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 1130537660177088582) (lf 1925283) (lf 1925283)) (lf 3391821)) (node (node (lf 101166882275464) (lf 1008918473160097808) (lf 101166882275464) (lf 101166882275464)) (node (lf 15503909063) (lf 1144026463994544204) (lf 15503909063) (lf 15503909063)) (node (lf 139104127393965) (lf 6124994650483552600078) (lf 139104127393965) (lf 139104127393965)) (lf 107213926793232))) (node (node (node (lf 7305658333200028598407) (lf 1134993975838007326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1080969475564880044) (lf 7896017198347805163550) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 1071941932995690510) (lf 1761367) (lf 1761367)) (lf 139104664527069)) (node (node (lf 98966046916740) (lf 1008911880586788928) (lf 98966046916740) (lf 98966046916740)) (node (lf 1515577) (lf 9371756733043346669614) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 1071947981182058534) (lf 6510321741) (lf 6510321741)) (lf 3227943)) (node (node (lf 15033958558) (lf 16106356752) (lf 15033958558) (lf 15033958558)) (node (lf 8523341879) (lf 7896125297933001785398) (lf 8523341879) (lf 8523341879)) (node (lf 16443547845) (lf 5534689829625983565832) (lf 16443547845) (lf 16443547845)) (lf 3440987)) (node (node (lf 90671650296583557193433100) (lf 1144052852273938448) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125765) (lf 1135039061855010902) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943791) (lf 7969732111551181389844) (lf 16040943791) (lf 16040943791)) (lf 5637693456)))) (node (node (node (node (lf 1597579) (lf 98966985670684) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 131953475354652) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153036) (lf 1130511267736879112) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727329169461) (lf 7969732112650693017622) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000834017446539126980612) (lf 1144021519279570988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 1080959579623637036) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 1130522263658627092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 963857191810515078) (lf 112161125466188) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417835) (lf 131953072963630) (lf 417835) (lf 417835)) (node (lf 15101321375) (lf 891813891691561016) (lf 15101321375) (lf 15101321375)) (lf 3359035)) (node (node (lf 125906229502117) (lf 1135002771930857488) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953526449) (lf 1080976073640476736) (lf 12953526449) (lf 12953526449)) (node (lf 24160026724) (lf 8707836055084459556872) (lf 24160026724) (lf 24160026724)) (lf 3195245))) (node (node (node (lf 13221568645) (lf 123151745310748) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221927) (lf 109956800512028) (lf 131403519221927) (lf 131403519221927)) (node (lf 13624729743) (lf 1130494775330652172) (lf 13624729743) (lf 13624729743)) (node (lf 17114783927) (lf 7969741127546529169444) (lf 17114783927) (lf 17114783927))) (node (node (lf 11745222795) (lf 98961684193332) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 900814489111822380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 1130522263792844822) (lf 778333) (lf 778333)) (lf 3408145)) (node (node (lf 1261056275651919880) (lf 139646433132611) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 2056347) (lf 7527136372163099492404) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 1062957274601717828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260741)) (node (node (lf 11208532105) (lf 1008911876090232848) (lf 11208532105) (lf 11208532105)) (node (lf 918844288368394372) (lf 1135017065582329928) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13429788191944845590604) (lf 6789140486433576091660) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3539325))) (node (node (node (lf 4764917767) (lf 900809546275553310) (lf 4764917767) (lf 4764917767)) (node (lf 1369121227842879504) (lf 131956428505116) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5839167571) (lf 738675560569667598) (lf 5839167571) (lf 5839167571)) (node (lf 16376332472) (lf 7305793459875714990136) (lf 16376332472) (lf 16376332472))) (node (node (lf 12013707411) (lf 131953609695286) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 9371909854331165917228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827027) (lf 1130537657895387172) (lf 1827027) (lf 1827027)) (lf 3408159)) (node (node (lf 1302559) (lf 139654084190334) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 131953475616820) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 1071975468972752984) (lf 1876069) (lf 1876069)) (lf 3539277)) (node (node (lf 11745468587) (lf 117653516222480) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 1080987069562224716) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298240007368015970476) (lf 7305793436785970806798) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 100060054863888))) (node (node (node (lf 9740205138888510980100) (lf 878297596391964716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7717969971) (lf 7379562407478526738462) (lf 7717969971) (lf 7717969971)) (node (lf 103366625961301253300994070) (lf 698140415546802196) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1139548160517701820)) (node (node (lf 12080816260) (lf 1135012670153392192) (lf 12080816260) (lf 12080816260)) (node (lf 4362543157) (lf 1080963977804431406) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 828759092217905179) (lf 8389369941) (lf 8389369941)) (lf 3391789)) (node (node (lf 319523) (lf 918821190502694928) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 131953609834550) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 7969660047360073564168) (lf 1892455) (lf 1892455)) (lf 3375457)) (node (node (lf 90673421238059478307602444) (lf 864785690750451740) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119310502125705) (lf 1144046261780856928) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718383) (lf 7231916391796985692180) (lf 17114718383) (lf 17114718383)) (lf 16107462672))))) (node (node (node (node (node (lf 1106053) (lf 139648916504592) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 1135001672419213340) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 698136016694919176) (lf 1663051) (lf 1663051)) (node (lf 132507124990128) (lf 9002803822876323872788) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 9597722763) (lf 900827139401121836) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 9371846796239801221150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 1130494775867523092) (lf 119311441649815) (lf 119311441649815)) (lf 1148555360443678942)) (node (node (lf 5838725143) (lf 1144021520621748288) (lf 5838725143) (lf 5838725143)) (node (lf 1515703) (lf 9371810776238875213870) (lf 1515703) (lf 1515703)) (node (lf 16980386013) (lf 891809493645049904) (lf 16980386013) (lf 16980386013)) (lf 3457327)) (node (node (lf 1351717) (lf 918828887084204048) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 9371954895824997842998) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 7969669054559328321544) (lf 7449927751) (lf 7449927751)) (lf 3514795))) (node (node (node (lf 872488965) (lf 105557613084700) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 963870381587218460) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 1062934733338279944) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980549813) (lf 6789194535126662774806) (lf 16980549813) (lf 16980549813))) (node (node (lf 918828891447050372) (lf 131953073610798) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 8264952087519248678956) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287348809) (lf 738675561106538518) (lf 53332287348809) (lf 53332287348809)) (lf 3514795)) (node (node (lf 1543675913) (lf 1135019264605519939) (lf 1543675913) (lf 1543675913)) (node (lf 1548443) (lf 9298122879135705120814) (lf 1548443) (lf 1548443)) (node (lf 1826975) (lf 1130533261190987832) (lf 1826975) (lf 1826975)) (lf 3277117)) (node (node (lf 10847144912193109418018) (lf 1008905279020367888) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 680003) (lf 1080981571198697536) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 6051198665889813790732) (lf 7449976939) (lf 7449976939)) (lf 3309935))) (node (node (node (lf 13221666949) (lf 138546787147804) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 112155823800348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1843405) (lf 1130504670935449612) (lf 1843405) (lf 1843405)) (node (lf 140204310323383) (lf 8781623046772594769956) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9346855575561) (lf 1135006073083625524) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 7896125292435443646508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778315) (lf 1130537656955863062) (lf 778315) (lf 778315)) (lf 3375385)) (node (node (lf 253979) (lf 1144031964036055126) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 7896107282434980642868) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 1130538759554515012) (lf 1876131) (lf 1876131)) (lf 3293511)) (node (node (lf 11879620745) (lf 109956800512016) (lf 11879620745) (lf 11879620745)) (node (lf 47833655336967) (lf 9371954905720602493000) (lf 47833655336967) (lf 47833655336967)) (node (lf 139104127639725) (lf 7969822179145682452492) (lf 139104127639725) (lf 139104127639725)) (lf 3277185))) (node (node (node (lf 13355786375) (lf 86867056287774) (lf 13355786375) (lf 13355786375)) (node (lf 12953460911) (lf 1144052852273938460) (lf 12953460911) (lf 12953460911)) (node (lf 64327403610181) (lf 1130504671069667342) (lf 64327403610181) (lf 64327403610181)) (node (lf 2072827) (lf 8707755023276515573828) (lf 2072827) (lf 2072827))) (node (node (lf 1946329107) (lf 900827140743299136) (lf 1946329107) (lf 1946329107)) (node (lf 135801968320663) (lf 1144046258291195948) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 882796796832153638) (lf 2056403) (lf 2056403)) (lf 3178789)) (node (node (lf 12819095703) (lf 1144052856904466556) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 1135039059573309492) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1130537662727225452) (lf 7315693637) (lf 7315693637)) (lf 3359063)) (node (node (lf 1417261) (lf 1135024762163740688) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 131955757334612) (lf 4899528713) (lf 4899528713)) (node (lf 140203907735787) (lf 6493929535256949604372) (lf 140203907735787) (lf 140203907735787)) (lf 109962102112272)))) (node (node (node (node (lf 1597573) (lf 86865915133980) (lf 1597573) (lf 1597573)) (node (lf 130304812884109) (lf 1135002771930857500) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925323) (lf 1130485978969063432) (lf 1925323) (lf 1925323)) (node (lf 16443662515) (lf 7969822183543728963604) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 94563637682220) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864371) (lf 9371864810638310735902) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804653068487) (lf 828747553519894548) (lf 135804653068487) (lf 135804653068487)) (lf 9408965512754617893054)) (node (node (lf 47832447049751) (lf 963880277192015939) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581241) (lf 9371846805035894243374) (lf 1581241) (lf 1581241)) (node (lf 8523620447) (lf 1062946279485440048) (lf 8523620447) (lf 8523620447)) (lf 3375413)) (node (node (lf 12148121765) (lf 131952938418192) (lf 12148121765) (lf 12148121765)) (node (lf 17114325151) (lf 900825484228100160) (lf 17114325151) (lf 17114325151)) (node (lf 6912794663) (lf 7231916385199915925512) (lf 6912794663) (lf 6912794663)) (lf 3211625))) (node (node (node (lf 4630618117) (lf 112155286855708) (lf 4630618117) (lf 4630618117)) (node (lf 91276186993368266130636814) (lf 1144014369366392860) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1958091) (lf 1130537656016338952) (lf 1958091) (lf 1958091)) (node (lf 69826975031351) (lf 7969822184643240591382) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 25839664226311) (lf 1144009973803499566) (lf 25839664226311) (lf 25839664226311)) (node (lf 103916265447573) (lf 8264961094718503436332) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288981) (lf 828747553654112278) (lf 6510288981) (lf 6510288981)) (lf 3227913)) (node (node (lf 5972877321) (lf 117653516222531) (lf 5972877321) (lf 5972877321)) (node (lf 1564827) (lf 9371954891426951331886) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348696) (lf 1130537659237564472) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440961)) (node (node (lf 12282355879) (lf 963870381587218448) (lf 12282355879) (lf 12282355879)) (node (lf 1728707) (lf 1135039060378615872) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 7305577262904345001996) (lf 15906726059) (lf 15906726059)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 139651063988252) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 1135019264605519900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974497) (lf 1130512367516958732) (lf 1974497) (lf 1974497)) (node (lf 16577896633) (lf 7969885243834116915238) (lf 16577896633) (lf 16577896633))) (node (node (lf 10035244958226898321416) (lf 864791194952532022) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 30239992635415) (lf 9371864818334892130348) (lf 30239992635415) (lf 30239992635415)) (node (lf 679963) (lf 828752501791981604) (lf 679963) (lf 679963)) (lf 3375389)) (node (node (lf 1269907) (lf 131956429054048) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 918833285667848244) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 1130533262130511942) (lf 1892515) (lf 1892515)) (lf 3424585)) (node (node (lf 101166882275492) (lf 1135017065582231568) (lf 101166882275492) (lf 101166882275492)) (node (lf 12027736550504384708614) (lf 1008918473160163404) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057627309) (lf 7969885229540465754124) (lf 132507057627309) (lf 132507057627309)) (lf 86865915133968))) (node (node (node (lf 11208417415) (lf 131952335372318) (lf 11208417415) (lf 11208417415)) (node (lf 16174686381) (lf 7379481342685233922078) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632900) (lf 1130512367651176462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2072701) (lf 8781623065464292442182) (lf 2072701) (lf 2072701))) (node (node (lf 5704491029) (lf 105558753960000) (lf 5704491029) (lf 5704491029)) (node (lf 9076626847213796245654) (lf 8264952088618760306734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 1130522264866586662) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326245)) (node (node (lf 1573022) (lf 5637373968) (lf 1573022) (lf 1573022)) (node (lf 8523358271) (lf 8265042165009354391606) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 5534653800828964536328) (lf 16443613413) (lf 16443613413)) (lf 3539287)) (node (node (lf 59926672416805) (lf 1144037459110920208) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973286921) (lf 139654083887188) (lf 5973286921) (lf 5973286921)) (node (lf 16175194287) (lf 7969669061156398088212) (lf 16175194287) (lf 16175194287)) (lf 112155286855696)))) (node (node (node (node (lf 1597575) (lf 95668450738204) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486540) (lf 918833285130780700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124504285601153092) (lf 1130500272620437512) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2007157) (lf 7969876226739257507860) (lf 2007157) (lf 2007157))) (node (node (lf 42334217707533) (lf 1135014320024813612) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 1144046257351671838) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 891797948303196180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8389402689)) (node (node (lf 118208171532423) (lf 1135017065582231619) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 9298077843139431333934) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 1130538758212337712) (lf 15101321431) (lf 15101321431)) (lf 3408183)) (node (node (lf 15369412773) (lf 963865983540641808) (lf 15369412773) (lf 15369412773)) (node (lf 12953575609) (lf 9371846814931498893376) (lf 12953575609) (lf 12953575609)) (node (lf 16577781959) (lf 7305793433487435923464) (lf 16577781959) (lf 16577781959)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 117658683621404) (lf 9463472261) (lf 9463472261)) (node (lf 97318524510375) (lf 131954280759324) (lf 97318524510375) (lf 97318524510375)) (node (lf 1630351) (lf 698140415009931276) (lf 1630351) (lf 1630351)) (node (lf 16577880247) (lf 7969885235038023893014) (lf 16577880247) (lf 16577880247))) (node (node (lf 9961448981879698046982) (lf 900818892459933748) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103915996881045) (lf 7527136367765052981292) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 1130511268676403222) (lf 14564384969) (lf 14564384969)) (lf 3244301)) (node (node (lf 5973155861) (lf 138549404860500) (lf 5973155861) (lf 5973155861)) (node (lf 2056371) (lf 7896026217641687826484) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 1130512371275055172) (lf 843877) (lf 843877)) (lf 3178821)) (node (node (lf 8486322024707295297670) (lf 900825483422728208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 9298077857433082495048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792478797) (lf 6789077436038792790028) (lf 68726792478797) (lf 68726792478797)) (lf 3219847))) (node (node (node (lf 2617368583) (lf 819744752982736926) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622097) (lf 131955757334556) (lf 35737416622097) (lf 35737416622097)) (node (lf 16175079625) (lf 1071941932861472780) (lf 16175079625) (lf 16175079625)) (node (lf 16510779576) (lf 7305793455477668479024) (lf 16510779576) (lf 16510779576))) (node (node (lf 1204243) (lf 100061195821110) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 8265105209906579554348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 1130512369127571492) (lf 1810635) (lf 1810635)) (lf 3490077)) (node (node (lf 10478164998020038606868) (lf 1144037461594194016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 95509714830349899516968988) (lf 9298077846437966217268) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1990851) (lf 1130538759688732742) (lf 1990851) (lf 1990851)) (lf 3440973)) (node (node (lf 101166882259080) (lf 131955086163984) (lf 101166882259080) (lf 101166882259080)) (node (lf 14430036103) (lf 1080981572004003916) (lf 14430036103) (lf 14430036103)) (node (lf 9298240007368016167116) (lf 6789077437138304417806) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 95668450738192))) (node (node (node (lf 1122313) (lf 1144003926154002462) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1080962877219045406) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 1130534357884059662) (lf 65426915254343) (lf 65426915254343)) (lf 1139548161054703836)) (node (node (lf 10000416900) (lf 131954281570368) (lf 10000416900) (lf 10000416900)) (node (lf 35737953558581) (lf 7379517380278345973806) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 1130534359494672422) (lf 8389402717) (lf 8389402717)) (lf 3260711)) (node (node (lf 15033958558) (lf 138546786828304) (lf 15033958558) (lf 15033958558)) (node (lf 4228243487) (lf 1080976072969388086) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 6493920521460625080328) (lf 16443547813) (lf 16443547813)) (lf 3473755)) (node (node (lf 90673421184014633310388236) (lf 963857187447488540) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 110514274869385) (lf 1144046261109768278) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 6789149498030877360148) (lf 17114718439) (lf 17114718439)) (lf 123156241842192)))) (node (node (node (node (lf 1335443) (lf 98960543219740) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 1135006070465789980) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285601103884) (lf 891797947497889800) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13724936101522781798452) (lf 6789149499130388987926) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 94567463469188) (lf 810743601377476654) (lf 94567463469188) (lf 94567463469188)) (node (lf 93089501971846011145191444) (lf 9297942734051098345516) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777753) (lf 1062934734143586324) (lf 1777753) (lf 1777753)) (lf 3219847)) (node (node (lf 963870386419851410) (lf 112155823800387) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 94905178124558540946620442) (lf 1135002771931168814) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827031) (lf 1130512370469748792) (lf 1827031) (lf 1827031)) (lf 3391803)) (node (node (lf 125905692565637) (lf 1144009971319816208) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305118384) (lf 9298077853035035983936) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 197918938923080) (lf 8781623031379431981064) (lf 197918938923080) (lf 197918938923080)) (lf 3244397))) (node (node (node (lf 10000375941) (lf 16107462684) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221903) (lf 1008916274136809500) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966907023) (lf 792718755963994124) (lf 14966907023) (lf 14966907023)) (node (lf 16577781975) (lf 7969822192339821985828) (lf 16577781975) (lf 16577781975))) (node (node (lf 96217938911367) (lf 963869287243235380) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 1080973873275011116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 1062934734277804054) (lf 761939) (lf 761939)) (lf 3457297)) (node (node (lf 1261056277933637652) (lf 131955757965398) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 9224227824150015983770) (lf 864790090139303988) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 1130533261996294212) (lf 1892581) (lf 1892581)) (lf 3293509)) (node (node (lf 12416589991) (lf 131954280759312) (lf 12416589991) (lf 12416589991)) (node (lf 8412634141899923931268) (lf 1144024264971288648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429788191944845590572) (lf 6789149493632830849036) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 900806791725080606) (lf 4765048839) (lf 4765048839)) (node (lf 1369129474381414416) (lf 1135030259721961500) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16309215443) (lf 747682759824424974) (lf 16309215443) (lf 16309215443)) (node (lf 2056315) (lf 7969876246530466807864) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 1135007172595253302) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1080987067414741036) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 792724804284579878) (lf 1827019) (lf 1827019)) (lf 3440927)) (node (node (lf 10551816850382935736334) (lf 139654083887171) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 1080981570393391156) (lf 12685058221) (lf 12685058221)) (node (lf 893029) (lf 1130534362850115672) (lf 893029) (lf 893029)) (lf 3375445)) (node (node (lf 11611234443) (lf 123151745450000) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 9298167931624653324364) (lf 4899528773) (lf 4899528773)) (node (lf 9298226494919463764140) (lf 7969876223440722624526) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 105564055535632))) (node (node (node (lf 13490004101) (lf 810742501865848876) (lf 13490004101) (lf 13490004101)) (node (lf 12282405043) (lf 900806792530427934) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 1130485979774369812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9335178535360133824700)) (node (node (lf 1237015) (lf 1135012667535679552) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 9371765740242601426990) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 828759098861748272) (lf 6241820701) (lf 6241820701)) (lf 3457325)) (node (node (lf 1351843) (lf 131951998779408) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 1080981570527608886) (lf 12953575599) (lf 12953575599)) (node (lf 909415) (lf 6124994647185017716744) (lf 909415) (lf 909415)) (lf 3408225)) (node (node (lf 97318390292645) (lf 900814488306286620) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 9372081019704308629600) (lf 14564270277) (lf 14564270277)) (node (lf 9372026984762366017710) (lf 7305703368091958116372) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 16106676240))))) (node (node (node (node (node (lf 1138821) (lf 139646432993296) (lf 1138821) (lf 1138821)) (node (lf 103915728511117) (lf 1144008871808172060) (lf 103915728511117) (lf 103915728511117)) (node (lf 7181279307) (lf 1130481580922486792) (lf 7181279307) (lf 7181279307)) (node (lf 7986913395) (lf 9076590799171296296980) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476787339) (lf 918828892922937388) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 7896125284738862252062) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 792718756500865044) (lf 135804250415255) (lf 135804250415255)) (lf 1148555360443678910)) (node (node (lf 5838921751) (lf 918844280247222339) (lf 5838921751) (lf 5838921751)) (node (lf 12953526453) (lf 7896107279136445759534) (lf 12953526453) (lf 12953526453)) (node (lf 16980353229) (lf 1130512369932877872) (lf 16980353229) (lf 16980353229)) (lf 3178801)) (node (node (lf 10773348923200854310916) (lf 94563637493776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325175) (lf 1135039059707527222) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 7305658325498614562824) (lf 7449927719) (lf 7449927719)) (lf 3539297))) (node (node (node (lf 1409359877) (lf 109962102112284) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 1008906378532012060) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 1130533257969762312) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443547829) (lf 7305703369191469744150) (lf 16443547829) (lf 16443547829))) (node (node (lf 112161729912964) (lf 1135002774548742190) (lf 112161729912964) (lf 112161729912964)) (node (lf 99517816152213) (lf 1080962878158569516) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288983) (lf 1130494776001740822) (lf 6510288983) (lf 6510288983)) (lf 3383707)) (node (node (lf 3825393685) (lf 1144026466477916236) (lf 3825393685) (lf 3825393685)) (node (lf 2056381) (lf 9371909855430677545006) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 1071957876786708536) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 10847144907794593103878) (lf 131953475354640) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 109412288176133265261412394) (lf 6493920523659648335884) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 138551552344092) (lf 13221798021) (lf 13221798021)) (node (lf 8781442908838841073806) (lf 963882476215304220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1974477) (lf 882782497342185484) (lf 1974477) (lf 1974477)) (node (lf 140204310192311) (lf 7305739406784581795878) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 26939175854093) (lf 1144013272338382900) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 1007711) (lf 1130538756467507222) (lf 1007711) (lf 1007711)) (lf 3408153)) (node (node (lf 221203) (lf 1144031961552699459) (lf 221203) (lf 221203)) (node (lf 8389140541) (lf 1080973873811882036) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 972886381565771846) (lf 1925351) (lf 1925351)) (lf 3342663)) (node (node (lf 12416491657) (lf 963880277192015888) (lf 12416491657) (lf 12416491657)) (node (lf 12027736550504451858498) (lf 1135039060915486792) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 139104396091621) (lf 8707691942095406694412) (lf 139104396091621) (lf 139104396091621)) (lf 10938974224))) (node (node (node (lf 10134610055) (lf 963859941058854942) (lf 10134610055) (lf 10134610055)) (node (lf 16174686383) (lf 7527046288075924013086) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 882790748645785614) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 8707836088069808390212) (lf 2089211) (lf 2089211))) (node (node (lf 29139004465171) (lf 918839888039215168) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 9372080991117006307372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 1130511269750145062) (lf 1728667) (lf 1728667)) (lf 3195173)) (node (node (lf 12819095695) (lf 98959536390160) (lf 12819095695) (lf 12819095695)) (node (lf 4362592311) (lf 1144046258828066868) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 1108015261108060268) (lf 7315693605) (lf 7315693605)) (lf 3408215)) (node (node (lf 26941055131685) (lf 1144031961552699408) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973286981) (lf 131956428505172) (lf 5973286981) (lf 5973286981)) (node (lf 140203907735783) (lf 6789077440436839301140) (lf 140203907735783) (lf 140203907735783)) (lf 109955995164688)))) (node (node (node (node (lf 1138823) (lf 94568939094044) (lf 1138823) (lf 1138823)) (node (lf 6936768500368374268044) (lf 1144009971319816220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 738675560167014408) (lf 1663115) (lf 1663115)) (node (lf 16577880275) (lf 9002839851673342902292) (lf 16577880275) (lf 16577880275))) (node (node (lf 42332338626571) (lf 131952939393068) (lf 42332338626571) (lf 42332338626571)) (node (lf 29140480991253) (lf 1080981568916996126) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 828743703551475732) (lf 135804116066455) (lf 135804116066455)) (lf 8523849825)) (node (node (lf 100615985488019) (lf 131954817695811) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 7896125293534955274286) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 1071953478740197424) (lf 8523604055) (lf 8523604055)) (lf 3424565)) (node (node (lf 11611185285) (lf 1135001672419213328) (lf 11611185285) (lf 11611185285)) (node (lf 1581121) (lf 7896107289032050409536) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 7305703361494888349704) (lf 16577847527) (lf 16577847527)) (lf 3228009))) (node (node (node (lf 2483200005) (lf 112163272884252) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169894) (lf 900825483422728220) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663119) (lf 1130538755527983112) (lf 1663119) (lf 1663119)) (node (lf 13798732086116386390070) (lf 9076626829067826954262) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 25840603766799) (lf 1144021519413788718) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 1080963977670213676) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 828744803063103510) (lf 5973385289) (lf 5973385289)) (lf 3293449)) (node (node (lf 5973155863) (lf 16107462740) (lf 5973155863) (lf 5973155863)) (node (lf 2056383) (lf 1135039059170656302) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 1107986673805738040) (lf 1843423) (lf 1843423)) (lf 3473729)) (node (node (lf 15503581351) (lf 1008906378532012048) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 1144046259633373248) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 7969660049559096819724) (lf 16040943787) (lf 16040943787)) (lf 3277175))) (node (node (node (lf 1543577607) (lf 774708756708950046) (lf 1543577607) (lf 1543577607)) (node (lf 1450033) (lf 1144026463994478620) (lf 1450033) (lf 1450033)) (node (lf 15101173961) (lf 972854491231772684) (lf 15101173961) (lf 15101173961)) (node (lf 16577667257) (lf 8781541983078813581350) (lf 16577667257) (lf 16577667257))) (node (node (lf 1224988445433233416) (lf 864791188510081078) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 1008900880974118956) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608356753915930) (lf 1130504672546062372) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3391773)) (node (node (lf 1269899) (lf 131956428505155) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 7896125296833490157620) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 1071965573368102982) (lf 1990891) (lf 1990891)) (lf 3457353)) (node (node (lf 96768164659336) (lf 1144024264971190288) (lf 96768164659336) (lf 96768164659336)) (node (lf 14430052551) (lf 131955086229580) (lf 14430052551) (lf 14430052551)) (node (lf 139104127590605) (lf 8707836057283482812428) (lf 139104127590605) (lf 139104127590605)) (lf 94568939094032))) (node (node (node (lf 13355901063) (lf 131951999082526) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607917) (lf 1080959578684112926) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762089264516544363790356) (lf 1130522263255973902) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389566573)) (node (node (lf 5704687637) (lf 963875884313002048) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 1080962878292787246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1062940781927301158) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 1835166) (lf 117653515763728) (lf 1835166) (lf 1835166)) (node (lf 4228309039) (lf 1080973873946099766) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 7969624018563054534664) (lf 15906676933) (lf 15906676933)) (lf 3359067)) (node (node (lf 59926672416781) (lf 138554572242960) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101460469257547055112) (lf 1080987070233313366) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 17114718443) (lf 9002686729286012026900) (lf 17114718443) (lf 17114718443)) (lf 112163272884240)))) (node (node (node (node (lf 1204363) (lf 95662008287260) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 98961684070428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249052438445024641036) (lf 1130504670667014152) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727329415253) (lf 7969885233938512265236) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 42334217805837) (lf 1144008874291871788) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864341) (lf 7379481350381815316524) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076770979996205891734) (lf 1130512368053829652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 211114689265728)) (node (node (lf 118209782210711) (lf 1135017070347386952) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 9371864819434403758126) (lf 516139) (lf 516139)) (node (lf 1843423) (lf 882806692436803640) (lf 1843423) (lf 1843423)) (lf 3424567)) (node (node (lf 15369281669) (lf 1008901980485435408) (lf 15369281669) (lf 15369281669)) (node (lf 12953575601) (lf 918839882737614912) (lf 12953575601) (lf 12953575601)) (node (lf 16577781927) (lf 7969876220142187741192) (lf 16577781927) (lf 16577781927)) (lf 3506539))) (node (node (node (lf 10000343173) (lf 117653516083228) (lf 10000343173) (lf 10000343173)) (node (lf 97318524510351) (lf 1135012667535654940) (lf 97318524510351) (lf 97318524510351)) (node (lf 1958111) (lf 738675560435449868) (lf 1958111) (lf 1958111)) (node (lf 17114783975) (lf 8781541974282720559126) (lf 17114783975) (lf 17114783975))) (node (node (lf 96217938911371) (lf 918833290969448500) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460757) (lf 1080969475228434476) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272265) (lf 891797948437413910) (lf 15101272265) (lf 15101272265)) (lf 3162383)) (node (node (lf 5973155849) (lf 138546787287107) (lf 5973155849) (lf 5973155849)) (node (lf 1400987) (lf 1080963978207084596) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 972885282054144068) (lf 942181) (lf 942181)) (lf 3195205)) (node (node (lf 11879637157) (lf 918839882200645648) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115943859833552900) (lf 9371864833728054919240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792429613) (lf 7969669056758351577100) (lf 68726792429613) (lf 68726792429613)) (lf 3416479))) (node (node (node (lf 4764852231) (lf 864780749256523806) (lf 4764852231) (lf 4764852231)) (node (lf 35737416605713) (lf 1135024762163740700) (lf 35737416605713) (lf 35737416605713)) (node (lf 131956429390024) (lf 1130537656284774412) (lf 131956429390024) (lf 131956429390024)) (node (lf 135256306548920) (lf 7969876242132420296752) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 82814444134824463330082835) (lf 963870386754863158) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 1080981569856520236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 1062939682415673380) (lf 2056413) (lf 2056413)) (lf 3522845)) (node (node (lf 10478164998020038606860) (lf 138554572562556) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 9371864822732938641460) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 1062968269717995608) (lf 1990819) (lf 1990819)) (lf 3457357)) (node (node (lf 1400875) (lf 1135019264605519888) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 9298122895628379537484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007368016167084) (lf 9076473702282449567758) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 98966985670672))) (node (node (node (lf 4899020807) (lf 1144001175226966046) (lf 4899020807) (lf 4899020807)) (node (lf 3691421747) (lf 7379517371482252951582) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1130537656418992142) (lf 48934106488855) (lf 48934106488855)) (lf 1139548161054703804)) (node (node (lf 12080816274) (lf 131954280783936) (lf 12080816274) (lf 12080816274)) (node (lf 3825655861) (lf 7896026214343152943150) (lf 3825655861) (lf 3825655861)) (node (lf 6510321693) (lf 1130537658029604902) (lf 6510321693) (lf 6510321693)) (lf 3309863)) (node (node (lf 1835200) (lf 139646432673808) (lf 1835200) (lf 1835200)) (node (lf 8523341871) (lf 9298077847537477845046) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 6789068426640514777096) (lf 15369543845) (lf 15369543845)) (lf 3539291)) (node (node (lf 90673421238059478307651596) (lf 131951998779420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 9372081014206750490710) (lf 14564270279) (lf 14564270279)) (node (lf 140203773452463) (lf 7969741118750436147220) (lf 140203773452463) (lf 140203773452463)) (lf 123151745310736)))) (node (node (node (node (lf 1597587) (lf 100066497314844) (lf 1597587) (lf 1597587)) (node (lf 26941189349391) (lf 1144013269854748700) (lf 26941189349391) (lf 26941189349391)) (node (lf 15906480325) (lf 1130512367248523272) (lf 15906480325) (lf 15906480325)) (node (lf 16980549875) (lf 7305658333195195957270) (lf 16980549875) (lf 16980549875))) (node (node (lf 112159649513604) (lf 864786796906020910) (lf 112159649513604) (lf 112159649513604)) (node (lf 93091568025198314593337364) (lf 9371729710346070769708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 1071941933398343700) (lf 53332287348821) (lf 53332287348821)) (lf 3293443)) (node (node (lf 963870385950048390) (lf 131955086876748) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 1144009971320127534) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 972878684984377400) (lf 17114587351) (lf 17114587351)) (lf 3440955)) (node (node (lf 125906229436549) (lf 900818886352863248) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 9371864829330008408128) (lf 565315) (lf 565315)) (node (lf 197918938923080) (lf 9002983960264349253640) (lf 197918938923080) (lf 197918938923080)) (lf 3309933))) (node (node (node (lf 11074117765) (lf 16106676252) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971407) (lf 131954817695772) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040648847) (lf 1130500272888872972) (lf 16040648847) (lf 16040648847)) (node (lf 16577781943) (lf 8781478931584518651940) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671480967) (lf 1008905283517022260) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 9298059827641410191404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 1130533258909286422) (lf 761931) (lf 761931)) (lf 3490065)) (node (node (lf 1261056277933637640) (lf 131955757334595) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1548349) (lf 1080969475765305396) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 1071964473856475204) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 11879637129) (lf 1135012667535654928) (lf 11879637129) (lf 11879637129)) (node (lf 1026930679425286276) (lf 1080981571735568456) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429720636300764741676) (lf 6789194529629104635916) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 918823944785068062) (lf 9597689991) (lf 9597689991)) (node (lf 11879702701) (lf 1144037459110920220) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 1130494775464869902) (lf 14430134419) (lf 14430134419)) (node (lf 1024123) (lf 7969885253729721565240) (lf 1024123) (lf 1024123))) (node (node (lf 14161207443) (lf 1144014371850010678) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 9298167914032467279916) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056415) (lf 1130500274633703462) (lf 2056415) (lf 2056415)) (lf 3473695)) (node (node (lf 10551960982613777399830) (lf 139654084452478) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 9298122882434240004148) (lf 16980091061) (lf 16980091061)) (node (lf 958565) (lf 1130537661385048152) (lf 958565) (lf 958565)) (lf 3391829)) (node (node (lf 15772000427) (lf 16106815504) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 1135039061183922252) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007367613317292) (lf 7969885230639977381902) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 105557613084688))) (node (node (node (lf 109960357789828) (lf 864785697394393132) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308936883) (lf 7896107270340352737310) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038389123694614) (lf 738675560972320788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089087)) (node (node (lf 3691175955) (lf 1135014321366990912) (lf 3691175955) (lf 3691175955)) (node (lf 12416639157) (lf 7379562416274619760686) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 1130504673351368752) (lf 8389369933) (lf 8389369933)) (lf 3506477)) (node (node (lf 1368227) (lf 1144001175226662928) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 9298122883533751631926) (lf 12953575583) (lf 12953575583)) (node (lf 974951) (lf 6493929528659879837704) (lf 974951) (lf 974951)) (lf 3440993)) (node (node (lf 97318390292621) (lf 918828887084204060) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490495625) (lf 1144052859924365436) (lf 13490495625) (lf 13490495625)) (node (lf 16175194349) (lf 7969786154746709934100) (lf 16175194349) (lf 16175194349)) (lf 16107724816))))))
set_option maxRecDepth 524288 in
private def p23445 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1752377c5810dde3b2479346d58daa0c743c28722879316041d083c90b411be639386f88ddf05ec1d086ef0e8206a47a983ca9f3700dc7754f9980be01fa77ec17b04463bf277ac5811de93e5e2c785a90ab13e560188ee71d1a3cc27c9cf091f133bec2cf475f8f6e1d7a798c39f0ac23cc2367c6cf0725182e1d08f8881bf182c27680df08c13e460bd822b034d0ed61cf83b49f1f05ec0d44f6982f6160c7b442378b5a08da7a3c17b1eba08ac7a34f8d818a01ea0dac06d02fe0b940da4f8b8b023c0a7c4c47707953cde0bd8f369f0f160c7a44f858ac215f42ce4f83819601ea7a5cf4b0ebd3e062af8f269e77160479d43c98f161ecc3a083c89e373a3479346b18d623c6c2ce4f639e361ac2769c5fb1da512362468f62887b10f42764f7f875201bc24783d69efb019403f47b5871e05b23cdc7b50f351ade3d986b68b7f07bc2b284130b7d3dee2f187a78df21c9c3d34f7982c6046a38dc7bf0e360c727bbc66f15953d260bd8f489eeb0b247a64f738c820bb27b8c03700fd3d9602e8f649edf190424b43bf874e0efa7b6c4e309ba1242383c7070ddd3dae01a807e9ed30b240d44f6789c612427b2c5891e863c260bd8f088b7f16942df4f439e861d127b1c48909d93d860b1811c9ebf16142f14f5d8b0a3c0a77acef50df108de11b8201010e078a7adc0531e053d6631885588f13014c2c4453b8f6a1e2429d4f5782f60144784c58b1e113d561cf802907693d4e23982c7023d3d4635f86da9e9f00a479a4f4d82f616340d44f4b8f6e1df42964f498442069a7a3c7451e86069a7a2c03d1dc916261d0858908ea0f2a162c2c9058a1e563ca86f8840f001400880f483ff081c0ff833c9e871de437b4f418aba167a79fcf390b3d3cf62cf8f3b9e063ce6777878a9e6f088c0d34f35873e15a423283b49deb1c9c3a38f0289330ea41fa8ef4892f125c26d84989e6718242b985589e63119c1da4f0f807a3c3a797c2d105891e5639387950b351abe3bc86ae85df165403283d685db0bb419482ee9dd305e477442c582f60b12796c11f001201fa3d6c17b059606a477d85a08d731eb435c4f2b8012001408c4f29800a046a162c58300b206a2160c2c506420b02750c5230bd21a12343c38b1d41048626b84d1070e1a2208ec121002204722efc63b0d0d176e2ef853f0bb51a2e193831f0d151ee63dc86fd8f521bf2793c5810b3d08c60ec82309e4b15dc0d04f23810a0272790c38305cd3c7e29e853f0bf93c7604a8a489e371c9c3ca418782f200ac0f881869e33036407c4f17810a030a78ac08501413c4e0bf81b58b2e06d238bc7b10e2d3c461d3857707813c3e042809e9e1b053c04f47ab8f6a1eaa785c18103ba008277cc0531df13c2616581a89e0f004c2ac4f058b1a3c0e1d083c89e0305fc2c985589dff39dc354448181be120423046e780f61b9c3da86aa8f1f1e3c385c7ad0e153bf62ce81a71df739dc3c547078f661c1a77cc3a107923bde03d87410f661aa2650cd2d052632823b0c7b10ec13bd601d83be8c1f1564334860f09d93bce00186e50f661a621d9c39f07653bc61d083c69ddf1ecc3a04eed82f2061a775c06100fd182e334860b09d93ba61498563005e0622773c56107ce167a772c0d901e9029e293838d0d15028e0518007014d3b8e333851f0c8e1a22770c14506e2040c0af467b8702199c3188688897f199c1c085190d12163c1ad85050cf616a407d441d8a323b7a20cc419097e107276fc66707021a2a76ec47d1db71a8c36e4bab97562fec3488bf89db3141c33d4ed7881a19ac29185ef0d160cac2d840fb8cca19e433d86090ada156207bc0f7001203ea76ac04507751a7622f843509251a6e001869d0d351b263d886c89da70e2c3464ed18ac6061a75cc3a91d711a1e1c386869d9f15f42d04ecd84fa0ba2765c1630186005c08d4ec98f661e2a763c0d9023d1a36333868c9d8b0e9c0be804700413b0e2a5853d0782110c1df44258ade10941dc47a19d82167a245c7b30f4110c62158431091613b2639cc7518e613b2760cebb0f193afe2bb804707791cf63bc873c9d7b058c08c801701853aee3da86e69d7312141fb83d681b7036c19e46ed81b2010c15c80f88d431a843764089829e022275bc093012a280a75ac68f15c53ac621a8eb09d67199c3454eb188660922757c667036a164c2cb868c9d5b05fc0da4eab86ae0e72754c0d902313a9e0ed825f04913a9606082489d4703040ed82489d43199c29185fb0d153a7e0bf859903691ce639c86b58f5a1ad23cec7ad0f393a760b58a889d373a6c5fc85cd15bd3a6e2e485d315b93a66332867a8e6f1ed439b4e978ef61d963df87648ed71afc3be46fb8f6e1bea3b4c7850ed51a8e35187689d2b09941ce4e938e7a1de43754e8986b23a22748c70f0f621b42747c30d0cb11a1e33386869d1b1cdc3da878c9d1706040c1833c9d13076c10a4e879396095c55e4e858646091273dc3671cf51b3e39586bf8f6e1b3a352c6a50d7d3a0e1d583ad09d91fa63f487e500413a0622d847c9cff076c1ae833c9cfb050c28181548d4f1a9c3b2847c95eb0da41b38af49cf709dc16b4e798dca39de3d986ee8e0b1ea438247018f7e1c0273ac7290db31efc36c46e18f0a1b823dec7bf0f7939ce35286d49ce3050c048815701a239be36787b70d75) (q (ReplayFast.packedGroup 6 0x30ca442c325066e08546298c3d18aa2214827cc5518a615741928337042a30f40a6832d029e30e4122822310f607b461b817d1d8a008462483a9189601741ee87be90f705340a7887b10f20082442c57d0aba05340a7817f00420e9c1d48c4918960f742ce878b1dde3d6c442904d83da30da7adc14f029a3b14624857d02fe412c01083a918960f740dd8f5b1805412e01c8043180630cc09881b91881412621a8c4a910b0ea462583dd08962212823c09702ad411638b872ca08713dc804504182220454010503f8366073a3c3c2b920711b062e385c10ab10c4627b903c83f71b043c341f583f60c440fa503d869e02440ab42a383da0a8a81dc45b094611c2819c34304a240ca2a7c54f0c5140e62ba81a0a06f1854238424b8c72147c344424784960cac12350358c723a82769c6391da540ce0ec81f6a06306b4176502d8bd640b2817c519205b0e2c759502b849206f412650298a0a3a62813c61b053d40967bf8ebd05d102262078088a047079c14e50218c761a2280fc6990e2a0b4a80ec1a30399406e2dc84ff0ce1406603a81d0a02f189433c500b86c2402a80ac27d057d404e1b085050cf140460d182d4a01f1c5c36e500b8a0a402a806c6d70ec5402e2e58e98a01303ac0aa500785860cc4108500586560842801c5b914c1400613b871a9fff0a440fc4ffb9ff6105a7fecd8702713fee3ab86d29b0f1afc3634d83835a090a6becffb1b06017402d8d7c9b073fec6c380591b053fee027805100a6387a7fcc56b1fad090603482409fef1464344456988d615a27fac57707fa1e5a306c60d05093fce29186889fe301041dd4fe781923f9a2d7c5af03c53fbe1c386889f1b00940268f8c9fdb12141f98ebc877f15dc02383be8d631ac403d4feb84563d0a7f4c3f10f2f01043cb4fe780523be221ec41b0eae1c8221dc43b08793cde2c38f369fcb15ac1d94fdd8b0e00940628fdc9fc70f7c7814fe184fa0baa7efc21b01853f76115807b1dfe069a7edc7451e053f6629481769faf00ac0f58eec9fab00c414981889fa701641648f8e9fa301742c1856107ba3cf27e7c7610e453d2601983dd03123b04793478f84b61e3c29a4efb9e923bec7734fcd88ce0ed22d1c3e10b453a4e1f38e929f9700e403f4fc98072084a749c56b1dda3a4c1da4fc78f421dd27e2c32b04293f0e77485630f413f0616481a89f7f1c5416b424184823ef62c98eac9f770e14175460b80b6182a7dcc61f0ab13ede1bd839c9f6b1bf43594fb3802e027a7d8c2250bc53ebe29281688e731594040802d03de026c39c83b29f5b14a40b841ab820606aa7d5c52902dd3ea628286749ed301647b44fa78e3e1b327d2c78b1f473bbc7824fa18b023c0c777878b1e653e7e16381a89f2b1cdc3c6853496d715840d445698ad20ed253bca7714fe040c5b54a77820e041453b4f93820e0f2a7c4c55f0b39168e2d18f049f0f14941c281688b473ce429a45a18f1614d62d185350b413e06293816899ab334c66a84ec9eeb000c39a4e8d9d1a3cca7a9cf330ac200c43c6873707693d1e02a8f869e87160c0d34f338ac21672796cf051e863d32788c65b0c12196277ec6490c12196a768cf050b1a0884765c7470df2069a764c5a51ef53af62cc83d69d5f16bc2fe40df9d06037a73dc0671e591eb62c187ac9ce30d3c73847c5807a3b223dfc5831df91ede2c18f928f6716147a347b1808e3c423d7c0671d791ea60338eca8f4705fc7574797874e3e223c2c3e11f011e0e0288f488ef30e9c799477780ba3dd23bac1791da112fe25f841c82ab050c0aa415d828a05720b0c14502c119c632f8670831705e40c5418982f206220abc14302ad05660a1815882a3050c0a841538286054a1dbc39f076d1dce17a8e7a82bf05140af41ab82f606aa1e5c3a10795069e0bd81a6834b05ec0d246838cc21a0a1e6c3a107991cce1f38f528dc71ccc37146d78e661b5a360c7330d81020e3c280828ee31e143c147598f0a1d62365c7850d951a7e3bc869e8e8b1de43a247578f521d5a3a7c7a90e9d1af63d486bc8e9b1ec43a6470f8f621c3a38ec7b70e391a663db869881af1edc06b47538f6e1d4a38fc7bf0e3d1c4e3df871286ab1e8c1aa476f8f461f12392c7a30f5d000e3d980028b4f1e5c2d344cf8eee133a391c773099d1c863ba84ce8e3f1dbc267471d8ee2133a1aac72506a90c76391831c8d871c7c18e46b38e420c7234cc71d0639035e36180d681071acc04140038d32000a34fc69f00053d7602b8f5c9e9b01747a642ef87520bba3c4c3e30f113c960be8f24830f159c0c34481875a1202750c6671d413c1602e8f048d1714643454ed98cca3b6276ac3a71da910961d384249d7301bc75c46138cd2184a0f1c18103c51a1633386848d13199c34441a182fa06821ddc3a707750f061d383c08b6319ac2d846798cca19e233bc6650ced19d6332867487af0ea41eb428583060a12230c3ad08c105a60a581688cfb199433e43bd874e0ef21dcc3a707713b4e2918ed29eff16547bf4237830208da771c3871dc5029e33380a69d3f01c474f4ebf874e3afa7c4c42107790f1e2c083a11e7e0f1a155c3e71f2906a62c1817b1f1206a210cc2ab0679084e109832304313e763498b669e630f9c7984f5380623cc2764c0f3002e02723a0c3fb0752120c17747278b52) (ReplayFast.packedGroup 6 0x3d7c60e479d89b213ac1d78429029600e46798c3708262b24226816e8f1f30a401c8cd88e0f159401181ed1dda1b9437486eb09161e7439e870718aa30a4209803713fe1fbc1db47078b4a178c2df858520911ab635680470076303a356cc190072334212ec4131309096619b832d0162091410d87cf0046097467982590ace3bb437286e909161c2c12d8337065a086c0658c551d6216942f185851895097619b832d01620914124821b0f9e05340a78ec504ba032c62a878f1d621694625858500a6178c78187450f490976021814f029a3b1410d80230296097438386ad0f1e07bc12d87090f3616fc6498125026232cc68b82dd1e551e3e62483df20911ab603d86a90d5a3bbc385825b03de3d6a383c21b18aa34fc0f783eb0f1d09760a7814d1d8a014c824825d086a353a12ec1ef04b61c243cd85bf086a34ca12cccf3186e3364065825b0e121e6c2df8cd1008a31fc0a6814b026204946668ca505ba0462058c7cf064a0cdc10a87d319e602c412c881304ba303c065884f0e0e3322427c7d304b209744098c0f01960c9419b82150f9e02c46798023109e3ab40118c0f0196075416e8ca5009e21ec03d83eb024a33440228c7e90f715f42ae84eb09c2136427386ad0d5e1c2c3c988190b3a316c1f2843519a9213e2bd859919a6014c2ae83e50d6109764098259064a0cdc10a87cf0fa602c4679814f0296061c374870b103209740618c0484bb204c1928337042a1f3c3e980b10b4a33cc2b381870dd21e7438585bd019609740658cf3064a0cdc10a84e1065a3acc3488990902709641928337042a1f3c3e980b119e6008c61b8c030ace3bb43728e77102630e40288f36902730dc2b380231dda3aec3c6857d0b3a0fac1f283ed1892312c62880451fda30cc0928c3484b30c9419b82150f9e1f4c0588cf3102630dc2b3802302963bb4374870b18c230c411287b504b1204e26c84eb0f9e00ec2148325066e08543e980b119e6053c0a58813030e1ba43ce870b0b7e20640618c6690330894063825a902700ec0a7814b19a2104c54c82250186316a058ccf319b2159c62a81870dd21bac35a873d016200ec0228c29193e05340a58131026604946938d5b198214cc08c830102e102c662a802309d613640a584291a7e104c54c89ff14ce0ecc1db80b1185200dc3f7c0ed193d02c627584e109b2139c06583df0136353c058843518e51f4e3e78325066e0854275814d09b2053c762804308521f4c69f8c55193e104c0f789ff032603ac55147d389b213ac0a7814d1d8a10a43e78325066e08540218039029e0534762802303261f4c0f787ef1832324c065881319ca1c1e111858700a2096c38381a69027053c0a68ec5037204c468b47ef83de104c2b285bf13fe2a8c3cf873d07660edc07883eb18111f4e2d2803918061f4c8258c388fa7088c2c380511ef6069a3e7c325066e0854275814d09b2053c3e7884f02fa061476287ef004210a43e9881303de31048274813875213642758429066e0cb46298d631a76352c409824519de088c45080971031204e2c2802d0376309406583df00a601ec7b18f328fa70c9419b8215109e053c0a6817d004213642758ec508523f7c40987d3064a0cdc10a84d909d6053c0a6884f1d8a10a40be80210fde06143e7832d1882091443d484f8f9e0c9419b8215029a0cb40a7884f1a1e33cc7ef8c5d048a05fc0109051110a22423e9c7d318a53176679887b90f63184275814d09c2053c62e817f00420ea42204cf399e641346294d0f909e1f3c1928337042a13ac0a6832d09b2053c21483a7004205fc1228c6118ba21ec679905718a533ce0f581ef19ad317662e8225044233ca62ec4eb09c213642738c5d044631ca630c14f0296030a427c7cf064a0cdc10a84eb029a0cb426c814f0296343461e8d0f19963f1c0f88429074e00840bf824519ba21ec11580c318c11f3e1928337042a13ac0a684d9029e3b446868c3d0fde332c0f88fc708520e9c010817f19ba10cc0c38d050dca163402e8e77034e052c427843918c202bc3e74fc7999607c40a6814f1fbe104c68083a7004205fc2a283bd07fe073a3f7cc3d1a1a0c9419b821509d6053426c814f02fa3b1401084291a02104c444882f01221fba768c325066e0854275814d065a13640a78fc71fb610e4121905302fa3b1401084290752416461c8c311892312c02a83dd1da141660f7905910f5414e1968325066e08547e3843904863f6c275814d09b2053c82b81ef20a621ec01083a7085241667ef841319ca08846335057987230c461b822103da21ea829c325066e08547ed81ef20a6111c447505383de203c8298fde9dff3bfc03d4fdf829a053c443888900413f6e1928337042a05340a78fdb1fbe0082829c0930f9d3f7e629817d19ae07ac21c87cf018e31c27edc325066e08547e38cef0752352c02e858d074e34ec1ee8fdb00ba16340a7814b0dee3d1c0d38fdf18e13f1e275814d09b2053c0bf8021074e0ea42148fc718a634ec6a5802d20a6335c0dd8c25019641561f585811df1414e0f590529f8f136427583a708520ea462081ed0ace222482a8c49189600cc2c083dd1f8d4156015841303da0ea41d38d330ace16043ba8ebb0f1a166a620cc4103de414e444905190261f4e04987d29883053461b81b903763104601813101ea))) (q (ReplayFast.packedGroup 6 0x3a4010817f19de160c108800300a205e463884351a960f942b34179829e05341d380e9004205fc677821118a60cdc19680a9018a1fa41f28d4b0866358c126822b0fa903a61088c53029e05347628cd7007601146128c9d0d42352c21a8c7101d20fb405940e9809a0314040802b02f23e343f380e88d430844629802b02f2000c1d0858107ca014c2b38c71010203147c680e992d6271435580e90d35159e0a7814b0186086c11c8f031d9633ba108c14b0f7e34ec2b086a11a9610cc6b18567004600d401e8c25193a0fac37283b31e6210446ab80a3042214cc22b826f02e51b962be87bf1d1a34ea2b3c6a11a9610cc6b1857d07521efc69d8561029a053c04e87a1004210d40f28cef02fa31c466b8055045600cc2b346a18f7e34ec2b0814f0e6a1f3c37284110fa602740f2820319ae00cc7f2873f0d423bb23e9c14b006a00f46128c9d02661e763ce8d568dcb16043df8d3b0ac2053c04f80a3004600d401f81e5184a335c0298eed0f4a1b923dfc0410f7d1f3e1f283dd184a34ec01a87bf88423c3239ac211084234ec1ee8211084234ec20887351ed6309239ac5610b0200a439a83b284230cdc192814f013e028c01f82108e6b014c39a87a59dde3f8a3d0c14d029e05fc03880208dcf15ac01986e71dd9159e2b38eec8f330e6c385478780a201ea35bc14d029e1ada39ec51302c11ce639583928e17052c0b6470986120e72383c325065a052c0b686eb861a0e72046c56f00760ffc04646e9938625ac04b89828d6f05f401c80208d6b187c30946ad8c3e19e233ec325065a0e722f1c999137a1676128898c8acf39e40d343b7876e0f8c1ef8d36876f34cc1f48d4685bb010c3c342b380a63bdc3c4418b88660acc1f583e503150ace60e83dd1831096e02e87be831710cc699418780a60f2a072c14d008603d2063c57f0b3d02c60a680f4813315bc1fe808d883e0ef203bc5470bb9000e1928337042a1f3c0018d0d187a01dc6808099008e0114643803b0046332c0c386eb0d5e07c40bc8c1307fa031c0588d050742014c1f2807b13fa0394046869e81633ae405840c7982605340a58125207e046465440b1824a32a204cc045190e00ec0588c1280ef000c61e8d0d0f9e1594209807703e2332c01c80431826321c04c80b18266342204cc0391826008c1f583b30e6a39dc04c409b969a03ac52240998086321c01c8c13029a052c0928131195233f4795811b03720b1c2428cdd1e9a341203bc4d909d60ebc2148003187a343420987cf064a0cdc10a80770072010c6098c87013204c467e40998132321c15887391545026664387071a2101de26c84eb075e10a40018c3d1a1a104c2b287cf064a0cdc10a80770092075407b82b30cfa3ddc6884077999627fc0118037190e03ac0c586eb0e7a02641db40038f9e008c1928337042a13ac26c800318a6026c2148d3b00ee309401c803719e6335c64e80b1018e10046ab84671d25031e6a583dd130627f40498ab8816310cc00187cf00ee309401c8cd719e6026c69d8c531ac63fe4374870b103202c2059c79f1aad01de00187cf013634ec6298023019601dc82a84351a9501de00187cf013634ec0118c5300ee335c02183eb193a032c6388f8d02661aa43578d571cee1e4c7a38cef1f0a358c05984331df2352a059c57f0b02359c6a5848307ee3af203bc0cb1ff21bac35780771a96014c1ef807a80ef3fe437586af0dca1adc03b8f8d016310d46384077819601dc21984351ac631c404082250165026e0118047007601146798cd7184a32740998d57024a32f43ba86e51cee05340a581311e56046c69182c7090a0b746a58f4d19dd01f60998d5680071f3c1928337042a02c412d879f013601f426c803b006e13ac214870903de000c2098ac3013232643cc84331929026607689fe800700ec01b80230d5a324c2b3817903de10cc6998fd707421b9437486b50872319c04080c700ae02644c380e90005026e3cf87cf0162096c3848c210866307404d84130d5a159c0c38ebb0f1a16041f0859c8137096c05887cf064a0cdc10a87090f3e178c2198c1d184207bc01187990d5a061c37486b50f4a0204063809a8f3313ac26c83af07b610a455c45e38f9e02c412d870909d613643cc83af082610a42f1479987b21ab460c856707e230742c087a1030d178e1ec87cf0162096c1928337042a1c240f78439180a031c2f189ff183201143cc8c088f4b10e4602479f82961e76299816e8f3303b456147098046300c01d8039189233cc61b85650eea3aec3c6843318961ac61ee8f2684b702c412d86b10866312a358c25b01621f3c01184391862032412e425b81621f3c0118325066e0854065825b04bb014c2ae83e50b021ac212dc0230866032c0f787990de21c2412d821b04ba011464a843918d63d1c67481250262164c7568cb705ba346a12ec4eb09b210a412e8d328f331574275814d09c21364273814f0e6e3aec0c38cd51d8a34cc20983eb07651e3e3488ae48e7303ac4ff470788d62b0a2f1c4130e7109663cf873d076502c605887cf0046096438386ad03da159c77686e50916178c614803b1a7d178e10d8337065a16942f185850f1e00ec7588d328f1f0cdc1968eb118391c1e1928337042a086c196824909d613641d784290e0e1e3c2d2879d180616fc3cc8eb10916) (q (ReplayFast.packedGroup 6 0x1a0a633c627032a0b02630c5cd04251a3674180fa8483061415e406980d2090434641738bd605ca2e4c5c91db131761a2833698ab0ec420c4c5381fa0baa604c5fb1811314619482ba989719ac0ef833c83370d740cd862705792b0e2898ac2989318ec7f94c418336189c16046a581a21a9437f4c2998522ab23d1c0bf0f4530f613a871a84530c6c11482d482c30dd40b04985815e0dd44c24c39812222448198c378dfa1b4a614c891144d309629185e91d65304e38086cc848703f412147a381720082034c1b50f4601a416d424184821e8c0368168981f0cc419182bc84ff09fc30947318d961cc24a6c94d12a21562604c38b180b03047534c03881a16c2322c35d1cfe3a2c13f85588c8719143214bcd820e11f2561c0af02c12ae652883371799085e10b82c295330cf474581df0ab1299e73a8392945f005c08f49fd815203f47d749c780be0b6a346c527071a1a322fbc5f70ab1190e32185589387174c0ba48858b7222124d5ce791f1d2616288816093070e1419e4967821a14440af48a186ba063413690069123140c81e42178662085a31ac6350c7e1562442c09503ed21ee03a80d290f309f47dd484f831a075240cc30b0cb5204e2c18efa8d530df435442d987ba0b623f7c5831e810ace1f182b28ad715ac7a447e987ba3e82350c50b0d411f8e2af80c68b3b09542ce47d5869640223e9c0671ef1198e0288fea8b4f198c2d340d7828e035a041c14901051e861a787a08c6f0d7c31b44e786a6139a23bc52308ed00ce0198fe48ad30fa47a74031806215a23e7c35120351ba629286e8842315cc10847bf86b640a2038c0711d791ece0238f248f4b0e0476f8f970d111e8628090468f3f140436790468f3b13ec076835302a91e660d68f208f0714647f7473f8686095c1c9473589fa40f219bc501066d1ba61c480c102d117ae2f580a68dcb045c7c346b79dba057a355c511020a057a354c2691d0a0e72350c49f1d010e0e1c18d828c8f149c1c686888c6f189433b45d38bd2029a273c50302ad11de2fa86370d09119e51780931715107e31c868487ff0e041c6816c87ef174c76c43b58bde156219bc09302ad0c9631b8f5885b70e347c042d98b02158479380290f1a1e2c39b8eef076a128c0c3424385b60c5416c423980a23d0a108c045078106c60308ec6835715bc20f83b88247019c09140e59e663d4c3c68ebb01c906661758e9e82f301743d9414f802a3c1a084c56b1fa903a607780ed12cd039e075815081cb03bc0c440c58ac20eca059c3f10163107c75f407d8c8e0bc2035c1291a3d000e0358003184a0fe46a580b11a7602cc66b856b07b23c6c0358003184a10046ab80b11a7602cc66b856b00660f640a68fcd193a00dc07a400382961e740358075000602c424e8402800701ac0a583f71aae01f464e812d026e32f4691816d00de3d141cd800280fb01f403540b380d602cc01c8043184a32740628d4b00fb0fdc03e40c5816600e461280b11a76014c2c080c50f4a1aa2062c06b018a02cc01c8c2500a6008c1ec807a818b02cc01c8c25000a00fc0018c53016234ec062823918e102ce072806b016630942008d57016234ec1fc8d4b0b020aac64e40b382fa01ac0a6814f0166352c1d483f70042355c037812d197902ce035807501620f0c3cf8402816302cc64e8045016202ce03583ff184a0ff403e406b80d6039c0598cbd00c201bc61283e51a9502ce03580e7016601943cf8d4b07c2355a059cc2501ce001409280b181623272039c0ff0d3501ae073807300e2352c1d0806d197a01a463880e9184a01ac69d804b02961efc6298025018a3e3404089790fc61aac0d8869b021226aa039c0e9184a039c0398c7100ce32f409680b280e733bc0748c2500d634ec0738073197a01bc6a5858d0f7e314c01280c51df101ce0548cef01d2039c07e807301d230940358d3b01ce012c3df8c531fba10cc6b140e98296039c02584e109ce0662035c0e700d601c46a5858101ce01ac0388d4b00d231c407481791a1a018c7f38c2480d705e407480e703563094014806b1a1a33bc6128d4b042202ca035c1791a1a33bc0d58c2501d2039c19b832d00d631c412182210192264a108c04b0b1a04b465e806718e2032477f8782835733bc0bc8d0d01d2039c19b84e1065a139c02f806500c21e7c63882431a9632f46ab8493044211dc5834179829603a4073804b09c2139c0bc8c250333017c031806500c21e7c6388cef1a9632f46ab84930b1a11dc30589c714fe1d1c05786f9035505e63cf8d570f3204dc69140e981d20fac61240e981ce01941ee8d4a81cf03a469d80e707ce02ca073c21118a6000c0748d3b02f208e463880810ac200b41cf84d909d610a419b832508ce309406286e912d61f8c10b8043033232744cf80f101ce0ed40268f7488cf05e40748d3b09b213ac108842918a60cdc192879f006e00e46ab8c9d042e119c2b3ca3b1762025c55d4239829e052c11c417981d234ec1088003029e052c0bc8239886a030c6a582390b020f74677805d0acd05e60748d3b0422314c19b814d064a053c63886a107ba0fac6a58c25075210cc01086b7042e05e2350c21118a605340a787e9018a01fc612417998e205fc6778337065a358c126822b0faa2054048887881d305e461280e900fd05e60a7814d074e) (ReplayFast.packedGroup 6 0xc8c3cc816307051aa60568aa51402140c1bf8add04e20e741908ebd17d203ac3688ad50ec21aa430d8ace8d5340ec5674233861a1aa41198a0115ba02b45528aad04ee0d2c1388ebd05ee03ac368870f053e0a7430a818519961952119c6a9015a0d441198aed1432094c0ec88910da61bf44428b61088e2d42119c6a9061a08cc1a88af9144e30a412981d901221b4c37e81f703e62e042d9818504e23304302423386a21aa4186865f04ee352c504825303b20bdc52d836f06fe09c467d86c30d321acc38b87030dfa08cc2e98a5e84670dbc2928ecb0466061480e4d4b84ee1aa41868d4b05ee2ca4768c27119512b861a8865f02861b5444846a9861a1aa455680ad154a09dc500834b04ca3af417b80eb0d9a1b44389870f053e0a7430a818515ba17ac5708655039a0dcc31590108d530c34354837f04ca0e741918c871cfd1aa6343830d0d523b4452d46a9861a1aa476882f717013b461bf82651da20e72749c0911a022244368870f06a207d40f682a083eb2244368870f0da61af4048835103ea0a8443dc18510f607520fac29503e91aa6132830d06fe0e741918c87112239cc048814306a2197c05680eb1b7e2e045fd827706e63a4c0f3831c85471aa41a882a31a011aa618d83510cde3ffa16ac2d50d06068c2f086a899532244368870f0d920d440758e93053e061430a81d50cb601d46544edd83ae321a768c323190d33760758cdc9d9728040f984470b5d36fe6df87c51bf13aae75587729d8b03c48134ebd8a061f52755d04507253a961a584fd01e205524b3c37112cd3a4e1a68e93112107d604888910cde07d2749c0eb1d1b1b44387829c9d0b043428882d7201e057a699c2691a65352e0ec835111220dbc32f8d4a9d033a4414f4e7f815a2d82680c50306a634042734e7d8a26057a2fbc0190016027a2f8c5f10bed39d615f80430579361e00780050141360e00d800d0139359e289837902bd1cf61bc873c9ac71b5c3b64d1b8cde07e2677cf2b1dd508ee11d85de815b02b40bb495599de110c7bf411386ce0e4a056c0ad04ca0c2c08948f391e61a444aa408983c2022264ec5710bad044e64e8176821f044c0878020993b02b41ab8d32958f0d7c80b45af993a28040498ac6810f021c2d74cd78a0e3b642e18d3a993b024478e49c7938e01fa056c30b015930f622f84ec986f1b74612c6c902792fa61c28c9c95732b7c1298b2a93070e1c810494f857615d415f494b870a0ba23acc27d130509e60e681d500c63ab2056c177015a09e452d42418eb2106a056c17719ae09e44a7824106be02b433b86790b66141c4a58adc929f09e4594494b869e024412981d915721bfe61b81f684f309041af8278848309040bb460983460ba2120c2411cea296a265c2f9072509060bb8d8706ae02b466b8e751ace090413e82bd057e061407184cb15be353c1a786088997359c1a98e7d0da61bf456e809103b207ca120ccd71b0e39d46b38357015a252c0ec816f129e2e0c1b782410cc2131c26084cb17fa40f4366876506fe092c3238bf10c562fa45e6424181220d3c0a186ff01c6054436686d30e361bf413a824103e5253e0ec8091069e335c6b381430cbe224436686d30dfa07cc0c28b81057a0dbc61e494b99ae39d456e460983b2358c0a845b78a4205a213cc16f019b0dfc6c140ad82ee18940b780ad019a052c1ab837f0cce3a2c053864712a2163c30485ef0c4e15620c4c075027503360b7837f184a02b673a8a5b1cea2fe40b7837f1b0e39d473f8091069e07640a18cd71ace0d5c30a82870cbe140c44886cd0da61b4438086fd0ec207dc0f9894f12962fec5f38d1b0b6e06141bb903b0e362fbc13a82bb015a08b406681a3203102b629080a9015a02ac0b481171dca2e0401182791de6062273fccd715b91ee61a887cf0f72221273ac27102de0dfc7554d8782de0dfc1ab8b291b0709c41ce4b8586de0ddc5c24ab9869e1cd455c4d6784a62b726b1cc3703e5340636b8d009ab70e041ce4d57870230926a7cadf012229726a5c1430da907d636986fd03e91ade28886b68283361c0a04d3f89fa34fa6a3c4fd068a34fe07681549a77199432380a70a4e163c3464d3386fa0e72684cd090739349e802839c9a4703b481d4d1f86fa09841ce4d1b94b603b45f34d1786fe0e72321c5231d661a242f786429a23024c0a94d0f86a60cda686c3531cf9335e0bb8cd71a130dfc0b7427f88ba18cc310827e9a0b165c32c4cd78616335a4e3c061138d34063dd867099af335c0bb4cfd8f463eba66bccd706ba0e72679c4d109aa1102677c40b088133a607a82ba99cb001c06140cd89ce39bc06643b58a4611dc1da8eb299bb0d4c7fe8e7c854f0a9c19e4cd98e261b32669c27d19a5335e135817699ab018408f4cd38c760ba2668c3d90b3d332e0ea81cd00c63c4a660c1d5039a018c7de4cbd871e05da5f4c4a317d132de38986c4996718ec3234c5398a604ea654c49d0281327e257814084c7098c0ed8c878712321a121c4a31d0108ce119831b045a08bc0548681048605a2119c2d305aa03f43408169015208ca64ec641022e0baa64ac10305ad324e2898ee080d3149c1c68068990f17b47524c7f8b9618da638c6cf02a11bfe04881430dfe07cc0c282bb04ea1c6c5f486cd0e691bfe37f8e730e6a2fa2635c62b0bc2)))) (q (q (ReplayFast.packedGroup 6 0x30161c48c0499830d8466040bb8696410a044c0bb01111bbe02e86ee8f3f0d3c3cf4f4380de4092798c4851e392bf61b6836906ce2bf20abc34f02ad3cae2ca86489e4b0dac3554161815e0582790c51d0925138e26d84e29e3b01bc1eb4f1b8b321562786c4b11581085e10b83ba9e0f3bdc6cccd991b2d3bfe6c683dd1b1d3bf629e83d69df73d9c2204ef980f204fa3acc14b0eb139c627b8e709b330f746cc4ef787ca0fac7314ef39d7e0ee476a8573058101160c9804505813b4627b84f309e2291210bc047042d3b2e0da84909d8b05f40bf81d09d5715142a985dc80ef14f403b4e93800e00140614a9986ba2a62748c6bf0f4115be2b783b89d1b00dc161421786ba0104022821693f7024c4fd425d804a032c12e4e8589ea13cc2788bd09d033b542bc4e53889601fa271c4e3088138a66c58d91026237fa6fcce291b2204946ff4d8b9ca6362c0998df888f3142c23c4a2f801e28ba73fcea51b0f3d444b342d386ea051416945cf88ee148c2e785c31dad173e35485cf063e1a220fcc14301e207e475241238296048c0b44d4f81e23a347524d4b8db23b82169c6d90e261c6c0ae822705a534ee06689e88a9f15b42a785d497030dc45c04d1b87023fca0a7cad5029e156268bc559001a0682672c05f19ca01fa67dc5750c51335e2b881a082472bb419e40118022048a633c30b18cd32a61c68cb30496047a576c2e31951005e1b38aec8023005c00880c2829f053c00d80c29983174431186769953037464ac61105090a2e13b83711d0908ce2b6862882b3050c119828b02b12b0e1bb8ac298d709d430a87ce851303ac1444c538c82046a624c35b0601310e13b87ce98530d0414f4c2585021e625fdc1170dd11176319845d09212fe66c883e11b1d2fbe6c38f6a97cf0874169460f8b2a183a06fc33901bd2e16077903a97031b7438b8b2c96a307641a48698965b09dc17b8c9496530d343384b218a7a15c413c4799860a1e6258cc2f7053d2c4625a8e8e8c131b6c36f86990e0a09d4304822c8d5b0d843564a6785ea299a584c36106792bb617a8eaa95c3089c38d47cf86961f3c7524ad58032004c0614acf871a199c0a58e8b159e3a6216bc2f705ad2b3e2e28d3a94bf0d641358a5e8e230dbc80044c18696050c38687110e3639cc26087d4957303ac1a58143154a0a74260828e955b3a443ea4aa5869603ac74687d494bf0e043754a5b86963a947488ec494a30fe403f4a499dfa1962513c3590e0508a61148682819b03340b743f786c20fda066c0cd02ed28260be817f0399254621c8fae90f7190432c47cf81e23a023e2c35904d60c023dcc035013d0336066826b06fe0d6437545cf864a0a4628385ce83cf073414881d2819b05dc0f380cd0e7b0d6c381c37d04ca1baa361c35b0cf1173e2e786b38c4619d2354c5071db219e42e185cf1f710c061bd8301073916be0d982ec819b05bc0668176863702a4372428b85260a2c7da81f284670d2411940cd819a174c56e80cd0ba602b45b0830d1652079c0668a5b03b20d241bf835b073a093c0a586651d16335c2d7852701d60544369867b0dfa07dc2d986770c4625441da40cd83ce0d6c1bf80cd15ba039e13886ea819b0c340f3835b019a039a147c70f0d85039e52d81e7051e0c6c073830d06b6345a18dcb8515f20dcc59640e79cfe0e6c07343158daa0542073c091069e02b40738af904ee0d6c17b80eb02a21b44387829f0c2a19e4283831481cf093c0738bfa851f079c1ad837f06020e741478bfb06ee2ca2147c24f015a2d845fd83011652039e3308091069e050c05681d901ce0d6c36686d30e361bf443d81f703e616cc1478ed9062b028c07b8da885470de4289826506fa06b418082a30dc21f0c1ce832106460ba4635824485470c0413283790a261cf40af80a901fa0a861c183310f310a361c38c4883cf079c0b7423f984a1b420f3c1e702ed08f611e827283eb0d9c39f4087847e021a0f3c1f503cd07e636686d10e361c3c81141e794ba353c0fc8b83015a2d8c13b830d0696050c56f8bf904e20a3417b80eb165605446df85eb0d9a1b445fe870f0cc20dcc14e81e70e350a361b78adf03b22d8c13b834b02860bdc07581510d9a1c6c62187c5191d07e652e8d4f19662ff4330830d015a2d8c1a5814315be07e45958ab903b20ddc5fc827101d636fc0a882338d9a1b4c38d86fd10f507d611986a9061a07e40fa8a09051a296a148c03920710a360568a19051a186c528428d83b2094c3dc844714910a260778a5083f30dfc35941f584661aa444886d30dfa1af40488351061a02b414882710e062bb407581f503f20c5c18a8ca911221b4c37e809106a23a4c14a8d1a83f309c41a8809111221b4c35e86fd0e0603ac6598b2d06fe0e741908be916421b4438786cd0286197c15181f90e36079c150861b163107e6075850f11221b5c3dd86d10d921b4c37e86cd0f7a02441a8831b05120a340fc87cf0b662c4430284510bc22c243418079095218ac62942a381d62244368870f0da61bf404882a31da107d644886d30dfa02441a88dbf03ea21ee18d828903e51c0e12981d910f607ca148c2330d52224436887610da61bf4048850319660d441868e7f1652094c0ec81f317f60ddc570827505220a3c5f48bef20762f9a354c30d0d511ace132839d0642) (q (ReplayFast.packedGroup 6 0x15742d082cb1eae1bd439286810c5d16866738ceb016633c225cc78b1cee3d5c25c44a587960f441fa84a50256180466144a587d212942ae812b197d12962bf859b0f1639dc2d08f57094a33d22d0c4b900a21eda252c3e5086633aa1f4c66b0cca0fa21fdcd491a7235742c88fb887eb00046088c0d1e5e39dc3c580590b0600043d6859b07b215841fd43e9840a32721e5c335065e0b9c00086690cce0f2c1f48c11181a30bc2c18f690b2a39dc7dc86490f16306c2418ee718450fa625c83e90b2a0fd21f4c051075219ac334866702fa3ee42ac855b0aea0fa42d08649090612922d0cfc1198d12962c180511f82167c65a8cc519761e3439b856887d319a433383ed07d6351469c84830c910f2e19a832f05ce00041f48fb9079612941f283eb1a69129600084a5183d0f2e6be83cb0b42304460d82c916d5168609583cb8cd2199c6638cb9196a3ed4324847307963ce435843e980020fa460884b98256329a1f4c00107d2163c61783f58256331a1f4c0011afa0fa41648c0d19720f9479d83f4894b0f64000849987ba0fee1df8c1a87d30fa41fd44938aba166a1fdc001197204ac60f43e98af63e3c73b878b00020fd429a812b0d620f842cd8c1b07d215740238099184d0fd66068cc307ca3b3a1f4c3e518450f4600081d2844b08946118d4907be34e2112c22518360f8c69a422587b60fa460f40018cd613a419d84df09ae05f40dd81c5038e00041fa83d109320fec1d485950c1e3ee42b88433086a08946328cff19c6348468c8055102508961128ced1a1632ec6ae8d590b063da41118ec8844b0f9c65a8ce71a0634f46a080590b4a10d41128c6887f7126419a832f05ce0f6401c83390cd2137c33384e51f6a124c1fd86490aee0ef42c782450b4212e46838ceb197235446a482c904462bec57b8453094a2be225cc3e119da31d425c855d0f29168669083e11a3912661ec8741077e126225cc05d0eee32ac79b8cc289333ed424c83dd196a339c68c8f691cee1e2c325849b9a86166a24ccfb50b410f461fa800109be13941e8849b097212622d0cd1d19d632e469a8f690ac21e5225cc3d90a6612e224cc3d9077e0fea1fac03907ea00021fdc3fb07ba0f8469c43fb9a920f9c69a43f587b23baa1e8c06500020f647e540018b423bbc73b81c7038a06ec19783350932000417383d10b063d1c1fa83fb00b23f4c79b8c651a523484305843f1a390fee33484df0cce13946588c5907f6331c21a8cb9092601743248f370b1e330a1fdccbb05963d9437643f59e8e160c1fa8cb118b20fec66382cb1e9a1bb60d28cb9044610fc66143fb8e823c1465c43f58b063f4c7978d310e823c1468e43d1837600042d08eef194e0f447da8ceb00b63c0a1e8c0010376329c0e38ce300720f4403283fa87a304bc6764001837614d43c68737000215ec2c186ed1f6900060dd81c5038e168424c8e770cd2199c00083d11e8e069c7c7821b058e0fd43d48c738b2a123c32447a99dde39dc79b8f8f058e069c10d8f4709d219a426f84d70cce13943d486490b1e1ebc63947a988e60f2c3d78c6c87eb0b1c0e383f50e671ebc63243f58b4239dc78487af18f10f4600081bb0b423bbc1e88f0319d50f460dd81c70a6a1e3439b8039065e0cd47dd82e90dda0f44642873319ce0fd4775473380c20aac67683fb87f601fa1e8c06103620f4403f46ed83760ea401c866b0cd205f47dc855919ce15d40ca8cf700623c646424001837607140e385a1093214d43c687371cee19ac27486690676137c26b866702fa000468a86ed075216543a0848f0c1e3ee43248575058e1ccc6768ce71e6a33da399cf47034a086c3d48c6f18d23cd463b46ed9a2a00040dd81c5038e168424c85350f1a1cdc73b8e7b00ba3ef43768733044610e46a84733834a0b1c3d746ed867219a41978667043609140d2858f058e3ee43248d35090e35243998f35192e1bb46a94e7b837607142d08eef06720cbc73d824519d6015c21c8c5e9cf733ac02b8c5f1f8e1ea268ac1bb038a071c2d084991dde39dc73d8d151f7a33ac02b8c5e9f7b3d1c02e8c6c9a2b3ef468a821b1f9a01740d282cb1aa93f3619a832f05d233ac0b1811d1f8f11cc7784d15866a0cbc68a4fbd9a3a01746714e7b80720fe47754d1585d21eba24cce77065e0cd466f8cff0b063da465585350f1a1cdc7de82e91a2a0b2c7848f4d00aa341c631849907f6121473d44999a163f1c681857709313f1e000803905563cd46448d1305723c627dece7719fe3da46558eef1e0a341c7ddc3f91efd3ee6335866902fa0e9c2bb85589e833d047c48d649f6b16042c18cea98eb02346ac425b9f6a31b462f825b18e93ed67778e771e8e33d47ae8cea9a8715842af8d429f431d6c36b87a09f2f0c246994f8793de16e44ea46b18ac21ac27c1c5830b3d3e061b5834104ee0e4c16987289ef703b411f8d3e9ef30d7c28290168f4f0e04344401182c60042112c2250b0e069c3d38fb08b7f00947c14259882600b412c85be9eef1a445e44f758d222d9a3b9c1070ee5367e3478bec9a4f0d646934d9b9b3619bc6cf4f6782a63d8e3b5852c979b116c296877b0eca2f327afc35b0ced3d466868f5102bd3d6e3ea8f510d553d661ad85c89ea713dc278896c9e9f12cc0b74f4987d60f9472a4cd385fe334a688c5011a21) (ReplayFast.packedGroup 6 0x337c0008c1100a233b41f280531f720acc03d8cf90d5e163c3c98ecf19e901462bb83fd0f2e02c461d825d19e1011e03b81c3000201441858083183e019c60d807307c2011c611407380a20004039878b01063e8c60f406780a2000403b81c3182a01cc3c58e771e8e301c0418c1f00ba3cdc61580ab0b1e30bc7978c0d00ce3bbc3c687370ac20f742c486ef184603643288c0b011e30b2055c0011f721fa460d408380a2000403b81c3182a01cc3c58e771e8e301c21f80010b06014403b81c3182a01cc3c58e771e8e301c04182c70cd2199c6158f3700b230340558c73185d02ae03b80ab0c56081432940ab80a2000403b81c3182a01cc3c58e771e8e301c2c18083058e193c6178f2f181a12147b0408f87ba00c2041c1a51e9a088c1e48c1e80e714d402880010352306c2c183d90b3615740588c2680a301cc04183e500a23bd2041c0731cee1e2c03b808f040a020a04cc56107d63d52047c099034e023a04cc583013233440584099877e0f641f887ef1a99020e2c1849a80e7014403b81c300e60fb41f583e501060c2c04c80471a05026679b80471a6a10cc6a040478f66011c19c83270131023e2ae855f1aca02cc6a940839a163cdc1fd407380ee08140288077038605240478f371e8e160c7c782c70472086c055808300e635a463b843f1aa61ebc29b8cc48107014403b81c30292023c3c58f371e8e3504634843f1f4634d2039c05100ee070c0a4808f01561e4c35785bf0f1a1cdc3cd87911a8608e410e8f470b063e3c1b7817b05e619741cf8029018a3d54018846908c63cd43c3814704aa094c041853b04f6181c30b86190b7a01cc204869b01fe035c7df407380e6106c18e875b06aa1b5c0a9408380ee070c0a4808f01561e4c35780290f1a1cdc0288d431eaa11a406285bf0f5608e410e8f370a7203542da861d030a08e403b81c30292023c10e82f30b0601447c7836f0f261abc014878704ee2ae412a8665061a28da039c6cb010601cc09e40d5880e09042d340ab9a863e0a047c58300a208e40bd8d030ac20814689859f00520e7c3c687930e6e1abc062803100f610446448043055e03e406a869b0156023c6318f0f187d08163348665056233ea0d3c5770cd21994158862882933ee40238ec281333fd404c821480ef069c102800100ee05246088c1b1fa2307c15c8055086a301a1e4c43f18550ae60008fd1183e160c334866703521e2c73b8f091f1e30bc1638c72835315842c1859a8293080c0d44147828e0524600817b0d3d080e1f2853507ca014c79d41a980ee00040e981a7040a05f40d48ce700a2160c1018f571cee1e2c24983df1a79080e69a86690cce3514101848f0b2a0f2c7bf41a987d63e5410281a705720f241f583d107e606a467b8031190906a61f585610cd2199c02881a9058e04c42c88c97090e3caa1e8c20500863b921e4c3eb0ac20cbc19a862b0afe0ba42cf878d0f161cdc73b8f5719d633dc0378569006233b464284851d8d0ae61f585610cd219942ba82b90afe167c3c58e771eae162a15cc5750cd613a4334833b09be135c332817d05720ea430784b88573355409b864b1a91080e33584e90676137c26b8d451a6a0ea43074077834e0f241e883e9057208142c880d9094a01dc101855f026e357a101c3e51f061e4c09b86af0dde3e340338c6e80ef00040e985a31f7219942ae855f18ae3594101842700ed168e0d383c907a20fa425283e51f4a3e0a2d0c13319090ae62bb86690cca18a415c8591826e04c464d458b8c520ae40988c84897318a415c83f38262328a1e8c3c9000230441e883e987fa0efa1e8c0010b46308a1e4c00107920f4460f43c98002074c1e483d11a9a0f7e30183e887a315dc1d3866b09d20cec26f84d702fa183c1ef86588793069c1e883c907bf0fcc1df43c99f72137c2bb817d074e135c33584e90676183c2ae857b07be0f24252c13719d90f7e09b8d6087a315740d38fb90af633ac1e48d5507a21e343cd83df07eb04dc6a443df9f72163c6a885a50c96354c33785bb08221ec21e8cfb90af6124a1e4c7951ead069e1028001065e0cd40be8c1719c601441e88d190792347425282e91f721644694857b00a2069c7dc857b01660fd21e4c001182e338c02883e507910f4667183d11a3a15840008c1707be16340288f3c87a3338c0be82050002305c02884a51a62162c19a832f05d20ea41f581d307a216446948f3300a2069e3c58e77034e198c10d873287a315842c58001182e0e7c028817b0cd619a4333817d0ab215c42ba8d251a5a0f44303878d0f1614ec73b85a5034e34a410d86010bf912961d4866b09d219a419d84df09ae199c7bf848f0b2a183c1e5c3d90c92156c7cf4205800219a41978667066a0b9c1e58c1719c632c42c182051a62129425c8d191e6614dc68e8595025a19242418d208a6f160c028878b1cee3bbc7c98f4c8973000460b84a500a219ac274833b09be135c0be83a70aee183c68e8f3b0002305c2528537097234b229bc5831f1112e6096864b1a4112961f583e51a3234742ca8fb8840b00041e58c1719c632c47978e770f16081425283d907d60efc68c44a58fc634b416e812519210f462b083eb0b3d08161e883cb19c632c47978e770f16160c10283f5892634921e5c3cb094a15fc1fa84b90a6a166c1f583e50a6e))) (q (ReplayFast.packedGroup 6 0x1cc1308082813314cc04c4083813214cc21b8073053a020c1ec805108ae01ec1d3850703163a0a041c91100e615442a585fd0132127422181c301420df4041835b05660bcc0b7895101fa24cc15786d10d7e1b243be813d0a5a03b4286884c855f24cc4908841055e1ffa159c54b0aa217f4158c37d1d290abe0768d10853b01cc332807a81430284039409980ce01cc130895f00ce01cc33f8693013223e213dc5070bad098600f80151f56149c1c68fd91dbe32a44a84131826237b212ec4f70415096e182903084b30d5c38442459a7e03b40a042419d221df211cc3611d310896256852d0ed634fa108c38d0495030e1d480150756006c29185e90882174c34380c2841714b43b580ba840b0dd47ad4203820e3dea0f7c0eb0279070e27b84f3105d06be628839c83530d842e58676834f3a948068470834b3c940828c3683330a3c14e41919b52369c6d2829503da19c20c3c381049505260818de6828f0bf47db40d986ae036207fc507158d036613e82fd057d035e1bd82e681ab0e1c66940c981da3d9a063c2611d11019e2248067089a2442062c68f11fd02ce3478802816339e47744067801a0f6400a807f00cd02ae1ee8e5680cf0e9c1d4808f00cd028647c869312bd02662a8854b01061cf42fe408f87da3bda033c3a9074e019c6cc40838aa2152c2a18555129a01ee4af868f12b1019e1f3806700e60e9c2588d9680e703343fc4067874e0ea4112807300f60f6c1f18c1900cd01ee1d383a9044a01ec60e806680f70e9c1d48225076e019a03bc42304160282039c3a707520894039806787560eb4033407387520e9c1db8c2080cf14c429784ec80a701346874051802a003403f404f86ae3e5a026c0931ff5011e368876108dd00fe29e85470bb100c67a48efe80531414361402797d61a445d140258c7a1242008ce970a5900060008025036e06e401380110b323ee401883d900e2166419c832f066a0fac1f38029184500c61ec80710b320ce4197833518360fb469c80299d623cc424181988023009c0088001183e0fb41f58d4907d234d2013c011004a06e40288077004e34740148575032e06546a9808f0a6a1e3439b80311e32325a014c04f00ee009400880270ac206dc68381b91a3a0144014807300a6019c01f8193010602646a88f850f1a1e4c39b86af018a01ec09584110096013465c804718da058c78b40998cd619a47808d071a3a0c9c197839d07221f82041cd4d0cd613a433484d7189a10a412c81ef082635444448f00807f014c03380270022353403b80250ac206dc683866b0cd205f40d08d17007e164c62682591aa1019e01281b70022009c0dc8d1d00a20ce41938215025604c465c8f45192d014e0128011004e06e468e805100ee00a40db80010cd6199429a878d0e6e03140958411026232e42ee8c97109e063c78c404f804e004401281b71a0e01440658c4d0372347403b80010cd219940278053109e14d43c68737013204ac65c86291e8a354c2358c9680a7009c0088051004a06dc68380cb189a00fc0648f2318d9013e013801100a200940db8d070196313401f80c918da01dc2b0802903223c542088052804f05f40128067032a065c2ba859900ee01440dc81b7004e33fc6898083011d009e0be802500ce06540cb81910aea166403b80510372020c0558cb1009e009c7c284331a5102ae047812b1989023e29a878d0e6e00c409580f718f9020e75c8029010634b46908f951e69020e78c859080ef01cc0288011004a06e469a8d190b3204ac09b8cb51d7234e2039c051002200940dc817d0aee019c68e83e907e9019e335866907523c6a029cf95076501460088025036e0004335866902fa307c1d485990ab215c429a878b091601442198c2a80a33054613857d0b4a10d47d88c06808f0ce41978f15049100460128001040616040238011184614d43c58eef00a2306c7dc8597185e11d47784051804a00440dc80510aea196a028c0010406009400881b907860ebc2018047036e05f460b8c150cd619a4193832f073a0e444728d050ab100460238001040616041f48c1b0ac23cfc0be86690cd6014400080250406011c1f48c1b00a630342b080670022156400f8f8b00ae1f4c6034011835e06cc2c98c2b1eba0044603406788e60f1a029c04700b63e2a028c00104060fa460d80470b0214f42b88575032e06546168f410f1a1cdc0188c0b0156016c78c8c0c808f000410183d90931009e014878d0f261cdc35780c500f6104406580c9188a3c546324025800201dc0238c11004a339c1f5805119d6014c3c68737004d014e2b08f26804f011c0008c11004a339c1f5807700a233ac16c8ced0ca2009c67b405187d60144676865119ee193c67c87e30f1a1cdc013405187520fac33584e90676137c26b817d00a233e4307857519ee3e542b4405187d6158401486690cca15fc06382ab0f1a321439b82af1e6a33ec67b40278062321415780f6804b011c03b81c306720c9c2bb802519d602cc7f4821506161eca012c04700ee070c66f80011822014467683e507863ee42bd8339065e014c012802718763214210821119ee157c3c2878b1dde061c3c4860b08e633e4653858f05be0914008825a80a7011c03b81c319be0004608805119da014c06580c91876317c2108f0f0b41014e02380770386) (q (ReplayFast.packedGroup 6 0x199c16488c682e3004c00e811910a6040c658414984460074005842701e601ac0a48171104607ac74586670cca2124421868f107220f40b58d3315aa1f1c4058815015e31920f5c27702fe004c00e817d06ca0dfc1be83810232202c40a8849028a040c64986611bce387470c86db05320e5c34c821d1c4905c60a48223003a002c21380f300d60604009818302e20cf40f58849071a0e2c08c880b102a040c6578f81049e28220f5c367068209dc005817d003219843488693107a210c41c85c920161414052880f106219e40778615191637c46d4829f03d20a3a0b8c6670cca21243488842829306040358183003a002c21380f3044603ac648833d02fe37d41a5814304ee004c0a4817103d604646f38103020e0b4443a832d10cd07ae1b2817f1bea323c1c4838d02ce22b46e8822704421a6439c417182e20dfc1c6890082e3004c00e81191bce040c43a838110ad0526075801d0016109c0798223030201ac0c18c91067a0d940bf8df502fa37c4647834b028609dc0b881eb0292296c68686cd0db21c6c649886302fe10846fa41eb84460074005842701e603ac647817d1be205fc6fa818100d6060c648833d02e20d941a5814304ee07ac30a867909de14143ea86cd0db21ef4389871b192608a4210c37f0712059c44f82271ba108a61b2817f1bea004c00e811910ae21ac6f3837d0a1a0b44114885083d70d2c0758277053e1f3c38688eb0db20dfc64988628293004c00e88fb06fe04640a4887082e30d941a580eb04ee06040be86910d2605c4366870d0e521f540a88c29072613bc0458615049e07ac33c820f112505c6348838f06ca0d2c075814304ee1b6438d8c9308421b4435f870f0e5630a41c98615043a10a433c850502e20e24451442990e20e244534421869603ac3ea8ea502a213bc28081e9126a3a6448d888b0b9a24ba196c6391c21088e00e842700d6004c111811905360dfc74586650cce0a6c17b88c7118a0b260b5868f117d0a6e17b82f91165088e00e800b084e03cc035817f0302060c14d82c9067a0d9417b82f911660df41bf8381113a214c46381030a26324c6f186e105960e5c3e18de504461a0a164cc85059231f214dc2f7084e0a4c40d406b8016004c00e814b084e03cc1968119084201ac429881b020631ec149c0ed117101ae00e801302960cb408c817f02fa0a4c6708ccd195a3234168829b1a5e34ac325806a852705fc0be8429052632941648cc88853320c1648c7a88430074009814b065a0464005842701e6215440f88b101d6323463d812f020a32647a788d6865b0cb40a5817f002600740c18420884f002c00e818302fa33a2211c519205910861738c5305d1107e46282fb11f5102617d88e685af09dc16b428b85ea0a2a203c2f518850ff604a8093140d0fee7c3898c87eb1dc438c43f387c236521f8c00f000a027a1f4c23f1a190f8e32f84fb0e390f7e28080ed00620ec436986d10eae1d8420b84c908dd0f661d4868887a333540048eea879710cc24b43c981221bfc18843b7a0760edc35543c78a321e9a0d3c5190a0a1a241d48eb281e313f407881a6876f1d8436e43b58bea17bc0d043b3819a1fd21d6c67909a213643448e8b05290eae1b086ad19823a642e281a08753163c74c85a901f5039631d8782805f00bc07243a788b6142c23d400d801a2a621aac00d0b9d043e006810e867700343544325801a17c216fc00d07690b660068cfc8573003432142af801a1e8a14bc00d0c890a56006832484f7003431a4261801a1e9212dc00d208107ee00686c08387003478541af801a12fa07dc00d01f50686006855880430034010415386ae06ba0a3c51f083d026601d83ba80f715f4760849280e72d9455385b916a5019e0008067199e336c14b8c8080cf328414a829b192100d601a8f7c806303b40a9401f80123ca2006c067001a05da00dc64104b50036033816f0062003400ac5271dbd003600a809900ce01cc00f800d003601ec1fb809f0386210407a82af12661afc25680ed0efa14b4286827b028e115c25a8dae83230dec15c40c585fa3b3200ac09904de0d642a58015001a0c040628ead061a394c0e940c5944e0262061c271060102ce0fd852c8133019c05980c900ce01cc42084f704c2026449984ad12be03144614099816618dc04c8ac68167019c039807b00ce01cc01885510a86030c0598191108e22544b284f7207a143435f877d0a5a12c413889170c0a11442ee419180ce01cc06180b31b06150c00f800d09ea1a3c426889b207a02441a986d70f7609c41868d0906ae068407988cb01d6064215fc34f1a7d0ae617e8fe080f7098403d42b386f21aaa14ec07901a509ee286850b1291062e1ad86ea816702cc4044147925621340498808806300c403980678a66019a064c35b00a309c402840a186ae051a041c4ad019100c67ec80830c0214a4018835b00a30c3468440318106112c04180c303160c3405080830c02152c1d48015074e014440185ed0062074c4558ead04a60c041ac88948143020c30080c3061a062c2a583a9002a0e9c34780510142202401881d3115e3ab4129830106b2226a050c0c30a86003433680a1061a1c0c1ac835700a206840ea418b922e1a3c48c40c58a1a082a050c0a112ca1a5448240a18d26031204cc5510a8609ec2ec40838132) (ReplayFast.packedGroup 6 0x5f400c8059084e0c7c1ae80f9003a224c4ab845312460294755809703d2237417c8dc70f3e07b46dd41e982fe060c32082e881f3016403e842706ba0c7c006824b01f21a4444b40f980b201f4213831f001a0a7c348824b03d101f61858058803b0dac1b6836710e2258403e88dc801b0e3c0b680f90ba603e41c68557071e016433385450a9a060c0a5800d014e004c00e8ca905b608f40f5421d88b603c207cc00b002603e4179821d12ae3b14111c45500fd0876348805901f20bcc213835d053e258444b81e9843a282413388ad100a30e42dc8453124d03e602c829f068a15340bf8557030603e4315864905fe109c18f835d05ce07a44b088970446139c36986bf100a1bf439582570e7e087418b8885088e249a111c091100907a600e801302360164213835d0d2225042878893053e0164348836d084e0d7418f817f0016060400c8223013a20046de873f02c61ca46d087bd0d061784115824d114d03e602c830b003a004c02c80f9023e0a7c213835d03d22504348894483d30d140bf817d0592258446f88970cbe140c1b381071c5e386470e82cf02ae0e4c12781ea82af050c394872b0e361afc0f4815685931a4446e862d020e38ba07cc17f05fe03e4176429f907a210c1c7816d0d22174c424429b84a20e4a114c14b045101f61c2817f0306045c03e429984a21e7a0f5ca0903d60c2c02c817685271a3c47d428f8d2a1a4c4b0424581220542114c667071a3a2a111c0911001083e1bf835b1d1505c6186865a81f305fc009801d0306046c4a5811e81e708744ab40d788623bea035c7fb015e2292033c15b02d9016602c85450016060400e8557030603e40b580f30c52083c1cd8399072e01ac19e866700ce231c45c88c51036214c1bc851302e23d4407e810301ae22c2107c0f903d70c3450441498a063d6a06bc17f0306035a07cc14901f20164107816d042207ac49a420f81f223aa0fac62d05ad07ae3488938829303e402c89350292208c0b681eb0d2221220f5c5d3107905260a4816d01f223ac34889391966191c2e9893d0c56140c3ea86cd0e261dcc46c4149917203e602c8545001600742ab862901f205c40b6814903d60e1465982230452083c17d861b03e908a60bf8183118a107c42189410696128c7bd80fd060a0b9a0f5c05902e205b40a485450aae18a40f58229118a107c42188dd12820d2c251820284530074009811f001603e427d82290c3637bc122881f020e20d2122cd47080e1b4446b8761207508a640d88b1117a0a6c251810707d107ae02c817102da05240f58229068e186c3eb881b1162351c14d83670d7e1cac1c9869104aa231c46085eb113908a602c817102da052420f88431002351c36886c90232244c225895683d707ac4628843080e23720f5c1eb0d22084446341eb83d61a4410888de83d7101c34881ea829322cc41188fb029213f430d86d10ec240ec4778223119a0a6c113c27714b5088e0bf8183070a045c32082f0843b1a444ad420f8d22231a0fac3051c1d05c607680ef103501662998058823301e464f405980b205c40ad86650aa615140c0817d02da0d6c3df8445089a1764107821d072e01ac7454059803a002c079811900b205c43e3883101de07d46d7883d2016114c4078095105507d62578449104d07ae108884880b3007400580f3023215141a581eb03ea05c407587f1088a1fac1e08059095e11243f2405982fe05f46f98df71ef609146d78e1500b2025c1d886e683eb1f2c0b582fb0fb907ae00e800b01e604640b881eb088a07d40b58223012610220fac171030205f40b681f506b609ac10742238232007400580f302d60a6c179818305f603ac46688eb1b5e2fa425188ee83eb0bcc2a9854502fe05b43df80290bb209c40f341eb82e20d2c0fa80eb1b520244049822307ee113c0f54223910e402c48f41f5888a05c41a586650302060c0be81f50122024c42f88871236052c1b08ea5067a083c35f816b06ca093c395839311cd07d62a2800b088a0f0407581711b5e36ac22480eb0016004c03f8d6b00f2216c484816b060a1194470840711a107ae0488883111601e4257824482e3002c00c809d07ee17da0a4c8231d4a23aa08cc14902e20bcc0bf8183023219041748be903d6214a08cc2f3116204641ad829a83d705240b882f3063e0d940f586cd0db207d40bf80e51ee6231c07e8e7c83d7206c45c814905e619940c0818303d60cf46a388b306f607d608c88b083d70524179806a8293002c00e80f9117207ac40d80ed029207d41fb8361043b002c0c0817d003205b404f839b041d07d640d80ed0cca002c00c887d0fae05b404e8091072a0d6c6198e8a83d722e40b588b30fae007400580f3103605c46a380ed0d7e052439581eb0c8e231c1b6873f10fa402c46041eb8c9a190480988b103ea21f20b8c8bd0fae206c00580130032111422488b7013e22d403f8093095201e46b741499c1a22e425784491169046603584270292046445981711d16199c33281eb118d05c60b88149084e0464459881b0446007400580f3071a231c3308389113a0d9c1a2814302fe05940b388b901da351c6fa8de71ba21b341668ae083d71a44462417182da046621381491036088c00e800b01e601ac0c08013030605c419e837f0232214c08182931bcd05c60b88665118a))))) (q (q (q (ReplayFast.packedGroup 6 0x2860508053089224b448583b3059605ac43240a1809a23b2029c053009a1f7c029804d088a23a4026844911c6028425788ec8143013422488e3073e0e8c41285010126114420f841680a7061c23483a50746014c0b587c90f9a201c0a185010a260de4330871f064a1b3408187a10faa1f6c3e887d9014209bc3fe4053830e11a40b5841106760b441f7884b00a6258a1f7c41105a20e7c1d283a30cc20fbc0a18093082e1d443ad871f0dae144c273887287df1984224839f074a0e841d183551052051428980790e3e1d241f784af10650cee3df85b308d61984241833b089a20fa241c513089a21ba235c39f0746212c4ae8501201610547d0889880a70e7c1d1805288d311241d283a302d61114483882d10c21fb40a184690206234c7718929123a198428984af09fa11aa234c4450fda05ac4308449120e120c2348187125111a66b384690dbd11d60e8839b039d115668685031f4d0b4616888450a022492136c3a5074209b2204c409125a011c22a4427928612a448a404d884e01342248453120e11d4241c4af123911d6026891d008e20b2213c449084e243a235c72108d31d3c2284427926212bc2134421894624321d9c4af095224b2026c46b08920e7c1d283a308d2109c1d984f908420134228874b0ea61d7c20a841708da11bc2d980950c2a038c077881111422072235c44908d212bc3f3804d105111a63f9804d1065118e257885c88ab102441b43b78ba60edc4064451873e0e8403c83ee884f109c41f443d87760ee40028efc886f0ee42b785730ce910a67e7846e87670ecc3e44427808e24c2210c0471051107e3a687548813144415c8edb1e490fe60ad87b487c70d1417d86cf0fa90ede0238864876b041c00b4047873e0e9402343b3873e0e943f9804789fa03b40238d46875709f45f4426d84da1d9c23d43a98a060e7c1d280ed008e1e721ccd00d1a7d0df635f8d0e8677050c19d435582d62032026c39f07463174280804c85cf144c1bc86ab09460b9a19dc3a507461404049843c85bf197c0a283a50746144408282df127620cc281871f064a1b341b880e506750b7e2888145074a0e8c25183e305bd0cee410879d11a90c960a283a50746133c371815e85cf1b7435182b885bf1d9c15c42d98f92058440b85fb205d0b4628184ff10590b36076846e8597144415c876d0dc60aca15cc3a50742041423d42af8c2a00a214ac0ad13d50a3e1ac80e684f71f5466c82d684db0e8c1d2871c807b00f47d980f484bf097c1c140c78b9a031a130c09503b2094c352832c84470e041ad85070445096e12d80eb01de28ea12dca1301da2d0a114c56d0b560062001c00307f102de00180b68447000c16841fb80060b9a0f8c003076907ae00183a883d3000c1d541a78006069a0d7c00306a9043e001810e8343000c19d418380060c920c0c00305bd05fe00182d882fb000c15c414f80060aba07dc00306f903e6001829481e7000c13d409d8006098203ec00304b501ae00181fa80b3000c3bc4021800606ba00ec00301f5006600181a08027000c010400d825204cc6bf4003800607aa005c3410599000e0018267001607a4009800c8017002c009c6870005002e1d981e9001603ca001c1810006006407c4003813a00640c088d903e2027400c800303d2154c2a685450026155c0c1817d00fa01641ae82bd003a08a430a80e31d52053c452836f00d61f7447d885711d602bc27d817f02060edc6e98dd511de0b2c31c8dd680d7155c2a285530a9a053c436806b084107c60c0801903d20ecc4ab869511e906061358002813b000c135809d02ed03e60f480f2813b00640f480e500b203cc1ab8309081100661368002801b02744ab400383d200344ab800d0006107c00c80cd013b1a3c4ad400d84e2003200cc00d00170e6c1cc8408800700341cc818109c23b7c00185e91149000e00683990302138476f85570a8a154c2a68229029e002c00c809d083e07a40018271111d000e2a9854502fa03e440580af18b630c40f885e90bae000a07cc091186202bc2f4886c801b07a4139822311f603e400689c281f323ec14780f8844709cc20f81e9049e088c14788f3084e003443f81d91046224436984530dfa0cb44734427913e1a44456422384e6109c214817f0016004c0be80590616088c0e8442988521a542e988568853174c435442782b611340ba442185f2040c6ea441f83d2200420f87dd0d2a00343fa441f83d220041cd83970732107c402818109c23acc2f487fa883f1a3c3fa8409884e0162149c389059d0a3e147829312010fe61ad833a816f02f405b8021021e30921f4c26707b3074c01c81cc87830024002811e874f38340928d92872b127c1d3403587f200d2018c4fd00610e1e1ac8d1e818b0dec06242ad855a03da0fcc34f03f105661a7815886fb199434642178ade085a00bc341002d0cb61a8888485e30dc459642e986c22b3a15cc38705710b9e1ad838105a30f6476f41818302060c333838106790b3e3328b0881e703cc47a407d8aa615342a2855712ae23d434a807d12990b361b58a6712cd083e30a840683d3083c0bb820f03d205ba035c06b10d90b261388176853f0d2c19b423d81d636a2107cf7900b107a60a58665041d03e60068952814b03ac1f4401d830605f41ae82ba801b01f4006829f0016) (q (ReplayFast.packedGroup 6 0x2841928159062607c45478bf506762c8a0f8c0a10a060e0428c83c7130618ac0f88b0f150e2dcc1ba80af0206057413d86db169e1afc12c826b05a107c628c867b083a07c40508d0f0d9a1c4c1e3862b0a32260c52f85db06fa0d54547437d8612189c32d8c67032a12dc740435596ba0bc45be433b95861b6c1be8bd4864b05642268a54863313ec30d8b28862705ac0ac42df82b211345d2420f84a6076419641b1812612bc1ef418186e2040c0b9c0ed1ea105660b981b102b206040b7420b86de0b5a0c0c20f0ba606020d8c16f02b22fcc5d386930ba62fda0c0c695174905660b981810d0e05641058181036205ba168c8911a1e2b120d8c269190e0c8c381418182b205bc1688d571966197c5918b7d14aa0d4c0c08a5502860dbc16f8b5d0d9a09dc38d81d914be2b5a0c0c5270cf60dfc0c08a5f06fe09641278cb300d2028456b8e7118ce065423a80a903620b6a170c401138d0b460ac816f05a2082a16fcb5d01762952168c2d1051f0dfc14742d1841602843478b2714b22b6c129835303b20f242dc844717b1082e3478bf482b3082c0ac42cd84d6349a105cd5717e505665f9816f02b2295c1318bf7009e2d7c27b82690a1a082c24e830d02e23a3c78881e70b2e06b4324415997ee05640b742cb84de09620accb2506ee19841bf828f14ae13dc0a18b2501422b640ec825306220d3c04886cd0e360abc5af80eb02b209dc5bf830304e236fa157c37f05070d5c073420f8d1e1a545d44173819a02820a3c68f17e5048636d86dd0d321c5c5f340a193c6113405089e50506279c4b78173055e26e44f18147024206a44ed89a3041e26b215cccc1023f148c08f417392de0a0c4f380a113ca26241a782af1372278c0a3812113b6268c4d68ea506ce0bd435f872b072609440b98994855f278c05089e506b60a0c4f3838101cd0a0e05089e513c21a4c4dc80c913c502864f0868f0d2a279c05089b884db2e04770411f8d1218c40c040dd87123a8a036c24d05c20374036811e82bf11dc0f440a19aae278a026c5730771011e1418047009a057c050804d09ee050c1d283a304da1984286871f0eba12b4157426d808e0a0c050896304da1d8c36b879c84db0a0c02389630cbe028413680ed05bd09b602680a10a560aba023c047050609b436886d70ec20b3449d804d05720b2a166c0a1009a13dc0a183a50746198428684ce84db011c050804d09ee09b44988f59123a1e844468c7f0faa22ea136c28301423a9413688c90c6e2b1c28389290f4222642e5895c8597028402682af81da0aba136c04d095a0284026850d0286198413640478506011c02689030cc21434050804d028623b4165826d81da09b2165c2cb00990a0e1668283008e174c81a8d571d4223c442c862b05a10b3614180470142013427b8143074a0e841d188f7030e24fc28582cd0c56041c23f87670d7e1c7449883131a7d0b46026850b074a0e8416842cd808e346c47b4283851a011c4678d5711b5048631d898309b60a0c09085df0bce179403586b300310a0e14186b4808f01343498046828f1994563863706be189426984d10b8e17041d680f90652184c34285e700d5011e0238147008e013449d8931059a10241db41479276051c2f48930861f18f43198018808f013405084ad008d07860f0810e85cf19040c842df8142050c1d283a308a9014e2d58e98809b013402940a1809a028441d42d98a4201f40b442d1821a259c76d847e814302842568832859b12b4253892c859712b4476417f871a05fa15cc4ad094e24ec0c3892c855f0e7c1d284f108dd028605088370572209415787c88573013441d8693109640d441f42af809a20ec050883705722114157882d09e60e7c1d2835b030e212c2868833059a11b430a8679059619da166c04d1e9620ea165c2b9108a013441d80a1106e061c425883f0a1a1984157882d09e60e7c1d283a30b66172c20a881101461d4404a871f188e313c25a84248573013441d86950d1e20944258d57107d0abe15788251eb220fa157c04d10761a4c0d7884a84db0e7c1d283a309e210a2050c0a11065057e49b868f1275036629382228143013441d80a10d262094278850f0a5a13c41cf83a507421dec3be87650ebe11e4237846d0c5a038c07786151042036440e40a19096028440685d3107d028602683a507460514288810505721db435186e302be0c6439184f11075014e06687f6809b014c050804d055e0b2c1368355106e0b9c42542cb8142014c22483b3084109b6157804d02d60b2c13688768597028427e814305960e7c1d283a30cc21c7c3ae82cc84db0b2c1578053128e041413642cb855e014c16585130a22251a165c2af009a05ac02988690a1e21da157c04d02d60284224802105960d5423183a910e509b605084fd028601341cf83a5074211ec13687670cbe1d7c4b182af08d901360508053009a23c422488e309420e7c1d28825028613f4076846f0eba1d8c36c86d705a2240c3ce82bf02aa23f4440830f0a0a0ba4355885885a30e941d186610a1e1c7a050c04d014223b2165c3c70c5600840298449074a0b2c4a18427020a1adc1ba868711510b2e02982cb1aae24fa165c3c70c56144432f8145074a0e841d1810508fe1d9c3b6871d0dc6140c16c40a18142014c496893b004224dc0b582df10c9) (ReplayFast.packedGroup 6 0x8b2264c9d5207a2b22262c7d5057e2d3225cc4d913fd031629480c502ed115e10884b8818b1314062873d0906028c34385290bb60d542478457012a12d42648455095a09d46e744c98a1a1a3c27040838a1a277c0418972898b14a40bb82699f5603142948269190e0c8c02842d185ee0b42258ca031d6e11e456844a186422fa2249c3070561123e75a8ae4885329a42dc8a92884f28dc3478a3886a31f543d08aa886931f543d08aaa834725dc3478974818b3f640c380c51fb214a40d18b170d1e2c540648b12834703147ec81a3069213cc58d84ad133200c45054349834613447ec41a3818a068c130cb310d1e2cba0d1c0c504c22ccc50780c509062a7c2dc899d012a13cc68786d30d7e1d5c3be844b08362c3426281a284c303143478483153a14345068083084d03167688fd9030e0312018c09301da11e401884c509861b4c36887570ec2106c1a48470818b0314130835117c109867ec80c504c20d4421484830916123c53181d90f420d3c1e484c917da1b4411285b301da1d8426190371ebd123e2418ae4885303144f883519fb21344130c0c504c2293c062826117c227642418acd04a640f404886d30d7a112c0698079176d098624180c504c20d542458ae514c607641e482758b722ffa130c0c504c209d44bb809504a629942dc848f0637112c52142758906281a130cfd9018a056c130848307fa0d4436986bd0dfa0c6c13a8253041e0a742258bca84eb0d3c0ec814313e625fc4d985b906fe0dbc13a823d049e09644d4431b9fb2056c24180c514d60dfc1308ab115ce0ff41a886bf0efa1b4438786d30eae0c6c21484a08637131420d866f05060ad455542618906124c5328a0712ee27e418d82608927190424183fd06a21b4c35e86fd092612c4129820f053a2c445e544b1860614a44bf8be906420142249c303132229ac3728be901520c84068824f060110a62258f0c86a3139c3d08ae6869316cc26d42758f42025c37f423d86a216e432f87a1012e1b343698d010e361bf47ff40c58a1a08f424180c5045b2b245e78493149503167ec84d10189056e0ad8faa818b120c11e83770d1e19847ec89d7159607640628b77045a2a2c1bf827505062d5213ac4831596275c1a48277149a050c36a903c845b1a3c11e89d70a1a2b0c36c877b08962ed40d1c4b10a5903160ec83770cc2190418180c515162fa45268275028640f41a786d4818b0dec0ec825306ee19840a28ac3015e1b7c3048705069208b45aa81a3018908f621484f51fb20c3424180a30a1a14a427f851d096a196c31280f7047a294c50d8a29140625cc17b80ef012a36a211ec51f1d6e11e45bd8b5b05ee08f228fc98d0106277a28ec52908ad13fe3208b1108ad13d6241850d0d1e19fc57184e194c2020c22a40b3896202cc14e44299fb210a4268c35b0a520142214c48308961a3c286867f085214b43be87810d7e1af42708a0512ea134452044e18f42263c55f81b115a5137e0ad816e89b718547af44d98faa2a8a228c35308a1135e30f801889a301e404a825301a5133e51487a1155d13262568bec897f25cc3d0898c87fb0ff44bb80971321122e1298ae4890f0be47bd4421890e122a15ac34b08410a9e15a82a683eb0dcc0fa44b9842e2eaa12fc1db04bd035e28e80d682af0d3c0ab402f8ac200ba252c2f51f0107d608381f487930d3c1e444a189ee14b224dcf7b179d06263648188810713cc0414499812e2602249c34f0449020e04b8082892303b459e448f89620a7427986bb0d7a1d4c3c0841b098a14b2245cb0104a62ada13fc27f0c4e0062243c59d04ae2a6a242c1cd1f96074a23dce9f08f63c82241cfd908ff14a4236447b9d3e3b2a23cc4f7010511b61ac830d04d63422235c4ad14a511a60498a6088c72f1c3478bc888ab367c5f54451869a286a0a6ce291b1604dc09a8d7481b7053406d443b9d3e3c4c24b43f187e23daa214c4ad09622ef43478bba884f2c743478b1e884b0c3c32c442184ee03ac58c441f973a1a3c5cf422589ee089220acc5d0d7e1cac2654217842e1a4c34a8bfe842f2ebc3478bac81f70ee42b9821680a7014c07d43bf877e084a149c1db05250a7e5da8a41053e2d22204c96b138a3a944cf4401814e0e344a843ef829a30f2113c2f5044d03a6074896d01d626820e1c2150426010c0e143df8d2a2f7a1d5c2ff07550b0e161864d05750ede62585d4854f000415343b3829e117c21d8f20875307a41d2c3d30c7a125a1d1c18f04250e862718f20873f0194528437d952a1a3c549435593e21a3c4f7432586fe0c9219dc4ad17c90c96135818a835f05dc22681ae83e30bec0758c70835f05dc5d2833b031a02840d78bf506da0fdc0f88f7908922d745df832517c90cee0bb80a117aa11245df8a5503622f92192c34105f603bc1c9873102310c4e66080f885bf18c40c142d181de04f2151c5d10b8a00620f8cad704ae2e920c6c1f102b211345f94153831a054a0f8c2a303e20564343844d05a10a8e151844502b10a8e0ac844d0545011e023869e83bb011c34d410f83ba043a151c1f1014205641518a5485a31a445fa42a3868e2f545918c5d06d2095435f86910e562fd41c980e505f22df20f8c2df02b211140f8844d02b107c60f8832506262f540508d0f0d9a1b643438a8f17ea324c1518b7c83e3))) (q (ReplayFast.packedGroup 6 0x14601981ef15d22c1404180ff0d1e2c0a019c03301c2297c7ec403381c2014401985d3134d00ce02881ef01c20e3412585270cfe14a40088123039a3f64111815914362a9c27b84a7082207641078091069e0c4436986d10d7a1bf43b0829d03e600cc5ad41238ba6038602881951fb208f41ad80830006141c76c866506fe052c292840b09da062c2a4837f02960c34091823702c60cf4070828508c219042d741239f5e048c2408658847b0654028821f96ce1a3c5b241239f5e14944aa858f1d5e048a0e6c253154d0656223808282ff07341ec8cd682fb12d421240db929e05f2028cfd901b6297c02840db80a23f64043c3570a4e0e343338187130601a4053811f0bde021c633819508ea036c66a803702fd085e10b8507043d0146028823d010603fc1bf824104b209c4531424186ae0dfc34780e714c108f6041823d06be141c2e4821e847b07bc213805183de020c07f8050845f094c107405180a21a3c11789bf055e0d52117c447042e0c241bf8357073a093c241822e80a303fc294823d138201441aa423d8906111c245822f891e0c4436986bd0122034c03c844308c501461ab8050806703b422d903b08de19bc01986970ede1cea10fcac7042d083e0ec83c883f70514081812102ba088410f901e83c309dc1b78b511f7d066613b836f0331046e35f8ebc80df01bc08d400d9bf200346f2812d1ae9069e1e08f188347143c0d141a583ea041c25182bc827b03ac09e81a5047d032625780c8834b08bc362418989463dea0afc40f05b103d639484c71a950346660836108ee0ae40af832901a23b5c26b867681a3134c2e282a30ce60c4c30940c586be069a054c1d90479027625983ca811f10d412340319e0e023c1f9401583823412008c0830062031400880a917aa129c525828d01a200541c686470c5602741a28b75020e0be424d409d89ee129c5b48107013a2cec0f08b97156a1a846b182be81a30f7c5cd40a9802a174c041409d8faa1b44364824301662da200acfad0023020c01880c501a23eac293864703f618ac2778015148e142c2538cb30022083a00ac0d101063eac29381fb09de00541ad83810cce00c40628cb3031202a433d81a50c4a18dc184809d0ae2303c16080db01ea0f044a841a5894e142c7b182408313031401881a517a90346041803101a2020c3438529018a056401880831f5632cc0d28b75020e09a41c084a71d0a01a408f846d0992319c0ca86d101c6062423a42699f5614a40628159094e3a140418031196606945a98b7505ee041c11f8a4a84870bdc11fc23f0fa908be25e86a6841f28841078a44845b06a450a80ef148906a607580ed169906966ab808281a3355c52540838062020c11640c986960bdc7bd40838062032404184f70d26293a041c0c900620314349869517b2293c5f184a7068a03445ab82d117a6020c5bc40d1894e0bec05d80eb0da21afc0d286c90ec21cac54680b3020e2de40688acd028e02dc58b40d1835218545c28bd281933b44064850b1f5600c411782af083e2e7c5188c7f05a22ad45cb8b69057e041c31680d10d9908be0648fab0a5205dc018837f04d208bc1218be316ae02ec368876103362f4a121c4a70a161a3c12e8b54819300c4062852917b22e6434780c917ad090626284b8845f293c3478a4c841f041c121420385f60d041c941ef871e3f620a3c34306d20a6a059c2fb03dd020e17c820280633f6406280b31f56051c04180a90c8e18ac2798cb300622954529846b1452142c5e6403189e600c428584a70482277c25f89b10d9a041c068c765048500c619d84f3014200c45f240a986fe0ae2041c0c50166051c7d582ff041e0dfc279829f0a16020c531897314a6280c75b852d0ef61e0438087650d7a062c132824f1416034414e81d906ee02a47d780fd04860e54340862d1e5a08ba041c50b09e6020c120c52d048212c2041c98d010627c214fc20f09e60a7a17fc147064a3eaa0a3c1471f5602cc06282ff031a32cc253850b0c8e18ac05385270cce052c27985290a5a1dec3be87650d7e133c083847d08b210b428484ec85ff297c0a3c0b3018a051c253850b02ea11fc279852d0efa1afc3d0848e853f2f9452a8031014108fe075823e841f129c19d417594c61a3c5304147828e2fd2059c0b30ba614a40ba8d57016506b63b484cd08f9068e083862d048502ce2418fab1fb202cc1bf826881670dfc062818d0a16129c05981ad0506129c28584f3041e068c5168a1f0a5a041c17b877f0d923be418d420f894e142c17f41ad853e13cc17f8a650346281c296877d0d7e1bec05b820f03590bfe2798f63069102ce253850b06fe02cc141868f094e142c27982ff06a22874515852d07ea07d217fc50b09e63d8a059c0b3053f0d5c06140b38d1e13cc17f81a3140a0254296877d0d7e02dc50682530166112c14f42ff8d1e13cc7b1835085a3189431b82ff0b8e17040798654857b32dc16842a786460e720cdc61b1709043e1ae814b070a0bfc13e90151cea0af4625819b054e03cc08740a5820e0bdc05242a184aa27ba133c4210bc5021e04381e3145e0b6a105c107041507861ae86670c4a18dc66085c5075906b657980bb141d043e0878878816f0c1413381ad07d202dc1c181e1054109a61ad80e6818b3f6413480c5030e08b65f084830a1a) (q (ReplayFast.packedGroup 6 0xbdc77084c705a509861308a0281eb040c08980f5094909862268260814b034c7378150813b099404e80a483d71d7c11b41379b62371c09a8dce813b0994138826b013a04dc597841d1662266454d839b02d6282c53788910d9a1b641598c9316462bec0b0c4b310f504de4cc8a9b0f7e16cc505809116361cd43698757088a2c4c2248c5516150276132827104d602745988021165e282c28b89991536260c0c3816b15f606344488d8714dd02761388265133209ac505830d02d629bc04e8b2f06b600a428281eb1ef218540b08b1b0cb21274259821d1645027654d8a0b02d629bc28983791332178444886cd0db21ef46b3868301fa18ac159809d1645038619a80e1026e04d46b943359b0238b40998de686530ff40488a4e84eb2b9413a8be0864b10a4544431b9406400c5254295820a041c53c4001866a000415d4289852a0a2453a831b06330a544d38a1b06322d4c5ad81b108922d1a18cc295134e0c645b283f7154e095c50d8091089e2d1c03c80d30d761afc6a38b5a86330a2453a829516b60c645b3816b0d222cfa18cc28914ea32cc59b831916ba041c251828914ea0a540b58b3f14361144243431b82d62cfa18cc28914ea0a540b58b3f04223dd20b9c511020a05ca144c067134e286c14a816116ce008420e8b650bc2140c3438aef010a0a245534085815e0dd481e8c1301090a260b08a5f16cd004600882888627004469d431180223a6a17fc011135d0bb6008899685d7004459542e1802227a216fc01117b90b760088a5c858300444dd42bf8022274a15ec01116d90ae60088b82856f00444ee42a380222e82150c01117e10a7e0088b90853b00444d2429b80222d6214ac01116c10a4e0088b62852300444c5426980222b7a131c01115b909860088a0084bb004451e425380222862123c01112e1091600889ea848700445ed424180222a42117c01117f9089600889ec843f00445e24217802227220b0c51314362d6c07682170d9a1b641598d67192605845ae80fd166e006c57742179a1a34445b28b5307ee2a9c0f6c34f048906a60d48a4f14621a4452641e9976e2e2c3488bb483c32f1c7bb8b92839b03040b641958cd219ac00c417182e205d20bec50503d105d61c58ff682e30b7c817415b80221a442e989ec81ff0c7c7e240f980ca0f5a066c2a1133502ee0088294815b004405640a5802203344cb408780220332041c263179100ce4ef825715a10046008808701060a4400880870066020c10b4087832a020e008808680670734041835b0e06004401940838106004410f80878d0e00ca041cd57032900462948177014a14a423680ff140603e4294846d01fe09a4256835b0022020c28386790c2a0c3405280bb048203c435f8ad709861df40be8087157903fe07c835b0022020c28386790c2a3b642d9817101fe1c0c3328175095a056c0f0829b029613c4052801114c61434205852509da11647a5847083c303e407f835b0e0600440418ed90b6605d428386790c2a14a41868d09049e0244188822f04821b4c12386bd053905d6149822f048505c607580ef052503fe07c835b014a004414381e112e63d4c0748083095a02ec28386d10cf21d8430a84710986097207cc0a5002214a40ba84f7069602ec36b87bb02b60df4236848f04a6098407c8171031a2fec07f827705ee2a940f68455063208942868bfe82e30294008817506aa02ec36986bd0a5211b42478091053a118c129826104ca0c3407c80d3031a01d425a81d5029a0b740b84253814a00441aa81750a52056c1be846d091e024405d86d10ec21b4c35e86cd01d60d2c27b814303b2094c14e846308aa0a7c5ff850d08f10a7e25680a50022197c0cd861b0e22063423880ff096a0f3c08b84591e410a6e05289f6852702945294269814a2b42123c0a5161605f45914243814a2c6a0f0c0a513bd074e4fd8ab4835b0c0c18084a102dd044e17a811281b30c0c5f48321018502960ca80119fb2297c3438fab00223eac323862b1966061c149818d0a16036432f84a703a602941b78243020e0bdc16b8a0303c206b438c41d3945209a412340d994c2090c5c3401181b2004207cc4a70a160972034c5eb196601a405385e50c8e163c138830d04f2074c1ec82e101f10a4e6ab829281f3196432d857501f10a4e2e98fac82270d040894291839a3e7210bc2170105090e27b8242814b2cbc50584a7014909a630d8240848f13dc5bd8243894e08f2120c49f0439051617582ed064206cc0d041218922043607580ef1465002e4b3810d028a0d0400582f504ee048211ec1070485085e10b8b3e810f13c4043423b8696353a029c4dd00a508de27e8d22833713ec0cd423182960a4a090c36f0241088e0a583b280a71354029417d86b60a4476c85c302f908667258f691c65083e1fe89d883e70da41b68a0e81ab08ec06a41838c42060a0f7c2b7043107367d5852902ee07341438265006507361438033071209647ec40319e0e0f9c01841838c4e060c053415980723a32098c3570925048e2a0853d0c9103fe5c3868f171103860988d84810b094c118405186ae0142009c0850025021e255852c806700cc7d54051860e09c46ad40338066021c0288aee810f01440198087010603fc13040879fb2297c04340518ba600cc02882af15e6020c7ac868f15e1) (ReplayFast.packedGroup 6 0x9341248c050b2e06f42ed8193061e09fc022857882f305e470582ab1cb505e61f08ef10e863aec3ba8dd91c7205e471f405780ae0f343a187471d761be43ba8e3b1f2239120f8c3e107ce384a017c02f03e204bc09a8de91bd615ac6f041f183e2385c6f9856b1c2907c60938e331c6a386c1ee8fc2805f07c47068e3d1cbe39741ee802e83e306946f88e090ad6382a0d2c129055638aa0c8c0e902b608b20c0c16301ad033e0498ebd0da61af403c80cf13fa33720b9c0ed0535032604380c882b7024c04a826081b30a3c0bb40c981920b040c0824502b603240c08456819305cc189844b042e091c14e80d905da1ba45fd80fd05fe032415b40d9830209141238173053a03ac68686cd08da0a441898143069a197c0ec871101b20bfa0c0ccbd0582039e1bf835b01ce0c4a0bac6610cbe08ba0b9c0ad02ee0dfc239828300cd055e6e183e71b8105265cb8093146504f610483b681e3090c08c8f7917be03c45ea813d151202145f08379149605cc5e740f181e22e6c1218e9d010a2f840ab8b7502922f7c2898a4b03022f3a0abc14917be04640428be101e22e6c121816b15120de428986411496064407e8f5101da2f3a0a4c2431ef2046209ec24301e205ac5cd4119848604640788b9b02d62a240828bd5020607ec5ba4119851202145f080f11736090c0b58a891496359c1a586db0d7e34fc5e7408581e22e6c121816b018a04f4544824301e22e6c525802117be140c28c8edf0bc2021452f8ac881e3292c077c0c5048603bc5ef8f79051203ac17d8bcf1a8e1b44364811908922eca077c38f02da03c410880ee81e305245f0836d01e22f5406282431ef20a240ab8ac90122095c07a415784863de41449013179e1854251821c82932f541a2824301ca2dd417c810703122f3a09ec687162503d61a281f081e31a445ef40ef8d222f8206dc28901de294a062c97300170b84005897d01ea27bc033816b137a0d144ef84fd018a27c41b6845b0a0a3de414481a509460f8c17d89b11ef603c407e8615202619e413383210f310316170800b12fa03d44f7806702d626f44ef851b071a1a24062862b051225cc65989b105f2128c083811280cf002c4be80a100ce08444f8406781b60b8405080f513de141425983a913be0b84005897d12e613f40b589bd06da03d44f78f7905120f8c33080a1131a099c0338bfb1361036e170800b12fa05ac4de89df12e6351c35f872b068a028407a89ef022e26c417c83671ef208441c9828913e2101c13b86610c2a07e406d4113827a12ec11f40f5801625f417080f5137a0d1c34889f101ca08444d880a112e60be4083818913bd03d6005826512f9036e809898c80cf0bd413b823b09fa07e40ab81128017036c170806713de197c07a80a1029226f434889f101ca26c4145800b0c5605d44cc414981ea028428880db05c205244f883c70c5609b407289b0829303d4050806713de036c1bc814912e503d64b982631362040c1b880f5137a019c4f780db05c2140c075827b1ea218ac28983c713e1098e07a89bd05c207ee259826281eb019c4f780f513621a4413e40f581b60bec1b5806713de0d3432f82770d2227c4769899903f603d213ecee313e1019e03380db04fa028417080290c2a277c251821d12e509f64b982e1004227c428980db0966277c75286cd0db23b844d88263860621ea06dc28900ce098c06d89f106f2144c13e897305c23de44f78f5101da277a13ec103020a26c417380a084c703f406d89f11ace1b6c35f82e11ef227bc169897281b709944be82e112e600844f783570d0e26641ba826313623b8c13e82fd014214440828f5101c6036a131c26512fa0b844b9802113de098c36d86bf05a71e744ef426582d60b82131c967030e0282113c25516362cbc57d8227141508ae4e58b0b04aa2e4a102ce4b1cd208ac6ee41839b3a36241158d7082772fe41f283ed1cb103562b783be81972b5c09d80d514d2032c1318183156e0b4c0c18ab705120bec144826101d62b4407b84a3060a38320c1c16b04c5032e130826301aa29a4065816b156d032e06a8a6902762b5c06586cd0d7e1c4c3958aaf040a0d9c1a2838f04c6041c17c82d707260a241338f7915c60c2c3488ae50306196a065caaf06ce0d1413180d514d22b5c1328ae31ef20a24102810705f203ac16b83b502a21c644c680cb0d9604e2132cd0d01da2b42102c62b0c5a191c57240d595ae098c13080d5156e08141448335155e09944c6433584c60b4e7bc82d315c509961a2826312ce1b6c35f8337088a2b2206ac263040a0a241ab830904ca0d941bc837106ea0e745728aaf01aa2a6a132c263040a0a247bc8ae315ae09840b98ad082772b5c568813b14d20984131820505123de4571817306f20dd45728687153504ee56b826104c62b4425b8abd093a03b413282891ef22b8c68686d10d92263403c813b020e05ac5578ab705a703943c7426584c62b4407684b7157a3a940b586d1131a2adc36482fb02310816130834b04ca12742598ad715a2041410e84fd1ef6186c7ad820505f62b8c1b28ab7013a062a132c26115a23a9436686d904ca2b5c73f82b3155e039457242658a2a0d2c75286cd04ca03f40818aaf0c82125422c82d30c2a03c4257844915790b4e182865684cb1b646b38ae501ca3b4c5578a9b04ee)))) (q (q (ReplayFast.packedGroup 6 0x544688808b01220b7c0638268808b0c4c05d8293048a010c175809d1db9010e117837302ea0bdc13b82dd069603ac189804304d209bc1ac804503ae015c0a886cd0e2607d406482a080af09a40458093042a0c4416f4045869609dc0ba822f06e6010c1348143063a0664739818502a234440458c6105bd010e0a1809103b20c52017c0c90141006655682b4802f039c0b7400d83ca0ca41074007800e04cc0948d6c800f368c0968d6a800b0324002800702ca14cc1d0400782ce00160648005000e02e40a7807d08be12cc7904007800a14840af8440800b0064193832306420324222814b02d61124226853300ba005c017800d06ba0d8432080050a7e10342d8813d041a010a002c0c900320034017832700ba00140038321088a052c31e8641061e3ab40ce80450f7207fc0e7404580320034064835d01ee0d8400b80a70a661134224816b088a11cc0f080730232019c07880931469010e06a807501ee010c4da825b08ce369a006c02f002e0064193805d019214cc298844d089205ac19184450146099c139800d06c6176c6018192801b03240b5844506be03dc0228163004a003401d804308ce26d2022c0c9088a1484220840d061e188c33a856f1726010e07b809702ae02ac07484af029100be00c832700ba032429884490646111429080c1049a092460284410b2e06dc0df80a3081a00bc1af80f7009215bc02c8674805f14840608441081a03242228019064e0174602844d02d60c8c0228362802f010c602805701920064021835d005e0c9c02e844d089205ac2228641031e005c02d8075836208aa02dc043005e03240538533089a11240b580190646111403a8c0300b501d62b782090275005e32080c90c561114290847301fa058c2208405081a01cc187806701e20a2406d8227002e28a202ec0c90a6614c40a58181092d015e017801900860d7406485330a421174314857301ee029c226844902d607840398096808700bc06485330a6211340b58019064e0c8c222814b06c6176c6018057022e058c06b8043008a099c139830b029a00e4665404380320c9c06485330296015c298816301ae138c08b8323088a11342ed8c0302d60d8c22480050a423dc402182ad008a09cc23d81ca80af006419180c9088a11342ed8c0302d60d8c29983270296125c02b81ef055a196a02bcc67061d00be0648533089a11240b5800500320c8c190844502960d7c16780f7014600bc37484971ede099c1398f13001a009401d807300ae19340f340579bfe38146fe8dfb07b611942b3402f80320c9c1af832102960c8c16780c9088a028c07b80a70a6614c4226844902d60cfc29080fd022e058c22080d7081a0c3c31181970cb619d4179856f20560124133827315fa01d41c9872d0d9204e409f825b01d2055c257815b013500966e18da7025236ca011c15b03a60244518401d824204345084019814e00bc19c80c90966052c00e805d19e6035c290845d09c60094220840d0032103c16c802300a610140b5844d0892045408b8331088a11cc03d80cf032e015c326807300ce03c406d8159946a298c3488a6081f71a444ec40db8a02024c68886d30eae105c20d83af0b6615e2039c28901d6036a02bc45d004a11cc32d8059045203ec7b5807303ca3a9c23d81e1012e06a40fc815902f20f7402b8ddc82f3373473584131cc505660fc813502f1025e0ac8e1307ce385a039c1e100e6025c257819f035208b20cfc15b07620fec7334097847625b44e88097130d01ce09b811900e606a4075900304c105661f081bc823336bc1f08dac81f707440ea82350369033e0cf82c280f70cc407b827f061639d202ec163003900f618382ba803b03240538faf017e02e4374816b005e0ce422285310892113429984970446078c0ef803d0c7a007201ec02f019211140b586e91f5e02e405f80a70a6211242268533067210bc11181e303be0cc401e820103fa016e0f28023092e3ebc05f86e908e6033c7b7830f0876156c0fc80fb00b639b47218e6b00f63bb202dc3cd00ba016c71040fb8e8a1e4c2cd40cf8192029c7d780bf0dd205ac06781e1092e0e947b7864d00b209fc21d80f7042207c409a81a4819f125c06480a702d61114239815901f60784257865b05e6019c08c828914a6033c5f541598af20c3a01ec4970a420fbc053803d0ade17542b681590277078409d8037038602ae0558e588387070c09483e11bf9070e1f08e2682b308ac01881590c8206c606281b1044e0a220d8ca35023206c45d1403d83d200f4006822b07463fc4018403d807a070a0f4cf6b1f91078e198827303c614fc2d683b91d323dbc0f4843b07b108ee0ad814917a21a445e941e984ce09cc24b864d047e07a4006830b01ed07a60518159006e07a412d823b0487056c6d3423f814604ec0ab8159006e08ec0ad80f084770fec0748e00805f0324290802f09ca13a4220853302c63c82116ce17037b0f7470a402f819212cc0a5833d0a4206f40b184970d3a18440178641050900be0de81630192052c19e8449018202fc2228759087600bc40c4211842216142c38e1f1c9a04bc7234211842216347118e49025e3942108ce6d1c6e04bc730402f850e07bc15282a91de600bc0fcc57d0b02160c72741bd82960cf429084411f5e10347b68aed032718f413f8818808b) (q (ReplayFast.packedGroup 6 0xfac005409b87ce002a04bc4a90015022e1f2800a810f0f84005408587ba002a041c3db001501f61e2800a80f70fb4005400d87fa003203cc583058900f61ab803c80eb3fc406a405389d6014a000c327000100be7bc802e80cf065414b405d835e00840c64059895e002a028c0790015013e028804f01c100360068acc80a303841d38129025a35da027c127025e04ac6bd404396421c9a018c7d501d60502014c0310015006e1d8800a80330ffc125400b8016006414f844d1725006600c801b081200a400d801900f6096c68881ed01560fdc55d8ea5154100a600d801900f6019c00c807b1d7a3a945dd401b80363de402c401b803201ec00d84e701161e744e28d0f11222ec455d8bb9059609bc2e680fe8037006402c807b139a2eec0768d11088a2ed200cc059003200a40b58a7100b23de400d402980b2006c2828ac700b2006c01080190d9a1b645a58d67056601f45a2401b80b2006436686d9003611cc014804f00b21b3436c801b08e600a43b2835702d629f454080510186026c0d180748037006c021404f82d629c2021c05902d61134540401b80321b3436c818d030e010c03a8c9306e2040c4e78b4b02ba02bc586804f1791006636686d900b2006c00c805d031a00a64b382b30051017602c816b0da21d8400c8a83003629fc0cd8a7c805301d4072809a8033006c36887610d9a1b6402c807b005205ac30a801914fe08dc53e401980b2008404d816b06b6002c6b380fd14ee00641bd8303034218fc0a2401b808601d402c801b096601740b58a8080bb1b44387807b056a1854366871305e218ac329404383f6016200dc08300860164072809b00ba19b40c6805d0da21d8436686d900b2066c159801a810701640fd804280bb010c02c804500ba07ec5e0405d8086011436686d900b203945e582b30105010e36687130db2016403a8043008a05ac02e8a8319262f2a041c16b1505010e03d807504ee0bdc52d804280bb05ac1e38423030e18ac0c682f1041629b2021cd5700b21b3436c8bbd1926006e0b58a7c80170164226804300f60d1400d80590016039457a8075071e08ac4e584150109010e22280588017002c02c844d1791006e1fc807b0d0e002c0218bcb01362a1400d89cf00ba0be45fd807480bb224435f872b0da61bf412b80590016079404b831717920cb404e40438036002c3438059150a273c03d809b1ef22d2c5fd805c80371ed400d800b1812020a00dc00b0d0e2b02005c00b071e19fc0f0844d00b1002e02c801b00f60164336836d008a0fdc7bc80a900162d1a00dc38f010e05b200cc08700f63de412d8043171a2d0c53e8bb1005200841a585010c2a2ef40aa801906f21b3403a8f5b0db2006c050404380f602b4021816d1d4a1b443b086cd0db213f402280290042185400c8b8500ea2f24050c0a1060602cc0b08a7e81672b0c6b3807d160d028601089cf12f2028403e8d66815b3de4056873d167102b603d8ea50d9a1b6400dc73d14f61a1c5ca82b31ace324c5c780fd003601d2043c04502d62e4c0228bb9008a01ec07784f91ef20c6417d816b010e2f241b683e31d0e08ac8098c6b046102ae5a08ea51761010e7bc80450511002e0058e87008502a655e8045157d02762298bb6813701ec5e1821f01362f2c2828f7916960d2c5de84a309fa34fc10e823d0da21afc30a80750d921cac01490130cf22e54560832105f602cc0a380fd0f322c3204dcbc3013a2e540548b4b043e05ac542809b139d02765e189cf013a2d2c054cebd0da21d840cd8bbc813b2f241a98bbd1a7e1b3436886d90ec23c9411b8a850c2a19bc04e8075021e2b0461c80b71619027608382f90311026e0828511043e04c458689850db61afc04d8bcb005218540f58bbc813704c45868375060e22447a88ac101c609ac0a940978e7e1a445604069877215bc034406b800e36ba022c66d008a0c1404b85cb05a2171c2e080f30caa187c03581b30c0605fa04bc09b012e3a6428282c8812f0d6c04b409b9892025e2268176802300440b98252808b113402240919ebe3ea40bb408780f6021c06884450122039403a836f1ef20be404b8aa105322d0204bc50501ca01d404b8fa90cf20c7c3458ff7049617fc3158bbf019609441da40978c2a0064203850117610246010809101a22aca048c0e500ea00847bc8b3904ee0dbc28281d909820ad430a8fa90cf21a2c2ff8b92810f0084043868715fd021e7bc80210a0a039403d816d0d0e0ba4575899300ba2a5a03ec10303f601d203dca3f089a097203ac2bd089a2dba02ec0eb0682095c048815101ea1b4c18b8af500ba1bf40fb81710b6601a63118fa880cf096c6868b4880bb0d9c1b68b7080b7021c00b4059810e085a017c0ad002f0c4c00b80d902dd005e189817702de091c00b862b005e0c0c157829d04e206b432a86590142185424e821d056d00be00b816f00ba089417f862d005d005e0b7805d044a0164123806705da013c14e80b7002e0bfc1b9827705ee0c3408d805a80cf05bc1bf829100ba0894123814306ee09c40c58259048a0a740548447057d01760b7806902ed016e3e0871505a90166287802e80af0e2416c4045802e05da021c09101e9005e26f8313002e0ae412085d3048a0c4c05d829304ee0b741a580eb028608bc0ba837300860bac022831d1ce6) (ReplayFast.packedGroup 6 0x2e00f837b015203bc06d806f0186002c1de802880170dec054865b0cb215cc171802901b63d0a004c0050cb5001e00280a9009a196a002c00b000a001c1858009000e03bc04c400981ca03640398116800f03bc054800b005201a400380e5000a025c0d7801900b2009a003c00b015200a4184812b00a23b54008811c800b001c002800b05e6002418680ef02da0e247d780fd015203b401480e50d0e10dc0a380c500a204fc36386bf02b2011c19b4009800a0c340e64007800a02a4005830d061605b4072838900123ebc7cd80071dd5002605e8f991ee2001e01d8030800b002c0548005000e33947cc80450076003a003c0ef001602a40148ed5035602a40058029009a024400380090775001e0058005001a02a401480e5017e004c02287d3028e031407080071b3611a2006c0a900523a4c07783ba800b03bc072800d0152002c01482f3004a0e6c185830502da01a402683b90356194c002862b01ca02a400c805d080203f4062828900a2044c6cd8a60800b3c7c0028122804b0c3407280a90016003404580250051003600680e5001602a40e4830d038203bc04c80c5013a02bc12a8221016e392a018c0730231009603a8266801b0bcc18580e501de00c2005c2f30152003403880e5086a0c3418581af009200940778433012e015400581af012e00c606280510062282a005c2050016060a02ac00d085603d418580a903920e7c07c82ef00121c1c2a4853d0ca603b431484610261009607780248093003402480ef087901260068071061a023c0e480ef0d0e0394054804901d200d2024c0a9001a01c4186808f039201ec219842b01ea10d40b686e907123dfc12680df0ca501060c68295012e0282012c43d001b0c34385800d1efe10d4215830d01da12340b6832f0b6d003600680a90ca610cc21a842b07a603bc185830d01ee009402680ef01ca0064054807b02da00d4332810d04e60e2407480c6806b03140a380b3004d009600680a90ca603bc1e980e5061a0064012810d009a03140a3805b004d009600680a90ca610d407780e5060a0c340518025011e02240dc804d02da012402b402581ce3a7c0a0400d8152194c0778433086a0f541e980e506160c3400c81c9038e00d40e08f71011e1c1c07680410a9e199408680d704ce009400681911c061a0470340418426099c07880c500e6090a009c0410025009e0138bec809703e40154047868a052201bc399046d00b667283d91dd60e8200ac1bb002a3a3c3208278805702a4007c00f049e00a40a7802b035e06341ad830107a200b408b8129010e04f2016c029005606bc007824f031a0d6c18083d101e6053c08c8121024e041c08a80eb060e29cc0818b348057053c04b8119001e025c01480e500560f44090812702760452015c24f00520c1408a8659024e048403082e50909003e0a680a9005205440d78055038a025c0148f7100c63e6c0e481150242003c7b48219010a3932007ce770f1600a40e481151ee2003c01b80e5005602b403b80c90aba00b42c0859a805b00a47b880631cc601e4726402b8dee00a47b8805f015e018c02580810056398c726802d02f60404023402b81021bcc35c86f11d7602147258e4102f6158c01581dd1dda042c0f280b50436046a02ac151035e02a4014814d012e07240e281bf022a054c0618eeb02c60f0405782c7023201f47318e431c9a04242c18055135501f6042858100fa390472580b11f1d05460548029029a072408a815101e6030c0a98135022d054e0a980851c2e049c71a41539c66049c70a41518152053e06c8028829b02a404e403181e200c4144414986a62eb20a3c0e501e100c62808030828b0cac153414384aa2cc2063c0f50882031c0b441419d7e073a04dcc1b0136308a030c0970096018471987e91c6903561b384ca80d712644b44007800e01ac06a8d6e827b026c718413b861601ca099c02f01ed04766bd80871af1039e139826701cd01ee08e807b001634da08ecc210136306202dc05100b501be037811d05023d0a095c0e50189041e0838a24811704ac04541318cca13b2096c0ed09d904ae03d80871b1d041e083810313e904960ad80c4811736440458e588237099c139809c822b045408d41219c6a021471941158786021408a411b9cb6026c72f40798aca01e208cce17010a385208bc09b010e384a08ace5d010e396a05bcba3003603c202dc0b700b5017602e805a80d301a402d410d82fa016a07fc7bf00b503ee809805a8043008402d40f58a2e016a079c16b00b503be222805a81db14c402d40e98a0a016a073c0e71cae002c6c840e780f6026c6c640e5889a016a070c0510189023e219808e8053100c01440db8892016a068cba3089a0a8a066c0cd04aa2cba022c439086a001200bc01712f603440624017802e05ac4db80db008a275a06dc0fb0ba6031206cc2071ee103560928db681a3113426f4045808a0312067cdb91b9e04bc6e340c98192026c0438e648193399c0428e6a818f10c478e40c3803e3baa05dc34506860982008c011089a01ca05cc43f1efe0b6a04ec09d010a026c72c40b380a202ca05bc5330167016400d8d96815f02bc6ee80851bbd02be043809b1bb502b60568dcb010a3732056c08701363722055c09301e102a6299805a814338cc0058d84813b395c0438e548017))) (q (q (ReplayFast.packedGroup 5 0x3dc01d80430062008401c403b80a203dc01d83911aee0fc46d4403b80a200fc35d86bd0d7e1d4c397804d083207cc00d8203142d009602780250022010c1a280568013191c1c6811f014e0064004857301b602e4015403785f600c2005c037071a002c06d8004806f00040248041035e03bc0178147009e009402683450d7e1cac06a803b021e185401b8026808303bc0178147000200641d5804f009a0d1435f872b004a035401dc03b0d220102012c0250d220152024c14b00021ba41c4868701fa017402f802f009e010c02686d30da21af436480db000a014401f824f0722037409c85f30bf2038c024405f83b60e2437480c100be018408682310bf201b2030c05f00ba1ba434380c10002013c021825f000206bc05480ef034e0f04517809f004e00442518dae80bf017437480fd0d0e00045fd80db0222014402f804f009a1b4401886c905f603ac09c405f81f61834118405d81de051a024cc4100cd00560248014806b039401a402781ca009a00bc0e5002e04aa028c0510255016e0ad812a80af0294095405581ca0332019c0e50065014e0728274809f03940ac404d98ba04aa024c2570255011e04a812a8087024c095404181ca2e2201fc0d3025500f607285da807703945c3403981ca294a018c0e5051100b60728ae2805303941394025825603940a1400b823e189c005400981b60022011c00102d9008602c82fb1c19005e0558158801302a4004401581ca032a007c0e90471002e054865a8007008c035801680030c3406d80a90cb2039400080ff0356003408680030015003631e85950055002e07a800b0152196c072800106b60ac407f81ab0266188c017802101e603a43328659007e028c2ec8a4900a616b41f78c95001a0e5c19e807b19de00540c8800f1869005663d8c99025e3232006c0a90cb2196c33e81e7091a005401440018152196400580ef000e009400680f300010036177802a800302a4005865901de00941f88007000202b40068359070e09ac00a8145042a010c016400181ea02a432c863d001603bc01280d907e2196c7bf8065091201fc01c803104fe000401e840d066604b2018c0a91e22196c11982cd001a01cc009402581ea001c054807b00523dfc21580c501e601040288489013604b200fc0a90cb1002e054887b01de007c072800a803f1f14051400b8f8a002a007c129024e3712005c0f300160a34054800f01c604cc0c685db001a033c062827506360c9415986db0d7e34440a3400f81e6002c054804f001e03fc046803f01b6012a009cda91b4604bc6d7400f831a176c0068137064a04146db8da3026a36d2006c125028d) (ReplayFast.packedGroup 3 0x1c01a801b00b22fbc7338dcb00a6011c348802c8017000c00080190d0e005401480db000200640d78477015203bc003809700a2012c6c8400381b602a407780070002002c0d7809700a2028c0018d6f000a012c0158595003d002e01180ef0002052c051800301b602a407780190002001c005800f004d002e0028001015203a4332802f01ee00746d78dab0026020c2188dac801302a407780010012008c06d8005001a001c068800f0016007a007c059028e005c01a801b07e2372a006c0ef0032029c32380b9000e00aa005c00d0219002601180ef0092002c00480db000a0004054814700a2009400785b30022)) (q (ReplayFast.packedGroup 1 0x600180db0002016c028809700b206bc019803f0176008c35d86bd008a1afc39786e5009a035451140078016000c05480ef000200f40a3802701b6) (ReplayFast.packedGroup 0 0x480ef028e03bc05180a90006001c01780db00b6001400080371b89))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23445 : (runProg 6 (evenMask 217) (s23445,get4 s23445 0) p23445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h52 h56 h64 h72 h76 h78 h80 h84 h103 h104 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23445 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4042 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1125,(R Z5097 u78 78),Z1125,Z1125⟩,⟨(R u104 Z1862 104),Z5902,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u104 Z2876 104),Z7233,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u1 Z195 1),Z4327,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R Z5273 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2219,Z6180,Z2219,Z2219⟩,(R u64 Z3216 64)⟩,⟨⟨(R u12 Z516 12),Z4550,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u84 Z1444 84),(R Z5538 u56 56),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2338 45),Z6454,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3536⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4802 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5698 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u52 (R u49 Z2578 49) 52),Z6768,(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4143 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,(R Z5129 u78 78),Z1154,Z1154⟩,⟨(R u104 Z1963 104),Z6002,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u124 Z2976 124),Z7325,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z296 u72 72),Z4388,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1332,Z5433,Z1332,Z1332⟩,⟨Z2244,Z6224,Z2244,Z2244⟩,Z3328⟩,⟨⟨(R Z563 u76 76),(R Z4608 u56 56),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1485 93),Z5572,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z6508,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3594⟩,⟨⟨Z934,(R (R Z4831 u72 72) u106 106),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5733 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R u52 (R Z2653 u20 20) 52) u56 56) u60 60),Z6890,(R (R (R u52 (R Z2653 u20 20) 52) u56 56) u60 60),(R (R (R u52 (R Z2653 u20 20) 52) u56 56) u60 60)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4176 u56 56) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R Z5155 u78 78),Z1193,Z1193⟩,⟨(R u103 Z2029 103),Z6058,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3035 124),Z7524,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4454 u56 56),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1357,Z5472,Z1357,Z1357⟩,⟨(R u45 Z2300 45),Z6278,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3399⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4686,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1501 29),Z5608,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),Z6556,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩,⟨⟨(R u84 Z1023 84),(R Z4858 u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1763 u106 106),Z5777,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2762,Z6972,Z2762,Z2762⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4219,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1229,(R (R Z5188 u56 56) u78 78),Z1229,Z1229⟩,⟨(R Z2133 u106 106),Z6122,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7701,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u65 Z452 65),Z4514,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5502,Z1400,Z1400⟩,⟨(R u109 Z2321 109),Z6406,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3465⟩,⟨⟨(R Z748 u16 16),Z4730,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5643 u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u52 (R u49 Z2525 49) 52),Z6648,(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩,Z3710⟩,⟨⟨(R u93 Z1082 93),(R Z4889 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u52 Z1826 52),(R Z5813 u56 56),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2787,Z7174,Z2787,Z2787⟩,(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4048 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1136,(R Z5110 u78 78),Z1136,Z1136⟩,⟨(R u45 Z1880 45),Z5962,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2921 113),Z7238,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z244,Z4336,Z244,Z244⟩,⟨Z1309,(R Z5281 u56 56),Z1309,Z1309⟩,⟨Z2229,Z6188,Z2229,Z2229⟩,(R Z3260 u128 128)⟩,⟨⟨Z524,(R Z4562 u106 106),Z524,Z524⟩,⟨(R u124 Z1452 124),Z5546,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6466,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3546⟩,⟨⟨(R Z907 u20 20),(R Z4807 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1593 93),(R Z5704 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),Z6811,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4151 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1161,(R (R Z5134 u56 56) u78 78),Z1161,Z1161⟩,⟨Z1975,Z6014,Z1975,Z1975⟩,⟨(R Z2997 u106 106),Z7336,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z300,Z4415,Z300,Z300⟩,⟨Z1342,Z5441,Z1342,Z1342⟩,⟨(R u12 Z2251 12),Z6246,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3351⟩,⟨⟨(R u12 Z569 12),Z4619,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1489 93),(R Z5577 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6520,Z2435,Z2435⟩,Z3614⟩,⟨⟨(R Z960 u20 20),(R Z4837 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5742,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2708 113),Z6906,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3830⟩⟩,⟨⟨⟨Z87,(R Z4186 u78 78),Z87,Z87⟩,⟨Z1198,(R Z5160 u78 78),Z1198,Z1198⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6062,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z3051,Z7584,Z3051,Z3051⟩⟩,⟨⟨Z359,Z4467,Z359,Z359⟩,⟨Z1368,(R Z5477 u56 56),Z1368,Z1368⟩,⟨(R u45 Z2306 45),Z6350,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3434⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4692,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),Z5615,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),Z6576,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3652⟩,⟨⟨(R u84 Z1032 84),(R Z4863 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1788 u39 39),(R Z5785 u56 56),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2774,Z6992,Z2774,Z2774⟩,(R (R Z3979 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4231,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R Z5218 u56 56),Z1236,Z1236⟩,⟨Z2153,Z6132,Z2153,Z2153⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7750,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z466,Z4519,Z466,Z466⟩,⟨Z1408,Z5510,Z1408,Z1408⟩,⟨(R u109 Z2325 109),Z6414,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3491⟩,⟨⟨Z776,(R (R Z4757 u72 72) u78 78),Z776,Z776⟩,⟨(R u29 Z1555 29),Z5654,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),Z6692,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3719⟩,⟨⟨Z1101,(R (R Z4894 u56 56) u72 72),Z1101,Z1101⟩,⟨Z1833,(R Z5845 u106 106),Z1833,Z1833⟩,⟨(R u103 Z2821 103),Z7178,(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4131 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1143,(R Z5116 u78 78),Z1143,Z1143⟩,⟨Z1924,Z5980,Z1924,Z1924⟩,⟨(R u113 Z2934 113),Z7246,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z261,(R Z4356 u56 56),Z261,Z261⟩,⟨Z1316,Z5305,Z1316,Z1316⟩,⟨Z2236,Z6192,Z2236,Z2236⟩,(R u64 Z3268 64)⟩,⟨⟨Z551,(R Z4576 u56 56),Z551,Z551⟩,⟨(R u29 Z1470 29),Z5554,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),Z6482,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3569⟩,⟨⟨(R u84 Z922 84),(R Z4812 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u64 Z1624 64),Z5712,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2613 113),Z6822,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4162 u78 78) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1172,(R Z5139 u78 78),Z1172,Z1172⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6030,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u124 Z3026 124),Z7353,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z314,Z4422,Z314,Z314⟩,⟨Z1348,Z5453,Z1348,Z1348⟩,⟨(R u12 Z2260 12),Z6252,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3359⟩,⟨⟨(R u12 Z579 12),(R (R Z4659 u56 56) u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1493 93),(R Z5583 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6528,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3618⟩,⟨⟨(R u84 Z970 84),(R (R Z4845 u56 56) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1723,(R Z5754 u106 106),Z1723,Z1723⟩,⟨Z2731,Z6912,Z2731,Z2731⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4198,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1203,(R (R Z5173 u78 78) u106 106),Z1203,Z1203⟩,⟨(R u104 Z2068 104),Z6074,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u124 Z3094 124),Z7614,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4474,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1380,(R (R Z5490 u56 56) u106 106),Z1380,Z1380⟩,⟨(R u109 Z2313 109),Z6362,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3454⟩,⟨⟨(R Z692 u16 16),(R Z4696 u56 56),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),Z5620,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),Z6588,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3671⟩,⟨⟨(R (R u84 Z1039 84) u116 116),(R (R Z4869 u72 72) u106 106),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1799,(R Z5800 u106 106),Z1799,Z1799⟩,⟨Z2778,Z7042,Z2778,Z2778⟩,(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4246,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1245 84),Z5237,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2159,Z6150,Z2159,Z2159⟩,Z3183⟩,⟨⟨Z478,Z4531,Z478,Z478⟩,⟨Z1412,Z5519,Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z6432,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3500⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z4763 u72 72) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1565 29),Z5671,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z6741,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3735⟩,⟨⟨Z1114,(R (R Z4900 u56 56) u72 72),Z1114,Z1114⟩,⟨(R u104 Z1845 104),Z5855,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2828,Z7204,Z2828,Z2828⟩,(R (R Z4022 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4136 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1147,(R Z5122 u78 78),Z1147,Z1147⟩,⟨(R Z1947 u40 40),Z5990,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2956,Z7309,Z2956,Z2956⟩⟩,⟨⟨Z268,Z4367,Z268,Z268⟩,⟨Z1324,Z5422,Z1324,Z1324⟩,⟨Z2240,Z6206,Z2240,Z2240⟩,Z3317⟩,⟨⟨(R Z559 u76 76),Z4588,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1476 29),(R Z5567 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2411 109),Z6496,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3578⟩,⟨⟨Z926,(R (R Z4822 u56 56) u72 72),Z926,Z926⟩,⟨(R u80 Z1646 80),Z5719,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2617 113),Z6849,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4170 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1180,(R Z5147 u78 78),Z1180,Z1180⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6050,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u124 Z3031 124),Z7490,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4442 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1353,Z5464,Z1353,Z1353⟩,⟨(R (R Z2290 u76 76) u106 106),Z6260,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3385⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4670 u106 106),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1497 93),Z5598,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2499 49),Z6544,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3635⟩,⟨⟨(R u84 Z1017 84),(R Z4853 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1759 u106 106),(R (R Z5770 u56 56) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2754,Z6927,Z2754,Z2754⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4211,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5182 u78 78),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2083,Z6108,Z2083,Z2083⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z7653,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4498 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1384,Z5497,Z1384,Z1384⟩,⟨(R u109 Z2317 109),Z6386,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3460⟩,⟨⟨Z696,(R Z4716 u56 56),Z696,Z696⟩,⟨(R u93 Z1528 93),(R Z5633 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),Z6636,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3677⟩,⟨⟨(R u29 Z1044 29),(R Z4875 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5806,Z1818,Z1818⟩,⟨Z2783,Z7084,Z2783,Z2783⟩,(R Z3999 u72 72)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4314,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u29 Z1266 29),(R Z5254 u56 56),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2210,Z6164,Z2210,Z2210⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4540 u56 56),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u12 Z1419 12),Z5527,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2334 45),Z6444,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4774 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),Z5679,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2574 u116 116),Z6755,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3756⟩,⟨⟨Z1120,(R Z5072 u78 78),Z1120,Z1120⟩,⟨(R u104 Z1851 104),(R Z5864 u56 56),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u103 Z2832 103),Z7227,(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4032 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1133,(R (R Z5098 u56 56) u78 78),Z1133,Z1133⟩,⟨(R Z1868 u116 116),Z5954,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u104 Z2882 104),Z7234,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z218,Z4330,Z218,Z218⟩,⟨(R u93 Z1293 93),Z5275,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2223,Z6182,Z2223,Z2223⟩,Z3237⟩,⟨⟨(R u12 Z518 12),Z4551,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u124 Z1446 124),Z5540,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2339 45),Z6456,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3538⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4803 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5700,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u52 (R u49 Z2579 49) 52),Z6770,(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R Z4146 u78 78),Z35,Z35⟩,⟨Z1155,(R (R Z5131 u78 78) u106 106),Z1155,Z1155⟩,⟨(R u104 Z1966 104),Z6004,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u124 Z2983 124),Z7328,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4402,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1333,Z5434,Z1333,Z1333⟩,⟨(R u12 Z2246 12),Z6228,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3333⟩,⟨⟨Z564,Z4614,Z564,Z564⟩,⟨(R u93 Z1486 93),(R Z5573 u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6514,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3595⟩,⟨⟨Z936,(R Z4832 u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5734 u56 56) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R u52 (R Z2654 u20 20) 52) u56 56) u60 60),Z6901,(R (R (R u52 (R Z2654 u20 20) 52) u56 56) u60 60),(R (R (R u52 (R Z2654 u20 20) 52) u56 56) u60 60)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1195,(R Z5156 u78 78),Z1195,Z1195⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6059,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z3038,Z7532,Z3038,Z3038⟩⟩,⟨⟨(R Z347 u72 72),(R Z4456 u56 56),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1358,(R Z5474 u106 106),Z1358,Z1358⟩,⟨(R u45 Z2302 45),Z6280,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3403⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4687,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5610 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),Z6560,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3644⟩,⟨⟨(R u84 Z1026 84),(R Z4859 u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1765,Z5778,Z1765,Z1765⟩,⟨Z2768,Z6975,Z2768,Z2768⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4226 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1231,(R (R Z5189 u56 56) u78 78),Z1231,Z1231⟩,⟨Z2144,Z6124,Z2144,Z2144⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7734,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z459,Z4515,Z459,Z459⟩,⟨Z1402,(R Z5504 u56 56),Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z6408,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩,⟨⟨(R u80 Z755 80),Z4731,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1552 u78 78),Z5645,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u52 (R u49 Z2526 49) 52),Z6674,(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩,Z3715⟩,⟨⟨Z1091,(R (R Z4890 u56 56) u72 72),Z1091,Z1091⟩,⟨Z1827,Z5816,Z1827,Z1827⟩,⟨(R (R Z2810 u39 39) u56 56),Z7175,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R Z4009 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4122 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1137,(R (R Z5111 u56 56) u78 78),Z1137,Z1137⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5964,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2927 113),Z7239,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z247,(R Z4342 u106 106),Z247,Z247⟩,⟨Z1310,Z5283,Z1310,Z1310⟩,⟨Z2230,Z6189,Z2230,Z2230⟩,(R Z3261 u128 128)⟩,⟨⟨Z525,(R Z4563 u106 106),Z525,Z525⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5547 u56 56),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2383 45),Z6468,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3547⟩,⟨⟨Z908,(R Z4808 u72 72),Z908,Z908⟩,⟨(R u93 Z1594 93),Z5708,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),Z6818,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4154 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R Z5136 u78 78),Z1167,Z1167⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6016,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2999,Z7343,Z2999,Z2999⟩⟩,⟨⟨Z303,Z4416,Z303,Z303⟩,⟨Z1343,Z5442,Z1343,Z1343⟩,⟨Z2253,Z6248,Z2253,Z2253⟩,Z3352⟩,⟨⟨(R u12 Z573 12),Z4620,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1490 93),Z5579,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u64 Z2441 64),Z6522,(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3615⟩,⟨⟨Z962,(R Z4839 u72 72),Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5743 u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2713 113),Z6907,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3843⟩⟩,⟨⟨⟨Z88,(R Z4187 u78 78),Z88,Z88⟩,⟨Z1199,(R (R Z5161 u56 56) u78 78),Z1199,Z1199⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6066,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u124 Z3081 124),Z7590,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z365,Z4468,Z365,Z365⟩,⟨Z1369,Z5479,Z1369,Z1369⟩,⟨(R u45 Z2307 45),Z6354,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3437⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4693 u56 56),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z5616,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2513 113),Z6582,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3653⟩,⟨⟨(R u84 Z1036 84),(R (R Z4864 u56 56) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1789,Z5788,Z1789,Z1789⟩,⟨Z2775,Z6994,Z2775,Z2775⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4234,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1238 84),Z5221,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2156,Z6134,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7777,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4526 u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1409,Z5511,Z1409,Z1409⟩,⟨(R u109 Z2326 109),Z6416,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3495⟩,⟨⟨(R u80 Z813 80),(R (R Z4758 u72 72) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1556 29),Z5666,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z6714,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3722⟩,⟨⟨Z1107,(R Z4896 u72 72),Z1107,Z1107⟩,⟨(R u52 Z1834 52),(R (R Z5848 u56 56) u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2822,Z7179,Z2822,Z2822⟩,(R Z4014 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4132 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1144,(R Z5117 u78 78),Z1144,Z1144⟩,⟨Z1943,Z5982,Z1943,Z1943⟩,⟨Z2942,Z7248,Z2942,Z2942⟩⟩,⟨⟨Z262,Z4362,Z262,Z262⟩,⟨Z1321,(R Z5308 u56 56),Z1321,Z1321⟩,⟨Z2237,Z6194,Z2237,Z2237⟩,(R u64 Z3274 64)⟩,⟨⟨Z555,Z4582,Z555,Z555⟩,⟨(R u29 Z1472 29),(R Z5555 u56 56),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2398 45),Z6484,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3572⟩,⟨⟨(R u84 Z923 84),(R Z4816 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1627 u16 16),(R Z5713 u56 56),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2614 113),Z6832,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4163 u78 78) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1173,(R (R Z5141 u78 78) u106 106),Z1173,Z1173⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6034,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u124 Z3028 124),Z7355,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z323 u39 39),Z4426,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1349,Z5454,Z1349,Z1349⟩,⟨(R u124 Z2274 124),Z6254,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3368⟩,⟨⟨(R u12 Z580 12),(R (R Z4660 u56 56) u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1494 93),Z5586,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6534,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3620⟩,⟨⟨(R u84 Z971 84),(R Z4848 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1735,(R Z5757 u56 56),Z1735,Z1735⟩,⟨Z2734,Z6920,Z2734,Z2734⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4202,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1204,(R (R (R Z5174 u56 56) u78 78) u106 106),Z1204,Z1204⟩,⟨(R u104 Z2070 104),Z6082,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z7636,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4479,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1381,(R Z5492 u106 106),Z1381,Z1381⟩,⟨(R u109 Z2314 109),Z6366,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3455⟩,⟨⟨(R Z693 u16 16),Z4702,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5621 u56 56),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2517 113),Z6592,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3672⟩,⟨⟨(R (R u84 Z1040 84) u116 116),(R Z4871 u72 72),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u103 Z1808 103),(R Z5801 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2780,Z7055,Z2780,Z2780⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨Z139,Z4247,Z139,Z139⟩,⟨(R Z1251 u72 72),Z5241,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2189,Z6154,Z2189,Z2189⟩,Z3201⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4534,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1413,Z5520,Z1413,Z1413⟩,⟨(R u45 Z2331 45),Z6434,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3501⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R (R Z4764 u56 56) u72 72) u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1566 29),Z5674,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2556 113),Z6748,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3737⟩,⟨⟨Z1116,(R Z4903 u72 72),Z1116,Z1116⟩,⟨Z1846,(R Z5858 u56 56),Z1846,Z1846⟩,⟨(R u103 Z2829 103),Z7208,(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R (R Z4023 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4138 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R (R Z5123 u56 56) u78 78),Z1148,Z1148⟩,⟨(R Z1948 u40 40),Z5992,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2965,Z7313,Z2965,Z2965⟩⟩,⟨⟨Z270,Z4368,Z270,Z270⟩,⟨Z1327,(R Z5427 u56 56),Z1327,Z1327⟩,⟨Z2241,Z6208,Z2241,Z2241⟩,Z3319⟩,⟨⟨(R Z560 u76 76),(R Z4594 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z5568 u56 56) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),Z6498,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3589⟩,⟨⟨Z927,(R Z4824 u72 72),Z927,Z927⟩,⟨(R u80 Z1649 80),(R Z5721 u56 56),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R u52 (R Z2650 u20 20) 52) u56 56) u60 60),Z6864,(R (R (R u52 (R Z2650 u20 20) 52) u56 56) u60 60),(R (R (R u52 (R Z2650 u20 20) 52) u56 56) u60 60)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4171 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,(R (R Z5150 u78 78) u106 106),Z1181,Z1181⟩,⟨(R u103 Z2016 103),Z6052,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3032 124),Z7494,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4443 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1354,(R Z5466 u106 106),Z1354,Z1354⟩,⟨(R u45 Z2297 45),Z6268,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3393⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4671 u106 106),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1498 93),Z5599,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),Z6550,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3637⟩,⟨⟨(R u84 Z1018 84),(R Z4854 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1760 u106 106),(R Z5772 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2755 u56 56),Z6948,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4214,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5183 u56 56) u78 78),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u45 Z2084 45),Z6114,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z7688,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4499 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1385,Z5498,Z1385,Z1385⟩,⟨(R u109 Z2318 109),Z6392,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3462⟩,⟨⟨Z724,(R Z4718 u56 56),Z724,Z724⟩,⟨(R u93 Z1530 93),(R (R Z5634 u56 56) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2522,Z6638,Z2522,Z2522⟩,Z3679⟩,⟨⟨(R u93 Z1070 93),(R (R Z4883 u72 72) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,(R Z5807 u56 56),Z1820,Z1820⟩,⟨Z2784,Z7128,Z2784,Z2784⟩,(R Z4003 u72 72)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4316,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1267 29),Z5258,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2211,Z6170,Z2211,Z2211⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4546,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u12 Z1425 12),(R Z5528 u56 56),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2335 45),Z6449,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4775 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5689 u56 56) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,Z6757,Z2575,Z2575⟩,Z3758⟩,⟨⟨Z1121,(R Z5091 u78 78),Z1121,Z1121⟩,⟨Z1853,(R Z5865 u56 56),Z1853,Z1853⟩,⟨(R u103 Z2833 103),Z7228,(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R (R Z4034 u56 56) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4046 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1134,(R Z5100 u78 78),Z1134,Z1134⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R (R Z2888 u116 116) u128 128),Z7235,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z4332,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,Z5276,Z1304,Z1304⟩,⟨Z2224,Z6184,Z2224,Z2224⟩,(R Z3258 u128 128)⟩,⟨⟨(R u12 Z519 12),Z4552,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5541,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2358 109),Z6458,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3540⟩,⟨⟨Z883,(R Z4804 u72 72),Z883,Z883⟩,⟨(R u93 Z1591 93),Z5701,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),Z6772,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4147 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,(R Z5132 u78 78),Z1158,Z1158⟩,⟨Z1967,Z6010,Z1967,Z1967⟩,⟨(R u124 Z2985 124),Z7332,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4406 u56 56),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1337,Z5438,Z1337,Z1337⟩,⟨Z2247,Z6238,Z2247,Z2247⟩,Z3337⟩,⟨⟨(R u12 Z567 12),Z4615,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1487 93),Z5575,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6516,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3602⟩,⟨⟨(R Z958 u20 20),(R Z4833 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5739 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2682 49),Z6903,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4183 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1196,(R (R Z5158 u78 78) u106 106),Z1196,Z1196⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6060,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z3043,Z7548,Z3043,Z3043⟩⟩,⟨⟨Z354,Z4462,Z354,Z354⟩,⟨Z1359,Z5475,Z1359,Z1359⟩,⟨(R u45 Z2303 45),Z6284,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3432⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4690,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z5611,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),Z6564,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3649⟩,⟨⟨(R u84 Z1027 84),(R (R Z4861 u72 72) u106 106),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1774,Z5782,Z1774,Z1774⟩,⟨Z2769,Z6985,Z2769,Z2769⟩,Z3890⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4227 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1232 84),(R Z5192 u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2150,Z6128,Z2150,Z2150⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7736,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z460 12),Z4516,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1406,(R Z5505 u56 56),Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z6410,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3488⟩,⟨⟨(R u80 Z756 80),Z4732,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1553,(R Z5648 u56 56),Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z6680,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3716⟩,⟨⟨Z1095,(R Z4892 u72 72),Z1095,Z1095⟩,⟨(R u52 Z1828 52),(R (R Z5839 u56 56) u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2815,Z7176,Z2815,Z2815⟩,(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4123 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1141,(R Z5113 u78 78),Z1141,Z1141⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5968,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2928 113),Z7241,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z249,(R Z4343 u106 106),Z249,Z249⟩,⟨Z1311,Z5284,Z1311,Z1311⟩,⟨Z2232,Z6190,Z2232,Z2232⟩,Z3263⟩,⟨⟨Z531,Z4567,Z531,Z531⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5550,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2385 45),Z6474,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3563⟩,⟨⟨(R u84 Z920 84),(R (R Z4809 u56 56) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1595 93),(R Z5710 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2591 49),Z6819,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4155 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1169,(R Z5137 u78 78),Z1169,Z1169⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6020,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z3018,Z7346,Z3018,Z3018⟩⟩,⟨⟨Z306,Z4418,Z306,Z306⟩,⟨Z1345,Z5449,Z1345,Z1345⟩,⟨(R u12 Z2255 12),Z6250,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3353⟩,⟨⟨(R u12 Z574 12),(R Z4651 u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1491 93),Z5580,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6524,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3616⟩,⟨⟨(R u84 Z967 84),(R Z4843 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5748 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2714 113),Z6908,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4188 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,(R Z5163 u78 78),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6068,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u124 Z3082 124),Z7598,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z374 u16 16),Z4470,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1374,Z5480,Z1374,Z1374⟩,⟨(R u45 Z2308 45),Z6358,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4694 u56 56),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5618 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),Z6584,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3654⟩,⟨⟨(R (R u84 Z1037 84) u116 116),(R Z4866 u72 72),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R Z1791 u39 39),(R Z5797 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2776,Z7002,Z2776,Z2776⟩,(R Z3983 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4238 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1240 84),Z5225,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2157,Z6136,Z2157,Z2157⟩,⟨Z3158,Z7778,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z472 12),(R Z4527 u106 106),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1410,Z5516,Z1410,Z1410⟩,⟨(R u109 Z2328 109),Z6424,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3496⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R (R Z4761 u72 72) u78 78) u106 106),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1557 29),Z5667,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2553 113),Z6715,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3724⟩,⟨⟨Z1108,(R Z4897 u72 72),Z1108,Z1108⟩,⟨(R u52 Z1838 52),(R (R Z5849 u56 56) u106 106),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u103 Z2823 103),Z7181,(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R Z4015 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4134 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1145,(R Z5118 u78 78),Z1145,Z1145⟩,⟨(R Z1945 u40 40),Z5984,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2946,Z7250,Z2946,Z2946⟩⟩,⟨⟨Z263,Z4364,Z263,Z263⟩,⟨Z1322,(R Z5309 u56 56),Z1322,Z1322⟩,⟨Z2238,Z6198,Z2238,Z2238⟩,(R u64 Z3280 64)⟩,⟨⟨Z556,Z4583,Z556,Z556⟩,⟨(R u29 Z1473 29),Z5557,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),Z6488,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3574⟩,⟨⟨(R u84 Z924 84),(R Z4820 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u80 Z1638 80),Z5716,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2615 113),Z6839,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4166 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1175,(R (R Z5144 u56 56) u78 78),Z1175,Z1175⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6038,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u124 Z3029 124),Z7363,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z326 u39 39),Z4430,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1350,Z5455,Z1350,Z1350⟩,⟨(R u124 Z2276 124),Z6256,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3375⟩,⟨⟨(R u12 Z581 12),(R Z4666 u106 106),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1495 93),Z5592,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),Z6536,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3632⟩,⟨⟨Z988,(R Z4849 u72 72),Z988,Z988⟩,⟨Z1736,Z5759,Z1736,Z1736⟩,⟨Z2742,Z6921,Z2742,Z2742⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4206,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1209,(R (R Z5179 u56 56) u78 78),Z1209,Z1209⟩,⟨(R u104 Z2073 104),Z6086,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z7643,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨Z406,(R Z4487 u106 106),Z406,Z406⟩,⟨Z1382,Z5494,Z1382,Z1382⟩,⟨(R u109 Z2315 109),Z6368,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3456⟩,⟨⟨(R Z694 u16 16),Z4706,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1526,Z5623,Z1526,Z1526⟩,⟨(R u113 Z2518 113),Z6596,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3674⟩,⟨⟨(R (R u84 Z1041 84) u116 116),(R (R Z4872 u56 56) u72 72),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u103 Z1809 103),(R Z5803 u56 56),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2781,Z7057,Z2781,Z2781⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨Z141,Z4250,Z141,Z141⟩,⟨Z1254,(R Z5243 u56 56),Z1254,Z1254⟩,⟨Z2197,Z6156,Z2197,Z2197⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4538 u56 56),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1414,Z5522,Z1414,Z1414⟩,⟨(R u45 Z2332 45),Z6436,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3503⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4766 u72 72) u78 78),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),(R Z5676 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),Z6752,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3738⟩,⟨⟨Z1118,(R Z5067 u78 78),Z1118,Z1118⟩,⟨Z1848,(R Z5859 u56 56),Z1848,Z1848⟩,⟨(R u103 Z2830 103),Z7216,(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4030 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4139 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1149,(R Z5125 u78 78),Z1149,Z1149⟩,⟨(R Z1950 u40 40),Z5994,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2968 u60 60),Z7321,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4370,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1328,Z5429,Z1328,Z1328⟩,⟨Z2242,Z6214,Z2242,Z2242⟩,Z3320⟩,⟨⟨(R Z561 u76 76),(R Z4595 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1483 29),(R Z5570 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6500,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3591⟩,⟨⟨Z928,(R Z4825 u72 72),Z928,Z928⟩,⟨(R Z1654 u128 128),Z5723,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u52 (R Z2651 u20 20) 52) u56 56),Z6865,(R (R u52 (R Z2651 u20 20) 52) u56 56),(R (R u52 (R Z2651 u20 20) 52) u56 56)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4174 u56 56) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1184,(R Z5152 u78 78),Z1184,Z1184⟩,⟨(R u103 Z2021 103),Z6054,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3033 124),Z7515,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z343,Z4446,Z343,Z343⟩,⟨Z1355,(R Z5469 u56 56),Z1355,Z1355⟩,⟨(R u45 Z2298 45),Z6274,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3395⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4678 u56 56),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1499 93),(R Z5601 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),Z6552,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩,⟨⟨(R u84 Z1020 84),(R (R Z4855 u56 56) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1761,(R Z5773 u106 106),Z1761,Z1761⟩,⟨(R Z2756 u56 56),Z6960,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4215,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5185 u78 78),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u109 Z2121 109),Z6118,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3105,Z7690,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z446 65),Z4506,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z5499 u56 56),Z1394,Z1394⟩,⟨(R u109 Z2319 109),Z6402,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3463⟩,⟨⟨(R Z745 u16 16),(R Z4719 u56 56),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5639 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u52 (R u49 Z2523 49) 52),Z6640,(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩,Z3707⟩,⟨⟨(R u93 Z1076 93),(R (R Z4884 u72 72) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u52 Z1821 52),Z5809,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2785,Z7130,Z2785,Z2785⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4318,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1281 93),(R Z5270 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,Z6172,Z2212,Z2212⟩,Z3209⟩,⟨⟨Z512,Z4547,Z512,Z512⟩,⟨Z1440,Z5531,Z1440,Z1440⟩,⟨(R u45 Z2336 45),Z6450,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4780 u56 56) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5694 u56 56),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u52 (R u49 Z2576 49) 52),Z6766,(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩,Z3759⟩,⟨⟨Z1122,(R Z5092 u78 78),Z1122,Z1122⟩,⟨(R u104 Z1855 104),Z5868,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2835,Z7229,Z2835,Z2835⟩,(R (R Z4035 u56 56) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4047 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1135,(R Z5101 u78 78),Z1135,Z1135⟩,⟨(R u45 Z1879 45),Z5960,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2895 49),Z7236,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4334,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,Z5279,Z1307,Z1307⟩,⟨Z2225,Z6186,Z2225,Z2225⟩,(R Z3259 u128 128)⟩,⟨⟨(R u12 Z522 12),Z4555,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u84 Z1450 84),Z5545,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2363 109),Z6460,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3545⟩,⟨⟨(R Z906 u20 20),(R (R Z4806 u72 72) u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1592 93),(R Z5703 u56 56),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),Z6809,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4150 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1160,(R Z5133 u78 78),Z1160,Z1160⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨(R u124 Z2987 124),Z7334,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4414,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1341,(R Z5439 u56 56),Z1341,Z1341⟩,⟨(R u12 Z2249 12),Z6244,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3341⟩,⟨⟨(R u12 Z568 12),Z4618,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1488 93),Z5576,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),Z6518,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3613⟩,⟨⟨(R Z959 u20 20),(R (R Z4834 u56 56) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2705,Z6905,Z2705,Z2705⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4184 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1197,(R Z5159 u78 78),Z1197,Z1197⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6061,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z3044,Z7579,Z3044,Z3044⟩⟩,⟨⟨Z356,Z4466,Z356,Z356⟩,⟨Z1360,Z5476,Z1360,Z1360⟩,⟨(R u45 Z2304 45),Z6288,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3433⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4691,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5613 u56 56),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),Z6574,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3651⟩,⟨⟨(R u84 Z1029 84),(R Z4862 u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1786 u39 39),(R Z5784 u56 56),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2771,Z6987,Z2771,Z2771⟩,(R (R Z3978 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4230,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1234 84),Z5213,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2151,Z6130,Z2151,Z2151⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7749,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z465,Z4518,Z465,Z465⟩,⟨Z1407,Z5508,Z1407,Z1407⟩,⟨(R u109 Z2324 109),Z6412,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3489⟩,⟨⟨(R u80 Z758 80),(R (R Z4755 u72 72) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),(R Z5649 u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),Z6682,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3718⟩,⟨⟨Z1096,(R Z4893 u72 72),Z1096,Z1096⟩,⟨(R u52 Z1832 52),(R (R Z5843 u56 56) u106 106),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2818,Z7177,Z2818,Z2818⟩,(R Z4011 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4130 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1142,(R Z5114 u78 78),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5974,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2933 113),Z7245,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z251,(R Z4354 u56 56),Z251,Z251⟩,⟨Z1315,(R Z5299 u56 56),Z1315,Z1315⟩,⟨Z2235,Z6191,Z2235,Z2235⟩,(R u64 Z3267 64)⟩,⟨⟨Z550,(R Z4575 u56 56),Z550,Z550⟩,⟨(R u29 Z1468 29),Z5553,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),Z6478,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3566⟩,⟨⟨(R u84 Z921 84),(R Z4811 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1606,Z5711,Z1606,Z1606⟩,⟨(R u113 Z2612 113),Z6820,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4156 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1170,(R Z5138 u78 78),Z1170,Z1170⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6024,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z3021 u60 60),Z7351,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z308,Z4420,Z308,Z308⟩,⟨Z1347,(R Z5450 u56 56),Z1347,Z1347⟩,⟨(R u12 Z2257 12),Z6251,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3357⟩,⟨⟨(R u12 Z575 12),(R (R Z4658 u56 56) u106 106),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1492 93),(R Z5582 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6526,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3617⟩,⟨⟨(R u84 Z969 84),(R Z4844 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1712,(R Z5749 u56 56),Z1712,Z1712⟩,⟨(R u113 Z2720 113),Z6910,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4194,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1201,(R Z5164 u78 78),Z1201,Z1201⟩,⟨(R u104 Z2067 104),Z6073,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u124 Z3088 124),Z7601,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4471,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1375,(R Z5489 u106 106),Z1375,Z1375⟩,⟨(R u45 Z2312 45),Z6360,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4695 u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z5619,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),Z6586,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3656⟩,⟨⟨(R (R u84 Z1038 84) u116 116),(R Z4867 u72 72),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u103 Z1796 103),(R (R Z5798 u56 56) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2777,Z7017,Z2777,Z2777⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4239 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1242,(R Z5231 u56 56),Z1242,Z1242⟩,⟨Z2158,Z6144,Z2158,Z2158⟩,(R u64 Z3169 64)⟩,⟨⟨(R u12 Z475 12),Z4530,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1411,(R Z5517 u56 56),Z1411,Z1411⟩,⟨Z2329,Z6430,Z2329,Z2329⟩,Z3498⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R (R Z4762 u72 72) u78 78),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1564 29),(R Z5668 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z6724,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3733⟩,⟨⟨Z1111,(R (R Z4899 u56 56) u72 72),Z1111,Z1111⟩,⟨(R Z1840 u40 40),(R Z5853 u56 56),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u103 Z2827 103),Z7185,(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4135 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,(R (R Z5120 u78 78) u106 106),Z1146,Z1146⟩,⟨(R Z1946 u40 40),Z5988,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2952,Z7258,Z2952,Z2952⟩⟩,⟨⟨Z267,Z4366,Z267,Z267⟩,⟨Z1323,Z5421,Z1323,Z1323⟩,⟨Z2239,Z6200,Z2239,Z2239⟩,(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩,⟨⟨Z557,Z4584,Z557,Z557⟩,⟨(R u29 Z1474 29),Z5558,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6494,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3575⟩,⟨⟨(R u84 Z925 84),(R Z4821 u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u80 Z1640 80),(R Z5718 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2616 113),Z6841,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4167 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1177,(R Z5146 u78 78),Z1177,Z1177⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6046,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u124 Z3030 124),Z7366,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z340,Z4434,Z340,Z340⟩,⟨Z1352,(R Z5460 u56 56),Z1352,Z1352⟩,⟨(R u124 Z2285 124),Z6258,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3382⟩,⟨⟨(R u12 Z585 12),(R Z4667 u106 106),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1496 93),(R Z5594 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),Z6542,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3633⟩,⟨⟨(R u84 Z1016 84),(R Z4850 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1737,Z5760,Z1737,Z1737⟩,⟨Z2752,Z6925,Z2752,Z2752⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4210,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1215,(R Z5181 u78 78),Z1215,Z1215⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6092,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7645,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z429,Z4490,Z429,Z429⟩,⟨Z1383,(R Z5495 u56 56),Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6382,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3458⟩,⟨⟨(R Z695 u16 16),(R Z4714 u56 56),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),Z5624,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),Z6634,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩,⟨⟨Z1042,(R Z4874 u72 72),Z1042,Z1042⟩,⟨Z1815,Z5805,Z1815,Z1815⟩,⟨Z2782,Z7066,Z2782,Z2782⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4251,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u29 Z1255 29),Z5248,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,Z6160,Z2198,Z2198⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4539 u56 56),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u12 Z1416 12),Z5526,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2333 45),Z6440,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3505⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R (R Z4767 u72 72) u78 78),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1568 29),Z5678,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2558 113),Z6753,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3741⟩,⟨⟨Z1119,(R (R Z5069 u56 56) u78 78),Z1119,Z1119⟩,⟨(R u104 Z1849 104),Z5862,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2831,Z7220,Z2831,Z2831⟩,(R Z4031 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4142 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1151,(R Z5126 u78 78),Z1151,Z1151⟩,⟨(R u104 Z1962 104),Z5996,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u124 Z2973 124),Z7323,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4378,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1330,Z5430,Z1330,Z1330⟩,⟨Z2243,Z6218,Z2243,Z2243⟩,Z3325⟩,⟨⟨(R Z562 u76 76),(R Z4606 u56 56),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5571 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),Z6506,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3593⟩,⟨⟨Z929,(R Z4828 u72 72),Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5724,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R u52 (R Z2652 u20 20) 52) u60 60),Z6866,(R (R u52 (R Z2652 u20 20) 52) u60 60),(R (R u52 (R Z2652 u20 20) 52) u60 60)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4175 u56 56) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,(R (R Z5153 u56 56) u78 78),Z1190,Z1190⟩,⟨(R u103 Z2022 103),Z6056,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3034 124),Z7518,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4450,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1356,Z5471,Z1356,Z1356⟩,⟨(R u45 Z2299 45),Z6276,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3397⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4679 u56 56),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1500,(R Z5604 u56 56),Z1500,Z1500⟩,⟨(R u113 Z2507 113),Z6554,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨(R u84 Z1021 84),(R Z4857 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1762 u106 106),(R Z5775 u56 56),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2757 u56 56),Z6971,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4218,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1228 84),(R Z5186 u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2122 109),Z6120,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7698,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z447 65),Z4510,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z5501,Z1396,Z1396⟩,⟨(R u109 Z2320 109),Z6404,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3464⟩,⟨⟨(R Z747 u16 16),(R Z4720 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),Z5641,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u52 (R u49 Z2524 49) 52),Z6644,(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩,Z3708⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4885 u56 56) u72 72) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R Z5812 u56 56),Z1822,Z1822⟩,⟨Z2786,Z7138,Z2786,Z2786⟩,(R Z4007 u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4326,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1287 93),Z5271,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2215,Z6178,Z2215,Z2215⟩,Z3211⟩,⟨⟨(R u12 Z515 12),Z4548,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u124 Z1443 124),Z5532,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2337 45),Z6452,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3533⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4783 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),Z5696,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u52 (R u49 Z2577 49) 52),Z6767,(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩,Z3760⟩,⟨⟨Z1124,(R Z5093 u78 78),Z1124,Z1124⟩,⟨(R u104 Z1857 104),(R Z5871 u56 56),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2869 104),Z7231,(R u104 Z2869 104),(R u104 Z2869 104)⟩,(R (R Z4036 u56 56) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23445 ok23445)
