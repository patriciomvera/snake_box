import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s36403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 101164599672846) (lf 57349)) (node (lf 15772000427) (lf 864786790463569966) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 8265042150715703230492) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 891797947900542990) (lf 7047274535) (lf 7047274535))) (node (node (lf 13356032135) (lf 3342661) (lf 91270471270436) (lf 13356032135)) (node (lf 64324987297813) (lf 954873085252239432) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965263) (lf 9298113870836938735660) (lf 7583965263) (lf 7583965263)) (node (lf 16980517101) (lf 12348489755) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182981059645083369476) (lf 3391869) (lf 129755526299716) (lf 10182981059645083369476)) (node (lf 12953526453) (lf 105563585773596) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769431) (lf 8265042165009354391606) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329300533) (lf 1130538762373087342) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12886196380) (lf 17046986878) (lf 12886196380) (lf 12886196380)) (node (lf 12819292335) (lf 117659958689846) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 9372081013107238862932) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393817) (lf 9003074032256896827400) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 1597575) (lf 3522845) (lf 9002947934765865107470) (lf 1597575)) (node (lf 846771849111306380) (lf 819754092724666420) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 8264925058224903012382) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 1130511268542185492) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020136461) (lf 3490135) (lf 108862791794726) (lf 3020136461)) (node (lf 6936804533563976614036) (lf 131954482479182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 8855256906177794457646) (lf 14430134419) (lf 14430134419)) (node (lf 69826438094895) (lf 13154607172) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447049751) (lf 10469531676) (lf 127556637229126) (lf 47832447049751)) (node (lf 1548459) (lf 10603839518) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 8265042170506912530496) (lf 680011) (lf 680011)) (node (lf 136905641074869) (lf 7231763262812585050120) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10773348927599370608674) (lf 878296495940796446) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 680003) (lf 116561655005256) (lf 680003) (lf 680003)) (node (lf 827427) (lf 891797947497889800) (lf 827427) (lf 827427)) (node (lf 136905708437736) (lf 7305577262904345001996) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 936830092259754004) (lf 4630683653)) (node (lf 131404458745999) (lf 900827140072210486) (lf 131404458745999) (lf 131404458745999)) (node (lf 13624713357) (lf 1116979577060179998) (lf 13624713357) (lf 13624713357)) (node (lf 15638257865) (lf 16845553686) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911371) (lf 3490145) (lf 891813887195267128) (lf 96217938911371)) (node (lf 93696104730989123407757334) (lf 1135023665269669972) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 9298122879135705120814) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 62129856946281) (lf 13288824902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419851398) (lf 13087719478) (lf 130855843250256) (lf 963870386419851398)) (node (lf 8389140541) (lf 123156845821996) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 9372062987713613070400) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975260759) (lf 90169080578056) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10847144907794593103878) (lf 1134993975838007326) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1130485979237498892) (lf 1925315) (lf 1925315)) (node (lf 14020088513050138345532) (lf 7674674273965792755724) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 107762206408726) (lf 2617319431)) (node (lf 925761) (lf 954868679756505152) (lf 925761) (lf 925761)) (node (lf 1062970472298741900) (lf 7379517379178834346028) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 9224444023324234301610) (lf 1062940781927301158) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 663565) (lf 3482023) (lf 8707755023276515573828) (lf 663565)) (node (lf 9076653868811560468630) (lf 1135039055815114819) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 8265042163909842763828) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506990739664) (lf 138005084799064) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10551816850382935736334) (lf 14362001475) (lf 135255768875116) (lf 10551816850382935736334)) (node (lf 16980091037) (lf 139649654702126) (lf 16980091037) (lf 16980091037)) (node (lf 1810589) (lf 1135023662652096590) (lf 1810589) (lf 1810589)) (node (lf 136905775440055) (lf 891787498916200456) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15637880999) (lf 954857684640227372) (lf 15637880999) (lf 15637880999)) (node (lf 1035937878814244998) (lf 138555109113976) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 1130537656284774412) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443547838) (lf 1107962482066653196) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 548871) (lf 3244301) (lf 8560172033800502018062) (lf 548871)) (node (lf 1417261) (lf 954870335063883822) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 9298113862040845713436) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 137998239465486) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004103) (lf 3342663) (lf 8707755005684329529380) (lf 13490004103)) (node (lf 99517816152213) (lf 1117002671837872200) (lf 99517816152213) (lf 99517816152213)) (node (lf 7584096337) (lf 9371909854331165917228) (lf 7584096337) (lf 7584096337)) (node (lf 139104127590573) (lf 936856485035114564) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339626117) (lf 3506557) (lf 936857580050448454) (lf 99516339626117)) (node (lf 1116998273120780468) (lf 117658213859356) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426865737) (lf 9371846809433940754486) (lf 66526426865737) (lf 66526426865737)) (node (lf 112434528969722038816768052) (lf 16375832692) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15033958556) (lf 878297595318222876) (lf 15033958556) (lf 15033958556)) (node (lf 17114325167) (lf 138550679928886) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 9150666042126304673878) (lf 1843297) (lf 1843297)) (node (lf 66528440164409) (lf 135249057988616) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1335443) (lf 3473695) (lf 1071934784022446094) (lf 1335443)) (node (lf 8707709974640019669132) (lf 900827139937992756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 7379517371482252951582) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 1130494776001740822) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11610988683) (lf 3277145) (lf 1062940778773020710) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 138551552344142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 8265006131814288850990) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735783) (lf 1130517868967493702) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10256777044238822162438) (lf 13087522846) (lf 134153707094086) (lf 10256777044238822162438)) (node (lf 1564843) (lf 131951999451166) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1080969471202017344) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 8707502788712033533960) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12148121765) (lf 864777994370547742) (lf 12148121765) (lf 12148121765)) (node (lf 1728707) (lf 136352864600136) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 137997836812296) (lf 942147) (lf 942147)) (node (lf 136905708339384) (lf 7305586270103599759372) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 1098959680724205588) (lf 11074084997)) (node (lf 1071961176664260750) (lf 963870386754863158) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027366541) (lf 9298122870339612098590) (lf 14027366541) (lf 14027366541)) (node (lf 136904835899593) (lf 1071946881670430756) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95667109314694) (lf 3195235) (lf 936849883469054008) (lf 95667109314694)) (node (lf 101717107859607) (lf 1008923970718318659) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 9371954891426951331886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 138002668650576) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1286299) (lf 13087801408) (lf 15570108504) (lf 1286299)) (node (lf 4094009373) (lf 139649520484396) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1135017065582280776) (lf 6510321693) (lf 6510321693)) (node (lf 69826975031351) (lf 91268592222216) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15503581351) (lf 783720904101576748) (lf 15503581351) (lf 15503581351)) (node (lf 56630687948871) (lf 123159664394326) (lf 56630687948871) (lf 56630687948871)) (node (lf 1597603) (lf 1130504670935449612) (lf 1597603) (lf 1597603)) (node (lf 1139548161054572732) (lf 7674728317161321299980) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617434119) (lf 3522875) (lf 8560226081394077073430) (lf 2617434119)) (node (lf 3691405331) (lf 1008911876090257472) (lf 3691405331) (lf 3691405331)) (node (lf 61028197523471) (lf 864785691690139692) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930661) (lf 1130537658029604902) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10134659219) (lf 3162487) (lf 936856480538820676) (lf 10134659219)) (node (lf 66524816023607) (lf 1135043453861691459) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804653068439) (lf 1008905279020580916) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443662547) (lf 1007704) (lf 16443662547) (lf 16443662547))) (node (node (lf 86441664369572064459407374) (lf 15033983072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 12080234548) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 1135024762163740750) (lf 6510338127) (lf 6510338127)) (node (lf 135805995245751) (lf 9002902895471056437256) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15637717129) (lf 1008900885470511148) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453701) (lf 8264852999531353325596) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 698139315632504846) (lf 15638241445) (lf 15638241445)) (node (lf 3260675) (lf 134149814779916) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 891790797451083790) (lf 1106053)) (node (lf 7315234829) (lf 1080959579020197934) (lf 7315234829) (lf 7315234829)) (node (lf 114912455614661) (lf 9371954881531346681884) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1071941932995690510) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3178833) (lf 11006574628) (lf 9597722763)) (node (lf 103916265447573) (lf 1144024269602144328) (lf 103916265447573) (lf 103916265447573)) (node (lf 16175079633) (lf 9298239971626505338924) (lf 16175079633) (lf 16175079633)) (node (lf 1957999) (lf 1044942876092203076) (lf 1957999) (lf 1957999))) (node (node (lf 810733704834072708) (lf 3408255) (lf 9076734941847163109446) (lf 810733704834072708)) (node (lf 516147) (lf 138548935098396) (lf 516147) (lf 516147)) (node (lf 12691900407449987481672) (lf 8265105215404137693238) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 139104664576213) (lf 16846340214) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 352291) (lf 1080971123422527516) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 116561118134336) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 9372063005305799114848) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66527500640313) (lf 7305550241306580729868) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 872488965) (lf 3195173) (lf 127552879132686) (lf 872488965)) (node (lf 7449468967) (lf 954870335466537012) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 8265006123018195828766) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 1130517865746268182) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11611119757) (lf 3473755) (lf 130853024677926) (lf 11611119757)) (node (lf 65424767508519) (lf 963886874261880899) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 9371846805035894243374) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773452463) (lf 1044943975603830854) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145171) (lf 11678277678) (lf 1071971067906162768) (lf 118209782145171)) (node (lf 2056371) (lf 95669054717996) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 9150539929242110165056) (lf 1827019) (lf 1827019)) (node (lf 9150688575524852891828) (lf 8707529810309797806088) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15369412773) (lf 107212987547678) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115941660810297348) (lf 14362001486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 9127026696) (lf 1990885) (lf 1990885)) (node (lf 2072827) (lf 9076473701182937939980) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 134150351650836) (lf 13221601413)) (node (lf 385069) (lf 1116999922186387510) (lf 385069) (lf 385069)) (node (lf 15906611397) (lf 8264925065921484406828) (lf 15906611397) (lf 15906611397)) (node (lf 16712081641) (lf 882796796832153638) (lf 16712081641) (lf 16712081641))) (node (node (lf 1006739465) (lf 3211625) (lf 12348751928) (lf 1006739465)) (node (lf 135801968418967) (lf 1135024764781297750) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 8264961099116549947444) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 1130534362313244752) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286173) (lf 639011) (lf 16509747288) (lf 1286173)) (node (lf 12953559213) (lf 109962840309806) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 9298113886230101524552) (lf 15101305045) (lf 15101305045)) (node (lf 113039213249465437307715638) (lf 7305793433487435923464) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 100617059360903) (lf 819749701120606252) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217785703672605851654) (lf 139652339056726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 1130512367516958732) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 9002902897670079692812) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 1062931982679998486) (lf 10134560903)) (node (lf 12282388627) (lf 1116998268757762112) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929465358) (lf 9298023798844391161900) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177963) (lf 1130512370469748792) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161207443) (lf 3309943) (lf 1044942872669519940) (lf 14161207443)) (node (lf 1405189058732695606) (lf 1144052854756982908) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1108007568553951382) (lf 9298113875234985246772) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16309182643) (lf 1130534363923857512) (lf 16309182643) (lf 16309182643))) (node (node (lf 12819095695) (lf 16107724912) (lf 12819095695) (lf 12819095695)) (node (lf 8523341879) (lf 131953475846196) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 1135039055815114830) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363734) (lf 8707800026287440527368) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 127554490237064) (lf 1135014320024813612) (lf 127554490237064) (lf 127554490237064)) (node (lf 48933703852103) (lf 6715425576528734748700) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 738675560569667598) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 675618015336906766) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 108861181181966) (lf 1597573)) (node (lf 130303739125925) (lf 1135002771931029550) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 7895981169550786134046) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 10403037198) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3539285) (lf 134151425392676) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 117658683621454) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 8264952088618760306734) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 1130534361507938372) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954862087519248516) (lf 3539327) (lf 1071965570348023878) (lf 954862087519248516)) (node (lf 417835) (lf 98966650126366) (lf 417835) (lf 417835)) (node (lf 1007709) (lf 8855446061760190873654) (lf 1007709) (lf 1007709)) (node (lf 139104933028053) (lf 630578720528236552) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1400995) (lf 1144000075715338268) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 136352327729216) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 698136016694919176) (lf 15101305041) (lf 15101305041)) (node (lf 136905775554793) (lf 5534689831825006821388) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 7674521155976508391444) (lf 1409392645)) (node (lf 96218744414351) (lf 1116991674574110772) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415749) (lf 9371846796239801221150) (lf 14027415749) (lf 14027415749)) (node (lf 132506789404873) (lf 1130534358420930582) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154370575) (lf 3375457) (lf 882806687940509752) (lf 3154370575)) (node (lf 93694038668630720082395158) (lf 1080980471888609364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 1116988373153202222) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144046262788374702) (lf 1071965573368102982) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 819742003734659206) (lf 12080144436) (lf 8707908152260916215888) (lf 819742003734659206)) (node (lf 9224227824150015983770) (lf 109962706092076) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 9371954901322555981888) (lf 2056403) (lf 2056403)) (node (lf 69827109511283) (lf 6789140484234552836104) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 8412526040113556504708) (lf 963877533244899358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495621) (lf 16912449614) (lf 13490495621) (lf 13490495621)) (node (lf 1990887) (lf 698136016963354636) (lf 1990887) (lf 1990887)) (node (lf 2072701) (lf 8707601870102859120652) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 828744800714293270) (lf 7231862348606289805445)) (node (lf 925743) (lf 1144021519950659638) (lf 925743) (lf 925743)) (node (lf 990906280788394124) (lf 7379508371979579588652) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7449976939) (lf 936839992360697894) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435940873) (lf 3244397) (lf 135252279214136) (lf 5435940873)) (node (lf 9076653869361651925158) (lf 1135030259721961539) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 9150449850652492824628) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990184) (lf 16846028880) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 85837127663780156267462668) (lf 14228414548) (lf 134155988795496) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 123156980039726) (lf 12685058205) (lf 12685058205)) (node (lf 1810645) (lf 9371909869724328706120) (lf 1810645) (lf 1810645)) (node (lf 140204444672231) (lf 8707745983091911983112) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12416508069) (lf 900827139401121836) (lf 12416508069) (lf 12416508069)) (node (lf 127007083520135) (lf 139653010145376) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693637) (lf 1044920335097200652) (lf 7315693637) (lf 7315693637)) (node (lf 115457101795695841518534718) (lf 8560226075896518934540) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 129752439291926) (lf 11208351879)) (node (lf 1482805) (lf 1144021520621748288) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 1008900880974069804) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726061) (lf 1130533261190987832) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004465171) (lf 3449251) (lf 13154058308) (lf 29139004465171)) (node (lf 136901614297269) (lf 94568469331996) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348821) (lf 9371954894725486215220) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 1130534364192292972) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12953313437) (lf 16644595832) (lf 12953313437) (lf 12953313437)) (node (lf 12953575607) (lf 105565330604086) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 9298167936022699835476) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957162926262) (lf 1071931485487562760) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3154485291) (lf 810743601377476654) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 8264961085922410414108) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1130504671069667342) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 90169483231246) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 7305793436785970806798) (lf 155653)) (node (lf 11745452171) (lf 900815593925050414) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 1080949679992717340) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 1130512367651176462) (lf 7986864231) (lf 7986864231))) (node (node (lf 7305658333200028598407) (lf 3162439) (lf 101166076067876) (lf 7305658333200028598407)) (node (lf 93091568025198314593337380) (lf 1080973869248479299) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192777) (lf 9371900847131911159852) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091565) (lf 16845832248) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516339626131) (lf 3416479) (lf 130855037943876) (lf 99516339626131)) (node (lf 136902151184565) (lf 109961632350236) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882121) (lf 8855337975369133785142) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329169461) (lf 15973179502) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15033680028) (lf 17046683715) (lf 15033680028) (lf 15033680028)) (node (lf 12819292319) (lf 123157516910646) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 8855446079352376918102) (lf 14967038111) (lf 14967038111)) (node (lf 66528440393785) (lf 129751499767816) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1204363) (lf 3359007) (lf 114358739402766) (lf 1204363)) (node (lf 1062952877763674276) (lf 878301994975412276) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035209) (lf 8855220868584682405918) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 1130512368053829652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887652997285959254020) (lf 3539287) (lf 936839987864404006) (lf 9887652997285959254020)) (node (lf 9002857885867424759972) (lf 136347495546947) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 9150404811357684154414) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110620845065368920025317422) (lf 13154345028) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832446984199) (lf 13087506460) (lf 9003074066341757288518) (lf 47832446984199)) (node (lf 1548443) (lf 116558836432926) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 9150485886046581620800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461525) (lf 7305550239107557474312) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10773348923200854310916) (lf 783713201077731358) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 117661166649416) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 1130512367248523272) (lf 942183) (lf 942183)) (node (lf 1121531563521933496) (lf 666609716570521612) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 8707800032884510294036) (lf 4630814725)) (node (lf 855780147877691534) (lf 100060793167926) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15906463885) (lf 8265105202209998159902) (lf 15906463885) (lf 15906463885)) (node (lf 136905372803301) (lf 882795697320525860) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96217938911367) (lf 3514795) (lf 8707755016679445807160) (lf 96217938911367)) (node (lf 93696104730988573316399126) (lf 1135023662652096579) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990909030104334484) (lf 8855446057362144362542) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7584211053) (lf 13288562758) (lf 7584211053) (lf 7584211053))) (node (node (lf 7896026205551422750854) (lf 12885426211) (lf 134154378182736) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 131952938975276) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 954873077803106376) (lf 1810525) (lf 1810525)) (node (lf 69826975260727) (lf 7674593206973476683784) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10847144912192639614982) (lf 1135014319085289502) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 47834058006599) (lf 136353669906516) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 738675560435449868) (lf 1925283) (lf 1925283)) (node (lf 114852565098911132447113276) (lf 828739303156154380) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 7674737329858134196246) (lf 4764803079)) (node (lf 1369155863667130412) (lf 954870336271843392) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 61028331806791) (lf 7896026213243641315372) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 1130533259983028262) (lf 1941613) (lf 1941613))) (node (node (lf 663561) (lf 3195253) (lf 8781541999571487998020) (lf 663561)) (node (lf 1515577) (lf 1135039060579942512) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 9150485879449511854132) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 138005219033176) (lf 1990771) (lf 1990771))) (node (node (lf 10551960965571011592206) (lf 14362894422) (lf 135256305746036) (lf 10551960965571011592206)) (node (lf 1564735) (lf 100067638165556) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 1144030862041055310) (lf 16980353181) (lf 16980353181)) (node (lf 136905775308983) (lf 8560181037701221892104) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15637733513) (lf 954870334929666092) (lf 15637733513) (lf 15637733513)) (node (lf 8486466154191170060422) (lf 139654620758136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 1130538755796418572) (lf 15906709733) (lf 15906709733)) (node (lf 1148555359906676926) (lf 9395961868) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 155659) (lf 3457297) (lf 8781532962685419290638) (lf 155659)) (node (lf 3020251173) (lf 963865983540813870) (lf 3020251173) (lf 3020251173)) (node (lf 48933703852041) (lf 9371900838335818137628) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 1044920335231418382) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004101) (lf 3359055) (lf 108862657576996) (lf 13490004101)) (node (lf 134702322573477) (lf 1135017065582231619) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078771784) (lf 8855446056262632734764) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 15906676909) (lf 107758045659163) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108525670533) (lf 3539325) (lf 8560226107782356140102) (lf 117108525670533)) (node (lf 516157) (lf 123155772080156) (lf 516157) (lf 516157)) (node (lf 66526963769417) (lf 954863182198456374) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104933028083) (lf 16846323828) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1335331) (lf 900827138327379996) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 139650191573046) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 9298239994716249522262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528306077785) (lf 5460875833932270125068) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1597587) (lf 3490079) (lf 1098956382189322254) (lf 1597587)) (node (lf 1062952877763625100) (lf 107214463942708) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044945627757707400) (lf 7896026205547059920926) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751488355205487820872) (lf 1130504671606538262) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 95118293049477) (lf 3359067) (lf 11140792358) (lf 95118293049477)) (node (lf 9002857885867424645268) (lf 139646433083459) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 9150449847353957941294) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 108857557303323) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044239291965446) (lf 11544059948) (lf 135253218738246) (lf 10256777044239291965446)) (node (lf 1564827) (lf 136350046027806) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 1116998268757852224) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 8781289765007005958152) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11611185285) (lf 900806791725080606) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 138551887888456) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1044920334828765192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905574121656) (lf 7674521151578461880332) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 13221568645) (lf 3375413) (lf 9932832788) (lf 13221568645)) (node (lf 1071961176664227982) (lf 963870381587324982) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906611409) (lf 9371909846634584522782) (lf 15906611409) (lf 15906611409)) (node (lf 16712016101) (lf 11007123492) (lf 16712016101) (lf 16712016101))) (node (node (lf 95668115988618) (lf 3228003) (lf 8781587028970692018232) (lf 95668115988618)) (node (lf 135802102669479) (lf 1080981565829988419) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 9150666020136072118318) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7584194665) (lf 1044949473161969744) (lf 7584194665) (lf 7584194665))) (node (node (lf 1302683) (lf 13423108168) (lf 15838576728) (lf 1302683)) (node (lf 8389107757) (lf 98967723868206) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 1144024264971239496) (lf 8389369941) (lf 8389369941)) (node (lf 65427854778423) (lf 7674674271766769500168) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12282290311) (lf 878297596391964716) (lf 12282290311) (lf 12282290311)) (node (lf 47834057990151) (lf 131955757547606) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 882790748511567884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139548160517701820) (lf 8707745985290935238668) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 9002947939163911618582) (lf 4764917767)) (node (lf 12282405043) (lf 1008913531800387648) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 7822284272944942678060) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930605) (lf 1130538757541249062) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 3211639) (lf 8560226106682844512324) (lf 12013707411)) (node (lf 66524816023605) (lf 1135043458626453624) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 1080962874132250676) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 2056280) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546511) (lf 16107044899) (lf 10671546511) (lf 10671546511)) (node (lf 8523358271) (lf 116560312827956) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 1144031961552699470) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323415) (lf 108860778528776) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15637880969) (lf 1080958479508570156) (lf 15637880969) (lf 15637880969)) (node (lf 48933166964805) (lf 8264925057125391384604) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 1130484879860072462) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 135249326424076) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 8560181040999756775438) (lf 1138821)) (node (lf 59926403915789) (lf 1080971124630487086) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 9372026939125384740892) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1130534357884059662) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3375445) (lf 127554355527716) (lf 11476770955)) (node (lf 134702859493557) (lf 116559171977294) (lf 134702859493557) (lf 134702859493557)) (node (lf 132506252353737) (lf 9372026947921477763116) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856897103) (lf 1062957274601717828) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 954848892909928580) (lf 3441023) (lf 114362497499206) (lf 954848892909928580)) (node (lf 516139) (lf 139648446742556) (lf 516139) (lf 516139)) (node (lf 778333) (lf 8855401025763917086774) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 5239505895649074839560) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 417827) (lf 1116982328255512604) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 117660629778496) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457315920) (lf 9372081019704308629600) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 13872496543863466164280) (lf 7674485122781442850828) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 130851414065166) (lf 1409359877)) (node (lf 7449468943) (lf 963869287243235380) (lf 7449468943) (lf 7449468943)) (node (lf 7181295691) (lf 900806792127774750) (lf 7181295691) (lf 7181295691)) (node (lf 13282196226605860044872) (lf 137998776336406) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 774704907278172292) (lf 3490139) (lf 134151559610406) (lf 774704907278172292)) (node (lf 65424767508503) (lf 1008922877850550356) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762089264516544363790356) (lf 963865983540903982) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144046262788374758) (lf 1130531063107223622) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 100615985488007) (lf 11677491246) (lf 1098992666073038928) (lf 100615985488007)) (node (lf 1400987) (lf 98967589650476) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 9298113881832055013440) (lf 2056415) (lf 2056415)) (node (lf 9298262528114529304756) (lf 81372987424776) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15369281669) (lf 954849988058832926) (lf 15369281669) (lf 15369281669)) (node (lf 11953940565910645915652) (lf 15033172046) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876163) (lf 10402988040) (lf 1876163) (lf 1876163)) (node (lf 2089211) (lf 82472767504396) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 90170020102166) (lf 11074183301)) (node (lf 7583686701) (lf 1135007172595253302) (lf 7583686701) (lf 7583686701)) (node (lf 14832672909) (lf 8855220876281263800364) (lf 14832672909) (lf 14832672909)) (node (lf 16175145161) (lf 1130511269750145062) (lf 16175145161) (lf 16175145161))) (node (node (lf 122893) (lf 3260777) (lf 129754720993336) (lf 122893)) (node (lf 135802505322663) (lf 1135024762163740739) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 7379562419573154644020) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107217) (lf 1130537660848177232) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10478020865789331144716) (lf 1335374) (lf 9003074085033454960744) (lf 10478020865789331144716)) (node (lf 12953559197) (lf 11677581358) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 8265105225299742343240) (lf 1843421) (lf 1843421)) (node (lf 140204444672243) (lf 7674728314962298044424) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 127005875364007) (lf 864785697394393132) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 131956428636256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1130517865075179532) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529086) (lf 9076689873965052117004) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 10067050518) (lf 11208302727)) (node (lf 16308953267) (lf 1135012667535679552) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929432590) (lf 900814488709169196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 1130517868027969592) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161436819) (lf 3342711) (lf 1062957271447437380) (lf 14161436819)) (node (lf 1405189058732695604) (lf 1144052852273938499) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1108003719927611542) (lf 8265105214304626065460) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14966579343) (lf 16643981347) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 136351522422836) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 1144046255204073550) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968363702) (lf 114358336749576) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127555698213000) (lf 1144008874291871788) (lf 127555698213000) (lf 127555698213000)) (node (lf 57729796874311) (lf 8264952078723155656732) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 747682759824424974) (lf 16443547813) (lf 16443547813)) (node (lf 3416479) (lf 8707538820807587446798) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 936826793724870670) (lf 1138823)) (node (lf 130303739125901) (lf 1135014320159031342) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 8264916051025648255006) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 16845488142) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3359063) (lf 101166210285606) (lf 1155085)) (node (lf 103915996881045) (lf 117653516173379) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 7379517380278345973806) (lf 16309199059) (lf 16309199059)) (node (lf 69826438324303) (lf 1130537660042870852) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1237015) (lf 1335363) (lf 1098987168514900038) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 100066161770526) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 9150593966940080570422) (lf 761883) (lf 761883)) (node (lf 139104933028021) (lf 76974940848136) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1466531) (lf 1144021518205829148) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 138551351017536) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 698140414741495816) (lf 123709958095056) (lf 123709958095056)) (node (lf 136905775554745) (lf 6051198665889813790732) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 107762072190996) (lf 2483134469)) (node (lf 131403384971431) (lf 1144013272338382900) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906513099) (lf 963857187447881758) (lf 15906513099) (lf 15906513099)) (node (lf 16175145191) (lf 1130537656955863062) (lf 16175145191) (lf 16175145191))) (node (node (lf 5301854223) (lf 3408225) (lf 8707746009480191049784) (lf 5301854223)) (node (lf 93696104730989123407855654) (lf 1117009266760155220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319253) (lf 8855392014166615818286) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144046262788341934) (lf 1130534361642156102) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 963857191810515078) (lf 13087703092) (lf 127557308317776) (lf 963857191810515078)) (node (lf 1548349) (lf 11543363628) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 9150666030031676768320) (lf 1728667) (lf 1728667)) (node (lf 69827109511255) (lf 7305649318299359805448) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1368103) (lf 1080971123556745246) (lf 1368103) (lf 1368103)) (node (lf 15369674949) (lf 17046683726) (lf 15369674949) (lf 15369674949)) (node (lf 1892547) (lf 1130481581190922252) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675347548) (lf 90169349013516) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1105927) (lf 3522871) (lf 9076626829067826954262) (lf 1105927)) (node (lf 532525) (lf 900827140743299136) (lf 532525) (lf 532525)) (node (lf 1062963874826322060) (lf 810742496161595436) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040960235) (lf 1130517866820010022) (lf 16040960235) (lf 16040960235))) (node (node (lf 663567) (lf 3211631) (lf 7674737355146901635140) (lf 663567)) (node (lf 9076653869361651925142) (lf 1135030264486920288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 9298023803242437673012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587536) (lf 127553751547992) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537312397) (lf 14227767363) (lf 135255500439656) (lf 10537312397)) (node (lf 16980091061) (lf 131953073193006) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 9150593976835685220424) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672215) (lf 8781532959386884407304) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11208532105) (lf 94568939372588) (lf 11208532105) (lf 11208532105)) (node (lf 127008023044231) (lf 136355548954736) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 1130531059214909452) (lf 7315693605) (lf 7315693605)) (node (lf 140204310388959) (lf 114358605185036) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 130851950936086) (lf 13355835527)) (node (lf 31339638464533) (lf 109956397858883) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465225) (lf 1080958476085739564) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091621) (lf 1130534360702631992) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190509587) (lf 3187075) (lf 8707908145663846449220) (lf 46731190509587)) (node (lf 12953526455) (lf 95667980976156) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 7379562420672666271798) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727597867093) (lf 1130537662727225452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15100797085) (lf 16912769148) (lf 15100797085) (lf 15100797085)) (node (lf 12953575599) (lf 109963377180726) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 9150666041026793046100) (lf 15101321431) (lf 15101321431)) (node (lf 9372058511608756486326) (lf 9127526408) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 90068884478223274941366282) (lf 878300895061114926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259986953) (lf 9150404801462079504412) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 882790748645785614) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 91268994875406) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 7674728318260832927758) (lf 548869)) (node (lf 15772016811) (lf 900827139535339566) (lf 15772016811) (lf 15772016811)) (node (lf 48933166948361) (lf 1116978477548552220) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 936833944174329870) (lf 7449927751) (lf 7449927751))) (node (node (lf 1122313) (lf 3211591) (lf 8707745998485074772004) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 1080973874818842696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 8265105209906579554348) (lf 6510223433) (lf 6510223433)) (node (lf 16175177901) (lf 891820488761327684) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670547) (lf 3441021) (lf 134153572876356) (lf 117108525670547)) (node (lf 16711622837) (lf 10469621788) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332425) (lf 9150485880549023481910) (lf 53332287332425) (lf 53332287332425)) (node (lf 112434676557187077582389332) (lf 16846274670) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 123158188507292) (lf 17047249022) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325175) (lf 131953610063926) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 9150593984532266614870) (lf 17114587295) (lf 17114587295)) (node (lf 66528440295513) (lf 130851011411976) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1335435) (lf 3408159) (lf 1044913185855569934) (lf 1335435)) (node (lf 1062944631225090188) (lf 864790088998453300) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044949476249747652) (lf 9150368773764572102686) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908841) (lf 1130538756333289492) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 3178841) (lf 8781587019075087368230) (lf 95118293049483)) (node (lf 9002857885867424759956) (lf 136352529055822) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 9371765740242601426990) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 16845930564) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10256632915856606773254) (lf 10940039198) (lf 129755660517446) (lf 10256632915856606773254)) (node (lf 2056381) (lf 117658348077086) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 954868679756595264) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 7674485120582419595272) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10773348927598900822020) (lf 878297595452440606) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 123158724870216) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 936833943771676680) (lf 843843) (lf 843843)) (node (lf 136905708437688) (lf 8707529812508821061644) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 114359142055956) (lf 9463472261)) (node (lf 1071961176664260774) (lf 107214598160438) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832771269) (lf 8855401012569777553438) (lf 14832771269) (lf 14832771269)) (node (lf 132506789388489) (lf 1062939682415673380) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 783713206178758790) (lf 3539297) (lf 9076689898154307928120) (lf 783713206178758790)) (node (lf 135802102669491) (lf 1135023667417153620) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364884) (lf 9150593962542034059310) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856913489) (lf 16845946950) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 237595) (lf 12886237248) (lf 135253889826896) (lf 237595)) (node (lf 4094074909) (lf 136350985551916) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 1080973869248528456) (lf 6510321749) (lf 6510321749)) (node (lf 69826975162455) (lf 747672310840082440) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12282355879) (lf 1144001175226966046) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 138552693194836) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990851) (lf 747682759690207244) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703836) (lf 8707691942095406694412) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 108861718052886) (lf 2617368583)) (node (lf 1466419) (lf 963875879145463872) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 8264961094718503436332) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930667) (lf 1071947981182058534) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1225023080049508360) (lf 3277173) (lf 9002902928456405270596) (lf 1225023080049508360)) (node (lf 35737953558581) (lf 1144046255204073539) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 9298059832039456702516) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 720923) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399830) (lf 15033172003) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 105565196386356) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1008923970718318670) (lf 1826911) (lf 1826911)) (node (lf 140204310421719) (lf 8707754990291166740488) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12416491657) (lf 963864889196724268) (lf 12416491657) (lf 12416491657)) (node (lf 1035945575395639430) (lf 139654889193596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 10403020812) (lf 16443580645) (lf 16443580645)) (node (lf 9408965512754617893054) (lf 127552744914956) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548883) (lf 3522833) (lf 107761669537806) (lf 548883)) (node (lf 3020201997) (lf 1008901984982138926) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874249) (lf 9150548916650155622428) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1130531059349127182) (lf 6912794663) (lf 6912794663))) (node (node (lf 109960357789828) (lf 3408207) (lf 114360215797796) (lf 109960357789828)) (node (lf 134702322573461) (lf 1135017070347386952) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206729) (lf 9150593961442522431532) (lf 15101206729) (lf 15101206729)) (node (lf 16980484269) (lf 107762542116932) (lf 16980484269) (lf 16980484269))) (node (node (lf 117110136348821) (lf 3359103) (lf 8781587036667273412678) (lf 117110136348821)) (node (lf 499739) (lf 131951865233436) (lf 499739) (lf 499739)) (node (lf 12691900407449987498068) (lf 1008906378532208694) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905641320661) (lf 16509747227) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 303139) (lf 107212853329948) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 9372026971011221946454) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528306077753) (lf 5534662810227242549260) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 1107963581578280974) (lf 7158066364012550996100)) (node (lf 1433647) (lf 954862087988478004) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747592) (lf 8264961087021922041886) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13282196226605860044900) (lf 1130511268676403222) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10537246853) (lf 3391835) (lf 8707908129171172032550) (lf 10537246853)) (node (lf 1499191) (lf 139651063988302) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 9298023799943902789678) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735727) (lf 108862053744710) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488019) (lf 11543273516) (lf 1044949469739286608) (lf 100615985488019)) (node (lf 2056383) (lf 138549069316126) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 1135012667535769664) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 9002650693891923230728) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15369347237) (lf 900827138461597726) (lf 15369347237) (lf 15369347237)) (node (lf 11953940565910847266882) (lf 139651399532616) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892581) (lf 1062934733338279944) (lf 1892581) (lf 1892581)) (node (lf 1024123) (lf 675616915825278988) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 8707908119275567382548) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 1080963977066709046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832771213) (lf 7084333445201925619756) (lf 14832771213) (lf 14832771213)) (node (lf 15638241481) (lf 16845668388) (lf 15638241481) (lf 15638241481))) (node (node (lf 95668115988614) (lf 3309923) (lf 114361557975096) (lf 95668115988614)) (node (lf 135802102669463) (lf 1117010366271782998) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 9372080992216517935150) (lf 1761367) (lf 1761367)) (node (lf 7584194641) (lf 1130533262801600592) (lf 7584194641) (lf 7584194641))) (node (node (lf 1269907) (lf 13422362691) (lf 15972810840) (lf 1269907)) (node (lf 8389107741) (lf 100067235512366) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 7896161336625625464904) (lf 6241820701) (lf 6241820701)) (node (lf 113039213253971786519593014) (lf 828737104132898824) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 15503646887) (lf 810742501865848876) (lf 15503646887) (lf 15503646887)) (node (lf 56630151012359) (lf 136353804124246) (lf 56630151012359) (lf 56630151012359)) (node (lf 1876069) (lf 1130511268005314572) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 7674737324360576057356) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 9076734915458884042774) (lf 4765048839)) (node (lf 12148170899) (lf 1080969474624847936) (lf 12148170899) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 8855301941074556616748) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429734148749317144620) (lf 16845684774) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14161191059) (lf 3252619) (lf 9002947964452679057476) (lf 14161191059)) (node (lf 11511308769138242404404) (lf 1144050655733727352) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1108007568553951430) (lf 8265096207105371308084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880275) (lf 1062977065811017832) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095703) (lf 16107462768) (lf 12819095703) (lf 12819095703)) (node (lf 4228309039) (lf 117659824472116) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 1144037459110920270) (lf 6510338079) (lf 6510338079)) (node (lf 140204310323383) (lf 936823495189987336) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 101166211170440) (lf 1116987276527599660) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259987013) (lf 9297942725255005323292) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 698140415144149006) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 7305586271203111387150) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 8707754993589701623822) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 1116988376039227438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 110514274869385) (lf 9298275991627431346204) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1130537656418992142) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3391829) (lf 129753378816036) (lf 11476787339)) (node (lf 101716973625493) (lf 116553870327875) (lf 101716973625493) (lf 101716973625493)) (node (lf 131956429430984) (lf 9298276000423524368428) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826572574799) (lf 1130533261996294212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087519248530) (lf 3473791) (lf 1044943972181147718) (lf 954862087519248530)) (node (lf 516123) (lf 94568603549726) (lf 516123) (lf 516123)) (node (lf 761939) (lf 9150548930943806783542) (lf 761939) (lf 761939)) (node (lf 134706483601589) (lf 5460866824533992112136) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1351843) (lf 1116999920441557020) (lf 1351843) (lf 1351843)) (node (lf 12953559225) (lf 123158187999296) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401323098192) (lf 9298276037806919712880) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 13872496543863466033208) (lf 639588118806249484) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 134149948997646) (lf 2483101701)) (node (lf 61026049810471) (lf 963869282075697204) (lf 61026049810471) (lf 61026049810471)) (node (lf 1925323) (lf 8855337962174994251806) (lf 1925323) (lf 1925323)) (node (lf 13282196226605860028488) (lf 1130531059885998102) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1171471) (lf 3539291) (lf 7305793459875714990136) (lf 1171471)) (node (lf 65424633258007) (lf 1080980469741125716) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 1008901980485697582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017710) (lf 1062958374113345606) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171532423) (lf 13087653934) (lf 1107999865461997648) (lf 118208171532423)) (node (lf 2056363) (lf 100067101294636) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 8855446067257749012544) (lf 1826971) (lf 1826971)) (node (lf 9298276040562678857908) (lf 8707538817509052563464) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99517413499013) (lf 954870333990141982) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295834821) (lf 16107044942) (lf 14295834821) (lf 14295834821)) (node (lf 1876131) (lf 9127813128) (lf 1876131) (lf 1876131)) (node (lf 2056435) (lf 7305649320498383061004) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 91269531746326) (lf 13221666949)) (node (lf 532527) (lf 1135007169977540662) (lf 532527) (lf 532527)) (node (lf 15906414733) (lf 9150368781461153497132) (lf 15906414733) (lf 15906414733)) (node (lf 16712016073) (lf 891803996086911014) (lf 16712016073) (lf 16712016073))) (node (node (lf 5435940877) (lf 3309929) (lf 130854232637496) (lf 5435940877)) (node (lf 135801968320663) (lf 1135024766928781398) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 7822284277342989189172) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507192074449) (lf 1130538760359821392) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478164998020038606868) (lf 639043) (lf 129757942218856) (lf 10478164998020038606868)) (node (lf 16980123837) (lf 116559910174766) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 9150548940839411433544) (lf 16980386013) (lf 16980386013)) (node (lf 136905775538391) (lf 882780299661443080) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 127005338427527) (lf 878307491996762156) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023060679) (lf 136354475212896) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 85221547114508) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902398014) (lf 108861046964236) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 8707908120375079010326) (lf 13355786375)) (node (lf 16308920467) (lf 1135014321366990912) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644899552838074382) (lf 9371846803936382615596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484331) (lf 138001058037816) (lf 16980484331) (lf 16980484331))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 1071964470836396100) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 1144052856904466556) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 9150593965840568942644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 15570526312) (lf 2007157) (lf 2007157))) (node (node (lf 122606218043535) (lf 16644333688) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 138550545711156) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 1135043453861691470) (lf 8523604047) (lf 8523604047)) (node (lf 9372063017957968232630) (lf 1044909887320686600) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 127555698196616) (lf 1144008871808360492) (lf 127555698196616) (lf 127555698196616)) (node (lf 44535120453641) (lf 9297969746852769595420) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 1130494775464869902) (lf 15369543845) (lf 15369543845)) (node (lf 3449251) (lf 9076473702282449567758) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 8560226076996030562318) (lf 1204359)) (node (lf 130304812884133) (lf 1144021519413788718) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 6715398556030482104350) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 1130485979774369812) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946263563) (lf 3408215) (lf 107763280150566) (lf 1946263563)) (node (lf 134702859460773) (lf 117660831105102) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 7896026214343152943150) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324271) (lf 1130538759554515012) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47830836371475) (lf 116561319460899) (lf 1107994367903858758) (lf 47830836371475)) (node (lf 1564861) (lf 105563719991326) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 9371954895824997842998) (lf 778323) (lf 778323)) (node (lf 136905641205973) (lf 6051171642093026263048) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1351717) (lf 774708756708950046) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 139650862661696) (lf 581699) (lf 581699)) (node (lf 843877) (lf 747682759421771784) (lf 843877) (lf 843877)) (node (lf 136905775456441) (lf 6124985642184786214924) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 7674737328758622568468) (lf 4630618117)) (node (lf 131403384971407) (lf 864791194952532022) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027415693) (lf 1008893184392675358) (lf 14027415693) (lf 14027415693)) (node (lf 136904835915977) (lf 1130538756467507222) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5301985295) (lf 3440993) (lf 107764488110136) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 1117009263874179139) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 9298113871936450363438) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144045712696983726) (lf 1130537660177088582) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386419851410) (lf 12215148598) (lf 129756331606096) (lf 963870386419851410)) (node (lf 4362575925) (lf 116559775957036) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 9298239982621621616704) (lf 2056395) (lf 2056395)) (node (lf 69827109511223) (lf 738665111585325064) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10846928735012479320070) (lf 1116979577060089886) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295801989) (lf 117661971955796) (lf 14295801989) (lf 14295801989)) (node (lf 1892515) (lf 698139315498287116) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347516) (lf 747674509863337996) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1006706695) (lf 3178809) (lf 101165136543766) (lf 1006706695)) (node (lf 7583834157) (lf 105558351306816) (lf 7583834157) (lf 7583834157)) (node (lf 1062970472298791052) (lf 7822230229749414133804) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040943819) (lf 137999850078246) (lf 16040943819) (lf 16040943819))) (node (node (lf 106505) (lf 3244399) (lf 891820484265033796) (lf 106505)) (node (lf 9076626847213796245654) (lf 1144037459110920259) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 7822320306140008218676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507124990160) (lf 138004547862616) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 8117414155484147122316) (lf 14228676692) (lf 130857722298476) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 136351119769646) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 9371954905720602493000) (lf 14832803997) (lf 14832803997)) (node (lf 140204444672183) (lf 107761266884616) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15637733541) (lf 107213927071788) (lf 15637733541) (lf 15637733541)) (node (lf 1035945575462789314) (lf 138554572243056) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 1062934733606715404) (lf 7852564549) (lf 7852564549)) (node (lf 1148555360443678942) (lf 1044912086343942156) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 134150485868566) (lf 11208417415)) (node (lf 64325255864357) (lf 109964249645128) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192783) (lf 1116987273641574444) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 1130537659237564472) (lf 16175177957) (lf 16175177957))) (node (node (lf 29139004465157) (lf 3219847) (lf 127556503011396) (lf 29139004465157)) (node (lf 136902151184567) (lf 98966515908636) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 8265006136212335362102) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727597867061) (lf 15838961772) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15101075615) (lf 16912449603) (lf 15101075615) (lf 15101075615)) (node (lf 12953575583) (lf 12214452278) (lf 12953575583) (lf 12953575583)) (node (lf 17114603743) (lf 9298239993616737894484) (lf 17114603743) (lf 17114603743)) (node (lf 2039929) (lf 8707908112678497615880) (lf 2039929) (lf 2039929))) (node (node (lf 11745468587) (lf 819750800632234030) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 8265006121918684200988) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 1130511268139532302) (lf 7986815079) (lf 7986815079)) (node (lf 3383707) (lf 7674674275065304383502) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 3195149) (lf 882783598196326414) (lf 155655)) (node (lf 8633859947400709554314) (lf 107214061289518) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 1134992876326469660) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 85221681332238) (lf 7449927719) (lf 7449927719))) (node (node (lf 1188989884648439812) (lf 3293511) (lf 107763145932836) (lf 1188989884648439812)) (node (lf 101716973740197) (lf 1117002669690388552) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965257) (lf 9150548925446248644652) (lf 7583965257) (lf 7583965257)) (node (lf 16980484325) (lf 1130512371275055172) (lf 16980484325) (lf 16980484325))) (node (node (lf 117110136283283) (lf 3473789) (lf 135253084520516) (lf 117110136283283)) (node (lf 16711688377) (lf 116558702215196) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769429) (lf 9298059833138968330294) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434676557187077582389300) (lf 1130538762775740532) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15033958558) (lf 774708756574732316) (lf 15033958558) (lf 15033958558)) (node (lf 12819226783) (lf 136351656640566) (lf 12819226783) (lf 12819226783)) (node (lf 1144037465621446814) (lf 9371954913417183887446) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 66528440295481) (lf 134149546344456) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1597579) (lf 3440927) (lf 1062927584633487374) (lf 1597579)) (node (lf 1062952877763674252) (lf 900818892459933748) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 936859236700815496) (lf 7896017198347805163550) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454243913) (lf 16845537300) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10537246859) (lf 3211609) (lf 114360350015526) (lf 10537246859)) (node (lf 9002839869819446395028) (lf 138546787237955) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133264076869) (lf 7822284274044454305838) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192090799) (lf 936857584546742342) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777044239291965458) (lf 10603749406) (lf 130855172161606) (lf 10256777044239291965458)) (node (lf 1564851) (lf 123155906297886) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 1008911876090347584) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 639585919782993928) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274414894044026257412) (lf 819744752982736926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 131954818023496) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 85221278679048) (lf 942187) (lf 942187)) (node (lf 1121531563521933496) (lf 6051207673089068548108) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 1062930883168370708) (lf 10000343173)) (node (lf 1071952929991475342) (lf 954863182198366262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906513093) (lf 9150548917749667250206) (lf 15906513093) (lf 15906513093)) (node (lf 16175145189) (lf 1130533259848810532) (lf 16175145189) (lf 16175145189))) (node (node (lf 86871016292486) (lf 3162467) (lf 108863999754296) (lf 86871016292486)) (node (lf 135802505339063) (lf 1144030862041055299) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098995421161226388) (lf 9298167915131978907694) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7584211049) (lf 114359611883600) (lf 7584211049) (lf 7584211049))) (node (node (lf 253979) (lf 12885450816) (lf 1062977062656868440) (lf 253979)) (node (lf 8389107765) (lf 138550008840236) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1117002666804363336) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162423) (lf 8707610875103090622472) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 11745419399) (lf 1144021518340046878) (lf 11745419399) (lf 11745419399)) (node (lf 47833655336967) (lf 139652204838996) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990819) (lf 828747552983023628) (lf 1990819) (lf 1990819)) (node (lf 1139548161054703804) (lf 101164465455116) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4764852231) (lf 3506491) (lf 936831191771381782) (lf 4764852231)) (node (lf 3691421747) (lf 1008911880586788928) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806735) (lf 7379562415175108132908) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478765) (lf 1130534359494672422) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1543675923) (lf 3309941) (lf 108864805060676) (lf 1543675923)) (node (lf 66524279136309) (lf 1135043456478969976) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976533143) (lf 954862082686828596) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896691) (lf 1269848) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399822) (lf 15033172035) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 109963242962996) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1080981565829988430) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421687) (lf 8781541966586139164680) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15637880997) (lf 963864884029186092) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 6641539521041959993372) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 16845471756) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 129751768203276) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 7674737325460087685134) (lf 77978150488493595035746308)) (node (lf 7315234853) (lf 1008901980485607470) (lf 7315234853) (lf 7315234853)) (node (lf 57730333745161) (lf 9150593952646429409308) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 1062934733740933134) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3457359) (lf 1062939679261392932) (lf 1006739467)) (node (lf 103916265447589) (lf 1144024267454660680) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948553) (lf 9150666019036560490540) (lf 16174948553) (lf 16174948553)) (node (lf 9298240007368016167084) (lf 138001863344196) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283269) (lf 3383707) (lf 9002947965552190685254) (lf 117110136283269)) (node (lf 1007677) (lf 136349911810076) (lf 1007677) (lf 1007677)) (node (lf 12691900403601495457864) (lf 1080963973643878454) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905641320629) (lf 16510050422) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 319523) (lf 954870333855924252) (lf 319523) (lf 319523)) (node (lf 4362575929) (lf 12885540928) (lf 4362575929) (lf 4362575929)) (node (lf 1585320401457348696) (lf 9298276029010826690656) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528305946681) (lf 6789041407241773760524) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1089541) (lf 3178789) (lf 9530179598) (lf 1089541)) (node (lf 3154436111) (lf 954862082686738484) (lf 3154436111) (lf 3154436111)) (node (lf 1044949476249731208) (lf 9150404802561591132190) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282160193960349040712) (lf 1130512368188047382) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11610988677) (lf 3440987) (lf 127554489745446) (lf 11610988677)) (node (lf 31339772698647) (lf 963886879429279828) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 8855337970971087274030) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 138001997561926) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118208171532435) (lf 13087637548) (lf 1062963868517204048) (lf 118208171532435)) (node (lf 1466539) (lf 139648580960286) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 8855392024062220468288) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618382004) (lf 78074452492296) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12148056197) (lf 86866653634590) (lf 12148056197) (lf 12148056197)) (node (lf 11953940559313576148996) (lf 14227767374) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925349) (lf 1130533257969762312) (lf 1925349) (lf 1925349)) (node (lf 1040507) (lf 9002686724887965515788) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 127553281785876) (lf 11074117765)) (node (lf 4362461229) (lf 1116992774085738550) (lf 4362461229) (lf 4362461229)) (node (lf 15906513037) (lf 783720898397323308) (lf 15906513037) (lf 15906513037)) (node (lf 136905372803273) (lf 1130504672680280102) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 783713206178758790) (lf 3178857) (lf 1107986671322464312) (lf 783713206178758790)) (node (lf 135801968418983) (lf 1117010363385823299) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 7379517383576880857140) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161873) (lf 1071971070926241872) (lf 7584161873) (lf 7584161873))) (node (node (lf 1269899) (lf 13423370312) (lf 16375513176) (lf 1269899)) (node (lf 12953559221) (lf 105564793733166) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 8855392028460266979400) (lf 8389369885) (lf 8389369885)) (node (lf 113038991888536552793096246) (lf 101164197019656) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15503515783) (lf 878300894926897196) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821735768226848834) (lf 138552827412566) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 891797947766325260) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 891789697939456012) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 114359276273686) (lf 9597689991)) (node (lf 16308936883) (lf 1080969471201927232) (lf 16308936883) (lf 16308936883)) (node (lf 100949364581849158054887438) (lf 9150449846254446313516) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104396091627) (lf 1130511270958104632) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013723795) (lf 3277175) (lf 114362363281476) (lf 12013723795)) (node (lf 1405189058262908980) (lf 1144050657881211000) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 999917328870719638) (lf 8855392017465150701620) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880243) (lf 1130533264412213352) (lf 16577880243) (lf 16577880243))) (node (node (lf 14966579351) (lf 16107044931) (lf 14966579351) (lf 14966579351)) (node (lf 4228309023) (lf 123157382692916) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 1117024657037197390) (lf 6376054863) (lf 6376054863)) (node (lf 140204310192311) (lf 8560226073697495678984) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127555698213028) (lf 1135001675037114412) (lf 127555698213028) (lf 127555698213028)) (node (lf 40136939708425) (lf 9371729701549977747484) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1130485979371716622) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 7674521152677973508110) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3293463) (lf 9076689875064563744782) (lf 1335429)) (node (lf 95119232770189) (lf 1135002774548742190) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 6420241643651337650206) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 1130538755930636302) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 3424597) (lf 130852890460196) (lf 13624270987)) (node (lf 134702591025317) (lf 116561319460942) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 9372062976718496792620) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574767) (lf 1071964473856475204) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087049461892) (lf 3506559) (lf 1062958370959065158) (lf 954862087049461892)) (node (lf 1007679) (lf 95668115193886) (lf 1007679) (lf 1007679)) (node (lf 761931) (lf 9371909859828724056118) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 7674476113383164837896) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1368227) (lf 1135014318951071772) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 131954281152576) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321425) (lf 698134917183275016) (lf 15101321425) (lf 15101321425)) (node (lf 13872496542763149099064) (lf 78074720927756) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 135249460641806) (lf 4630585349)) (node (lf 61026049777679) (lf 1008913530995081268) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663115) (lf 9298059819944828796958) (lf 1663115) (lf 1663115)) (node (lf 136905372803303) (lf 1130533258909286422) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5301723143) (lf 3318163) (lf 7674728341350577111096) (lf 5301723143)) (node (lf 65424633159703) (lf 1080980466318344259) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 1080959575597367342) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317913796782) (lf 1130533262130511942) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782210711) (lf 12080930868) (lf 13959364688) (lf 118209782210711)) (node (lf 2056347) (lf 105564659515436) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 9150593972437638709312) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 82472499068936) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 963857187447791646) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369576645) (lf 16643981390) (lf 15369576645) (lf 15369576645)) (node (lf 1925351) (lf 16845438984) (lf 1925351) (lf 1925351)) (node (lf 2056427) (lf 738667310608580620) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 7305739397988488773654) (lf 13221798021)) (node (lf 7583834159) (lf 1144014371850010678) (lf 7583834159) (lf 7583834159)) (node (lf 1062970472298791108) (lf 7084360466799689891884) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9150666052579048063176) (lf 1130512369261789222) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 122889) (lf 3342697) (lf 134152767569976) (lf 122889)) (node (lf 7010591510958326464662) (lf 1144031961552699459) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 8265006135112823734324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587536) (lf 13959913552) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478164998020038606860) (lf 1597518) (lf 130857453863016) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 117659421818926) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 9298122893429356281928) (lf 15101304989) (lf 15101304989)) (node (lf 136905775538359) (lf 8560172030501967134728) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8486322024707295297670) (lf 900814494413422636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 138553498501216) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 137998105247756) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544365527102) (lf 936825694213242892) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 127553416003606) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 1144019866924638272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 954857684640317484) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 1130531062167699512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 3424633) (lf 1098986069003272260) (lf 1220629)) (node (lf 12416639157) (lf 86871887822876) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 9298167918430513791028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415253) (lf 16846225512) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8191210140077751713934) (lf 16643981379) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 139650057355316) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 9150593983432754987092) (lf 6375989279) (lf 6375989279)) (node (lf 9150697582724241866934) (lf 1062924286098604040) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1400875) (lf 1144021519279570988) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 819740899323330588) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 828747553117241358) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 82472901722126) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 8781587005880947834894) (lf 1335431)) (node (lf 130303739076749) (lf 819754099167117364) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 7895990176750040891422) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1130494775867523092) (lf 16577781927) (lf 16577781927))) (node (node (lf 1946263557) (lf 3424599) (lf 7674737338654227218470) (lf 1946263557)) (node (lf 134702322458773) (lf 131948912164931) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 8264961095818015064110) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291503) (lf 13153894427) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47830836371463) (lf 10940022812) (lf 13288276038) (lf 47830836371463)) (node (lf 1548467) (lf 109961766567966) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 9150666024534118629430) (lf 778315) (lf 778315)) (node (lf 136905641205941) (lf 6789041405042750504968) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10773132750418740527108) (lf 774706001822973982) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 614467) (lf 13422411848) (lf 614467) (lf 614467)) (node (lf 827459) (lf 882790748243132424) (lf 827459) (lf 827459)) (node (lf 136905641238713) (lf 7231790286609372577804) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 108861583835156) (lf 2483200005)) (node (lf 131403384938639) (lf 900819991971561526) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906463941) (lf 1080950779504345118) (lf 15906463941) (lf 15906463941)) (node (lf 16712016103) (lf 10403102742) (lf 16712016103) (lf 16712016103))) (node (node (lf 43433863667727) (lf 3473761) (lf 7674737348549831868472) (lf 43433863667727)) (node (lf 93696104703966975552176150) (lf 1117009268907638868) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 8265105211006091182126) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 1130538759688732742) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 12214362166) (lf 9076870055333542608976) (lf 963870385950048390)) (node (lf 4362575901) (lf 117659287601196) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 9298276011418640646208) (lf 1663131) (lf 1663131)) (node (lf 66528440148023) (lf 9002749773083725561864) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10847144912193109418018) (lf 1116999920575774750) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670170696942895236) (lf 123159530176596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 698140415009931276) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675216444) (lf 91268860657676) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1543577607) (lf 3211577) (lf 7674728322658879438870) (lf 1543577607)) (node (lf 925741) (lf 107215269249088) (lf 925741) (lf 925741)) (node (lf 1062970471896088716) (lf 8264952087519248678956) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943787) (lf 1130531060959739942) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435924489) (lf 3285391) (lf 8560181070686570725444) (lf 5435924489)) (node (lf 9076653869361651826838) (lf 1117024662070427760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 7896107282434980642868) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507124957392) (lf 138004682096728) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1302559) (lf 14362632278) (lf 134156257230956) (lf 1302559)) (node (lf 16980091053) (lf 138550143057966) (lf 16980091053) (lf 16980091053)) (node (lf 2072797) (lf 1080980466318344270) (lf 2072797) (lf 2072797)) (node (lf 136905775440087) (lf 7674737322161552801800) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12416508041) (lf 954857689941966892) (lf 12416508041) (lf 12416508041)) (node (lf 963880284776317062) (lf 139654083887216) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 1130534357749841932) (lf 7852564517) (lf 7852564517)) (node (lf 1148555360443678910) (lf 1062926485121859596) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 135249997512726) (lf 13355901063)) (node (lf 64325255864341) (lf 954873077803057219) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223439) (lf 1135001672419491884) (lf 6510223439) (lf 6510223439)) (node (lf 132507057823917) (lf 1130538758749208632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801187861) (lf 3375485) (lf 9003074065242245660740) (lf 46732801187861)) (node (lf 16711622839) (lf 100066027552796) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348809) (lf 7896107283534492270646) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528305913909) (lf 16846258284) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15101075613) (lf 16913031292) (lf 15101075613) (lf 15101075613)) (node (lf 17114341567) (lf 116560447045686) (lf 17114341567) (lf 17114341567)) (node (lf 15101321375) (lf 9372026969911710318676) (lf 15101321375) (lf 15101321375)) (node (lf 66528440393833) (lf 127552476479496) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11611234443) (lf 864786796906020910) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 9298023790048298139676) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 891790796242771982) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 828740402667782158) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p36403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8297ac75b0eba04f2155c1af021e0a9e155831f054d050620e85e70cad04f60a0801d02791cd607481108e5f1cd42d8872e908f238442352f38dfa1bfc69952f18bfe18c2977c5f503714bb616a82cd03dd4bae25c8540a5d3024405952e78dce1cb2163c6e70be21cb2162c2c7058a0ce2972c38105ad4b8e074813aa03f120405e8699203d4b861468110a13f17fc300909e8347063401d821303454b7e07481168ef3043415247758eea16e43bc52dd832e075e30f81d6a4030dec90052db819207fc0488228a5b32464434c31b10ee21a242bc8f910ad4b5e39f873b17154b563b9877105aa13ba969c4ad16d54b4624d86f291c723f447152cf8122031a966c19903fe00b2965c2b103854b2611686b6a58f007c2e552c58c1a0f461ce83d0a5870e7403683d2a58320d4472c8df11c94afe1358338a57b015408952bb832e186c2e552b9864615027decfbd01c2428a95bc1e5044120c641888fd10014ad631781c125671aec467484991f62122958d29f11214abe44188fb0ffd494600e9250a55b07f412152ab8962241444bc8f9112d4aa602583bea54f172c3da86ed0a81069e0c6803b0baa069a480c18d23b6069a3f9c9010fe64a9645d858ea547241447bc7950feb1fd447b47bb8a8e1eea1d7c39b075d3e7e01d80431f3d4a86417929f91f6220a94ec18d03451ef63d687bca53701c4046529984861ada94bc60f0cad4a463da9290a52b0e6c2e983ff075d4a4e35b81fd06714a463748540a51f174c2018630a51b063c03482af03824a2e177883b11f62172944c7270f914a1e0748112a50b16141c587e2a50715641da8458a5031ecc2c0876f0fc149fe0a38373017e059a93ec64f24f7123c370527986fe1ecc3a987e0a4ef1c8c38885caa4eb1ebc39d87d0a4e7230446188728f971ecc1bf857d0fc2185c1aa85550f96196c08c52718afa49b2937c7b10ab61c643e6526d8f660dfc3f144db89b649ae8f18826a4d305142c784ad02a9499e2af87caa4cb1a548a041198f621f243e586e70bd6172a08ac115002a04621f2c07f07c9498e3d987530fc214bc37952618b221f5c92fc90d11710f961d284eb0c3a0f9292ec3890fc9496e36385fb0c6549662ea81a2a4af0e143ef525586a6060a929c16b0276494601180c6a49f061c2ab8180a49b09cc19c524b8ab21172924c26b05b1490e0b592430189491e02a8116a48b48b442f5243804604ea920c8fb119d487e0a4921ea47f03a409f47e58f661f92430c8df10c148f61d1819500ae00b291dc4990a8148e6209922691cf07f4110480f91fa203a3f6c7ed11cd48de7098e110a8148d691688d0a46722dc43f523182d604e4917c023018948b647e8830a45705ac0655229882e489e309921ca44b03ac19c522381d2460e029829f022d20e60b591828fe31fc441c4099829e0262454c8df1151488604b80c6a43f1504192815c87bf0e941ef521d874a0f82908c3a524210a2e14585f30dd61cca903c1ab0059208e9038822a4371a44124521988da485e3fb88288ffb1ff441147bb8f5a1eea8c1c0c7004604e2447d183111d485632d86b2a4271ecc0eb861b0c3e1f92908c62107c1483e0cb81d6a41b03a409c520b963a05ec580520982a20622445c88b240f243c45c52058216041401652038dde1dda900c1fd049147fe2ac84c2a3fb0e941f251fb82fa05fc57b51f9a3ca16428fbc3a50c420f928fac1970c42075a8f9c553091a11628f8c499099120264768808a3df243c445481191be204246cc8ed11b121462a984588ff71fec42851ed8f621f2a8f5c8fd10f547a645c889b921e226a8f3c81b11751fde3fb888e8ffb1ff445c8590a3cb45fc45d48a1918622828f1c7f5113d47861aa8396a3bf2cbc8eecb9d02f22c4a8edc87f116e20da8ecc3512359475e42788f910391f7e3d987dea3ab21ec47e88d0a3a7052c0a780c6a3a31bf41a387bea39f196c34751cd909e23e448251cb83fa09128e4c6110cad471e0fe868b035a088a8e2c5e50e5a16e432b51c38b5a1dca8e0c5b90b7e1aca8dfc5ad0b5e1aca132c221067206741328282a37b1fe448451bb8136198c8d651b98c2e1dca8dbc10f077a132a8cac349232946d648688fea3671ebc2ba86950fa146961a291a4a3631bf45b351af8332066c19c51ad83fa089a8d5c83b11f621e28d4c3210489469e3d8835f0d1a1f328c4c7ad231146963d6854f0dfa1efa8d1d18d07212116437881b9206206a3f3c35703fa06a48d0844f044507ee3f3884503f546860d4835704412136481884ca33f0e9c1d48540a33b10f42a0519b89fa125c25a519981ee1bd42625197874a186403f83e0a32b153c33587c0a32709ac8c8c1fd06ae0ce28c7c1450a9e05528c6d17f10dd462e13382bca313153c3df51878be20efa8c2c82f0d7723ec41d46b98d7216dc35d40cd817645da065c0cb0036033243ac7fb10e9231e3f388c70b55460e4708914a3031264262517f920624028bec06f018d45de3d79176a2f721b48bcc90f104545de2bb81470d2a0ddc3eb816722eb245c415c8c310552436487890ca2e7026c1135171921a24543fe87f711fe223c3e0851708e145be1ab8222a2db2434487886c8ff31fe440f516b88fa45a62b48590a2cf05142a4833f02a945960a3856d06d205922cac43508ad164e2ca85130b25) (ReplayFast.packedGroup 6 0x4b1697592c4a61717443c68634a6134ebc306822f25d54c168e08770a52f46fc94b52eb9112210c0e0400f9022003a1f1c62107c54b8630983e2a4d3152493451718f5a45c296ad19f25d54aa630b92a8a56b187c96a52898c2e4c4293ac601260949661fd9308a48701349d252318c024ad2909c5cf26e5482e300938ea3f7018447651d180da4d728dbc0772461465603b9242907301dc41c490f832e484a481c07d273923f61fb937e8b4301a42d048f980da4d32477c39d26152386036935e91bf03ac97048cd831a4962465c7b125111f2e3e59270918715c493a48c1a3f6482a3e1c559236d05560a2815482c3051c0b04167828e059a1d9c7ad0f8506860c681a0833f06340cf41a5831a06920abc14502ad05660a2815882a705140a943ad87360eb20dec39b076505a60a3816882cb051c0b24163828e058a0c7c18f03790f4e1ce83d28383063c0e041bf831e06fa3e9c7af0fa51f663d787d88fab1ebc3ea47d18f5e1f4245bc7ad232922d63d691d08f7f1eb43df47c18f5a1f023ebc7af0fad21de201930e90b721dc42d482d90ee20b2410c8771041203643b880c90cf230c433486b918623023f7c86b0fdd201643588048fd722dc3f54887916e221a40bc8b7102d202e470880a909f23e44274865920621923f4c9030fd122ae48788aa90a7243c42948b391be23ba403c8fd100d16ae46685aa9163232c2d54523916a148a457c8af0a4522b64588522915722ac29148679166148a432c8ad0a450c6e433831a8fd3219418d400f8fd2003a3f5c7eb001d1fbe3f7800ea76316fc34753af8c1a01b423283d0a75b18641ee536380ce4d8a994c06d265123ce1fc88f2a5ef0e9497b52ef832a4bba968c7b525a1068e2ed81a2a58b01b49624f9f807e3e7a933c7b124cd49fe2bb927e81eb053407a46f38f6a1bca103c199040d1f763d987dc8fc31ecc3f047e38f661f8a0aec14902b906e60ca81b88cc31edc33047c98f621f223e3c7b10f8d1f163d887c487c70e941f14277833609da251c3a9094505de0a581768f9b1ec43e653ab869a462246dc61d11b54a061c29280a50b1ecc94251f5810247d28d3c55f234d4e46197832905b14c6e0e280ca879f17fc1ce931b079d4e3624c84eca5ff1afc359422b88064e420e1c601031e4e340e14225844a0c8411552f980d2063c9aa92f925fd4ea630e921ca74f01d490e530f80824c3a9d2c15b02224e8e01180b2a74301d49cfc619243949060af8186907717fc41d924125e1464e1c09192903f207c18d88c310cd4e76074939ca66f09e408b488382d60312421c86b108520ee0c7839d1076220c0e1933707a54e7616a813ea73709545ae53998026032295ac18f04621b1c95a5397a56618ba9cac58124b94e4e30b865b0b954c461d186e726221abc3bd539180824a3c8ea930ea71f1e1c43d938da56618c2929c07124a54e2e45d889592062252987c39b0ba64c3a9c4c037010d4dee1ce937aa70f187c16592fca5d74a442a080f1094512f625e92eaa70b063c11b81c0a7070d640c443b187360ec29c0c18f0385075e03e819705aa075a9bfc5d10f164bc29bec033010d4dee26883d2a62f063c98b489f89ae148c44f88f9115d4de603d91fca6ef174c2fd86c70c5d4dd603b813ea3ef02048fb53738d9618ba26fc4e509bd236e1d2807f09d60f8a464c6a30b56236c47e88c8a5f701a497d53718ab21312930c56b24c14dbe2828bc2a6db1774257870891db0ac4945887a91bb23b446e536b82d604ea9b4c04b0119218e487886306354d9e1ab82a8a6cb1b9c3b8535d89a24d729b1c60508d20f429b0c5bf0d6d4d761ce860d26ba4d7e157932890ff011c04643e1874a184c20d83e089971d3c43f8842898f131c29384ca914f01b445343bf87460efa9aed32307a54d6e2d786b6a6b314dc29884ec9093212441d52cb8642090a47dc0450119204e47d88128b4316842ce82af0385229e304932310f7063c965451190f612ac47e88a70a214d5e32c866ca6ab039c094535382b606029a8c16b018d4d3e2dd85bd00594d361ce82b726164ca4991d323110d4d2e0b592cea6932004043445388a611042a044df89be15029a3c22d01914d160b980c6a6871d4c2e548f380c61822169c6eb06710b3e16782d3067121fe43588f28fdb1fb443f48e991f623a29a0c15b02254cfe0018128a597182c965533d873600dc1d8533b8cb61ada99cc6d10c1e1ada99bc4cd055a04fa99ac6d124294cce40d8824a663081419c532f85d22e12996c03726294cae0c7860b056e070a994c18f0c1a070a993c22d019d4a1e0ad804d250d18261ce8609099e0f4a46bc8d7108522168f58884a64b1dd43bb861724e14c8e45b8840a64314c422b531f8c2e1dec98ec5bf0d794c6e3189319a53e233a98bc23103814c561cd85dd09520ec2954c7730d5e172a27ac3a5082a4aa2279c4f30a5e13d2908c08124214c4e24c84f0a6231b9c2f885caa61f12ac1d851878746461a983c2b7260d235e43588d70c594c362688ba2a617182426a83d2a6134bc403188d51007021c16fc8b710050b7616e832705bd4c1e0c792fea60b063c15881c3256618ca981c015002204e2980c01102754bfe300806903854bf6373879b0eed0f761d283dca5f7063c07382af038604a497cc83f102b237c40a52f780f6)) (q (ReplayFast.packedGroup 6 0x107420f81f0aa67487420a841303e14c9e29f852d0756117a707c14f029618340368e0e9b5b54c47308ddd029e052c1d183a51d263ad401e860d00da36b4722820d0bc24a74a99882e9b5b4c9c77681e901ba36b2a99c6bb1c1f4ed470753279cc20e9475a83a31d2600f41f685d3264e48cc1d7532780da18340a7814b10824d34707c1c1264e383aa98c14d029e065c016852d0a7e0e8c22f49cb829a053c4e589c90059232e2ad835b119554be0e381c923f954b6338867d0b9554ae2a391a30f8121c62c18763026e13c215cc36505720e4442b8870aa531edc32e8540aa4f06640cb8242aa4b04bc09a802caa0f123c340855f09320ed4a8384c10b2a49daa91c56b0f5e05142a48864aa43126426154ef853e53baa8fc203049154761d183a708ad546e33d866f0b95546638987250b95545e2dc85ad0e615456340845eaa271524a7e545186e25142a88c54929fa479c2c7550f88fe15a4a86c54929fa542e8f38590aa1302ec23f81671046164a406c80d1189541e31c83d508495416056815caa0714dc29884f0aa03059ca7fc8230b1d53f61a480a102ad53ee24a845aa9f343ac7b783ef221553de2ae871929e153d60e28246a9e7072c16e54f186c21f22a60c563298153be2f981b8a9db0e24a75c75b049716043f0424784960ca412354e98d02115aa73d4df03d953960e282dc9a0b1ab4a6d4ccf9a0a338c1748cce9a0b0bac1728d04a9c70714a70d3910489537e2f481b8a9bb15f4a6dc3890fc553668bf9460a9af1bf437f8d50a9ab15548f654d38a8e22d2a68c4a101e9533e1aa91ec82d315e41bb874902d153361bb85790fad532e2c0926ca90b03dca4252d98f5e1cf413392d90fa905a609087d922ea05a2a64c0bf2935486e05a921aa98f1d743f04283a39a0a0aa62c90d28a5530e2f985ef0f9951462b5945091ef23dc45e54c186c247b2a5fc70328e152f632881f4a9771c6c3e454b98d221f5aa5bc1d125c952d633f86730b9552ce1b5948f8ae2523aa58c6f5275552be1b587d4a92315d4a4854ad868e1c0c3df548186be5202a55c57706ee5242a54c6970fad529e13582a4a94b14c422e48998bda0efa3fdc7fb1131528e0e582d6a94315e4a29549f898a14dc22e549d83760aeaa38c34728e21efaa4dc36f0ae6048439f8169057a526642b8826a9031554a4054978d5a0e2412280790491525648687d6a927208444c54918d2a1f5aa47c73b0fa952361a6854f2917198c3e0548983520a8aa43c49909dd521637a82a4a90703dc1534cdd8df61bf466e54818d0647b2a3fd21708e151663d7874904ce5162a3ec5010b2551ee1bb87d528f345d40b354778c3a0f72a3ac88f08d551ce35087d69b131cf43a48d88a8e34734142546f922251b68bf88b4a8d71f5c4478470a8d30cbc11154678652088aa32c54b0df61efaa31c57528a5518637d93aaa6c34c9430b9360a8bf46d43df545d90ce245aa2dc8970961516696c87d8a8af0dec12454558e921f52a29c37128a31cf43ea544f84ce218aa26c0ff02b122864508916a89718749d35449838a090aa23c07f07bd4abe03083f90c1a021c95783d2a88b1784a07538f88364e3a922d42104fa4912a21c60d038151060758276a7c71df42ce522f80f24f8a0a1c16b00ee48bc0a1536b80ee4daaa1fc6cf0c5d50f61c585850fc150ee2be87e0a87301ec9cf543782d6050a9dbc4af276d22b63fb88aca86b16e49b0542b8bea50aa99bc5e1266d50ce19c94318dd609daa17c89d09ad50b62ea940e8cbf197c103542b80ae0efa9f5d3eb034950a6226919ca84f0a54088535180ee4d429d2c05527494c5e3039316a473020491c542184fa5082a12c07f244d508e2f083aea833184ca0c54218bbe0692a0fc4350cc1507613582daa48b4914177541b80ee4d1a9f5d3eb0201220e03b8882a833105c97b5417a7320232a0ac6cf07e618baa09c3e9261150461d791d50c5d503e01d820d25395036020827b0349502e43082f2a81301a41579380a80f010c1f681a5246a4bc2a02c26b07020b6aa01c52509e150061ab91aca7fb010c2f093fd04f622043f881a4a7ff01b43069316a7fb12ac1d853fb80e2108404653f982b6060a9fbc04901194fd60248224a7e7178494e91db07614fc6194822687c301d41f053ef80ea489a9f6c06f01194fae4088834a7d3008c08b537d8832023299bc04307620694252933688c301849be445b88b614a423053e78c1a01b4118846325894d1e306806d0d764d1c0e053e58d0a1b6a9f1c23f0c36483a9f0c38305b54dee035937aa7bf1c2c2e553d9a7b23fe29eec379072d4f6e2c7886511754f6606d908ca7af08142e553d581ea00b29e9c4d30e9d4f46164813ca79f2f6c2808bcaa60b185c98253cd8982045a9e5c5530b354f261c28338a78f05449e2c58903054f0e2aa87c4a5c701c497153c18c3247f29dfc8ab103114462888876a613019498453bd8566134c5c053bb820e03d29dcc5d10f1a18c29dbc5dd07614ed611781c0a76709b407a53658c221e649b24635898614dc22c4633905a148a2cec6350b3a18ca9d7c8cf0c554e9625f9186a73b01d41ef52758f0e49d29c7c07525c14dfe2c28176a6e710dc04c535f8a022e8a9aec5ff07a14d36032822f264718040e053118ba618ba987d32326514bae3d586e70f51) (q (ReplayFast.packedGroup 6 0x4a62401cd4f10064d24708480380f6384202ec80300ba00c46f248039dfa017401a80371006115472148039dfa200c067c149029e033a02ecefd1a9e113c02e8d4f1c0238440a58e0580f24b3a700c3330656052c12280cb1c2101766a78efd00ba178c32d86d11c021a3c227821f1c0a3bf4227860f0da2196c35b822d1c1e08fc708c0e32a71383e77e844f00c6038c72c92b7288646aca114e0581c64232700cefd1a9e200c0a4814f0d1a02ca6fbc021258d275e1d791db2539200e008841d009e0144017805d1dfa39547028e0f1d4e47e40f08e0100c637dc70889d7010e200c3ff929f1c913846008841d009a4faa6fbc0d71bed200e7228803106d380606b8e009c1f017470286150022107477e85e30cb61b447084e059c0a004420e8efd00ba178c75680111c1e035c6f94e059caa004420e8efd00ba178c75391d31c0a3ab632d86d10c1e38467088eac9db718349624e118cb6005c00c83230a5a3b6c3594e058376004470780d71c0238149f38e10a3a70044227841c9d4f004420e8051089e474c1f784011d4d474e74283f51d113ab6057868e9cab0174008922901c63b5a722c5e1281901760428efd1a9e017422a8e45284e54da02ec05d1c8b353c77e80e3089e3b2a02ecd4f01c6017472a49d781ae37ea02ec0e300ba353c77e89d700f6113ca9c49d79c8a038c02e936d13ae474ca9c49d79dfa0ccc19589d71d594db672285d323a6035c6f9936d00c248c2722c0e300ba0e946a78dc5009e3914040808506660524195814b23a609248fa81f505f60602722c0811c8a54e4a13c44f1df94fae06b8de8a6db14fc29a852d0a7655229a4c14b259d01766a7936d00ba00dc0718e55a56e3bf202ecefd0292053c02e80e3089e02cc72a8209043e22049f5908c9cab3ac495b40cf843e02ca02ecefd002201748f58eb101c64ada02ed349029e052c031806100ba39540678e00a7d71fc4466536d9a9e3bf4071936d089e3b3a9b6cefd256e00dc9bb930d8ba623448f583aea56f113c22a8e88a3f300448e9517b845a070276dc1190a6a0cac3f04eb18ba60eba724cdf126c63922756c65b0c321b4c35b4e91a3f21f023f6c7ed26d9382e0088045083937b60a6814f2aa1376630b86b69bab011c0894dcf8bbe0a049f54dcb89de4c326e3d185253937160a6814f032e02040164dc38af2059a6dfc5cf0c5d36f676793171cb136e629a832b0fc536ae2a7834d0f81369e8bd83909b4b153c3e04da18292367e0a581809b3b208448587c0801f003c0804d9b8eb613b26a7cd4f1b36365e06980d71b2d366e6a7841d0022366c6cb8db900f601e403b8dcf1b8a36fc6ce8dc71baa0fe48e84d9d9b3a375426892ae9b3b05340a480332a76509c6de4d9b9a9e107402d832302920cac0a580e101ba36946cc807b00f201dc6d08d9d1b3618340c083971b4e13446cf88891086370a6cfcd9d0c1a0ccc195814b07a60f9c1fb83eb019636ac6cf82450bce1b5430783070cad370e0a581c1045a032a6a7c41d00e201d40378dc31a9e373c0698e009b8736fc0698dec9a9f10740378dc30292052c0c0832b064613441cb841d00e214d429d807509de353a6e1d5351ba9353e195841d00de0ccc039824306462d5c12892b7167d26764ce8c1f017a30ea4cec0b916ad1076aa5899d083a111c29f8149029647cc0c1499d933a4fdc6a7841d2a96111c0698dc32a6654c402185e12a9e51126e1cd4f01a61074aa5844723a637ec703840307d6382c9148e009a9f10744ce954b088e372c6e18dd51bb2372c02185e1075e22043f8929d04be02346ea8dcb029214ec0a580471b7a47fc0c184ab0922353a6ecc40307d637649148dce9d1b3a3475883ed08063ab2746ce851d220fdc7464eb19db63ac2aa8c5b30b6a00b276dc3eb1db5553e8ed83aeaa9b1054a1c53398cb64ce2aa5ced723a6552c06d8db8aa97038476b4e0f86660cac7075549a3a648daaa3c70b0de53b1eaa38e8d08023b1aaa3c40508163a22aa2c14902960612aa1c70b0f91383e1228e0eaa830c8c1958396aa7f05240a58182aa7b0be4152553b806a00c46e154ef80a653baa9cc0d71c0954dea9b8407081a3a22a9bcda507fe367aa9ac0d31c0d54ce8e98df0aa63474c6fd550180da48c2a16c0550e694d5603183d2a69f196c95d532787460e94215523d8bfa1e143184eed80c6021a75ac7190f913a4e0a6814f269d398626792ae933b39846f280d323a6366220ec41d1cc236cc29f852d1339398606e8de49c8b053c0a580cf847e033a6eec56d2a01272e02f9354933b012c22f441d8a7e0534296814f083a48f422f441d883a0c8c19982270a7e0534195852d029e117c1d1802d032e09147078e61139639144ce8ddc9c8b08341088e449cc33984119822f1cc9398629f85350a5a14ec6f98231246d383e0a7814b019d26766e28db91b8608bc10789ca883b10744ce8211029e05341078dc3247a383a4cec99d1c1f14b429f845e9b5b0da41c8499d86460ccc113814f029a0e8c016814b133a276c19591d32a4e272c05f8e1893af474c121441d86460ccc11395310a7e053429a832b0a5a053c6ee8e611b5a00b40ca85b50b7a170c722820d264e3a4ca998eb513b610744eb845d0786383c4f2883d245a50b477686d50cae1acc3ad87e0883b065429f852d08ba) (ReplayFast.packedGroup 6 0x19c4a0f56158c2e1deab09c0d11e9d58460d48224ac1f1ac492e560d8d0a0892749d2850d4a3a4ab05d19f023158260d782a0ab930e2435882450c3e5602487c90f2b925602b03c68124cd58163428222a8e715d4a3956038e3e1eaab00d575123157fea2a95fda2ea0592afdc5270a6e117aafcc19b2b65486ea66921b1b8557de3e091bd2355529629294a4abeb0c9c15055f38f6e080419c55f186ae06dc38f82a2ab3f15e4acf4c5198a2553c5f555ef816256c2af6cc512aae2faa18cc651035207ba11ac319046a0aeaaf5c37302cd46460a6826d232157a62a7834d2bbe0552adcc0c32b71579e3b782daabcb0424a8255e381720dccab855e180f20322aefd1bd27554f9624793e4abbb1bd43df55dbab5e2092aecc72b0549575e0818109005952c68bf94b0abab2f541748b82aba71bd43ca55d1876a116a3bcc3590ef1573e32d8222ab9b0d5c19782890441243e0eb890f00f23a32ae5c25504c2330a9adc5ad26b55726917890f00fa05daae3c09b235557161308bd2aaa71a2caa955c3876e5632ae0c32f06420ccc9eb55bf9792048459355bd876e10aaaddc32f06420a8aadcc0c1005931e663c80bb183556de13786f28fdb1fb447755b584de1c3c93153958eb64e52ad9c26d005955862ac83b52ac213029bfc07326fd36761a5854f1b3a555aad8c56102b956be40d9556ab5b1bd4154557b8eda55eaad5c1c70186091a9ebd1af27ae0ce2ad4c07b0855569e32786deab4b37dc2e580270191568e1378338ab430e8c1d28424ab3f02e40b3416182420582acec5b10b5a1ddaa9ed53d0551566e19c91af0402172aac1c3572b05566603e890eab2f565c65a80bb1841565e05c80bd187949ee329927aab2b008c09f55938dda172aac8c06f1d19563e2c28186ab1b10bc212807523f9562e8c281a0ab1302ec2bb8166ab0f098412d8c8aab0b50f46ec9284ab07088c143c287067156062c2838b0fc955fe086815caafb1ac42e5557b8ece172aabcc201283d55de1b291a2aaeb21d41c855738d5a194c36d55718ae6059aab7d17906d2059aab6c35d0162089aab5c6af283d55a61ae80b12359559e1c18338aacb0484ab1c57302c9558629b8456aabf0d5c08680b102b955760869550aab706c40fa555984064b1aaabc54f29f95556a9586d8aaa70edc2fb5551876a131aaa7c8b70a9e46f4a7e554b8b9654ec0e982d8aa9306c42e5553d865e08a2a9dc7570ec2172aa9cc1b103dd4f8613593e0aa6f0d5c0db953583fa088aa95c6a70d56172a930c7af24c14ae62af92b8a3530dec8d44e65807e39926dfc6011b7d54561a0952aaa1315a4a844eed87f23bb2a03c5e1280d50562ff94148a23100c28854698e4251a2a54c375295137c62e88df09b7b177c6de54ad8abe5452a3dc57928f511862078460a7e7010c9f9535f8a164d7a9dac065276907ee0c881faa8ab15e4a2a542786e2509a962c35b258946ae1a691aaa847010ca11544380da510a9dbc54b29594cb6202932c91df01049db406b80d623ba744c5ef1d1139661468e589b8b0e946e254d586aa5352a78c56329e10f8e04083e2a5df015c977539386fe49b49c987e0a5731ec42238439257247b2a98c37722f22434a985533a956497c8b555318af251540b28737023613c2a44c3890d6207248e5548582160572a34c26b021a54f2a2ac3770fa951261a6854f103645fc0aa9485275551160e292e4a84f15c4a2a54138eae1d84a96540d8afa0e143f053ef8aa612442cd53eb8a9a53f29ecc56b0b1d4e5e39084c4a6ff01bc123536da692172c3da826f23214d260e486ab23954d0e2b385490b1d4cde356928489b7136c0b2532386520c74111400f811e00e400751a9a3520e5a984c58f2593497c3ea52c787025122962c71b0f8d4ade197831f0352088a91fc357247d4a661ab8305035248fea349488a3a70d04a3251ab8a9e055a7f8c329063a1a141134edb899e3fc2767c07925b93b1e02a84bd11313ae634692669d5b16240c34ea787121ab43ef4e978eb24d0a749c38b0b0a4a143f086a926853a361c5937e9d13013c10f81b8887f10fc2288540858317ac9a742bf85820c4415f4e85806a175492c4e65895a0a040804e5981d650c272ac061264539468f5922d266d390e21093ee9c1f01c491f4e0b8cb6380630c86b29be317f43bf86309b7b0a040d249d780224872401d3970381033e359875b28ed017602e8db3100610740a592cf100610747058efd019e36f41f38455029e05240598209089e390c4eb8df0900736f41f38e0b1dfa01d4039806f1a9e200c06784551c1e4f626decd4f1c163bf40a4814f089e02cc067845504123804749805b00ea01cc03793d91c1e3a343078dbc9c1f053c0a480b30412275c7284e019dfa382c22a8e010119275e2f089d69c03382c77e814f029202cc33c82091c1e113c02d807500e601bc7008dbc9ca33a147448e51261237ea724c06d1db5275e02189d69be7183403686bb259207026decdf31dfa05240a780b3043e36f26f9c53f0a6a14b429d8e651d2e3b3c75c9413246d36f66f88e431c2220bc35d93171b7a036c6f94e439d12036c6fd4df1a11a036c6f84e118086178494e4e0f8292053c34280b280bb353c02e8efd08aa509c7634803889e353a02ec05d284e353a02ec05d10063b02700c3330656)))) (q (q (ReplayFast.packedGroup 6 0x2c2cb6995ed2d321944b9e95de81f303e407e87eeae7b1bd43d5573b8f465c5e34887370fa15c365ea82e7170557b669397172e1a5c5c1838b4104a257b2b8bc30705f62d04b69d717266e5b4ab8bcd272e762fcc67c8cf519a2555cb8b8818ae772c2cb96d72d2aad5ce68d28bd4ae6f1bd43d1573583fa46ec488882524355cce8d291b5291d5cc6331845aaba3123cae8572fa96e14dc941572d97aa208448591a4abdb331437e95ecae570eec2fb57298e3a1c34abe54c5a98a4692b93d18f21060a049d557258e3a1eaab91c3450a9a03fc0aa54bf8a9e03fca5f572190de5c7e1b28390a3770d342a7881b22fe46ea90dc37724355c760238110aacb0dbcab2571b8dfa577ab8cc5ad0e595c5e486946319d15c561a6854f103223fc8ddd1ab23761f02b89c6fd21ad5c461b89490ae1f206c8bf918f04fe4eaaa4cc1210ae60af4a4c8164ae1b32641288c5eae17179439651d7a3ae0a12b84c54f28e1599638e85ca9b23153c1a696652355361e1d483a309813616027804d054134466c28d111a3936166c28d910e7e361a6c2c73d0e923612b52d6a510d95c1e1b59490aafb1abcabe5705a59e01ec0378428ae0700440895701854a014c15156ff8eea4362b7ec027003202cab7dc57906ee0592b7cc35b0e4e156c3e64dc386ee370a087c3bd021e47fab7bc55908be14dc264542387ce508ab7acbd5177e14245d255d5abaa2e52b79d30325355bc61ea842caddf080c0539372a9071bd4a415699ada62d02693cd2706025a62b76c245048e080c8be56eb8d2202d412356e9893252de1da91fe826704cca5b5587ab0e2e52b73c5eb0d1d5b96a6d87df0b025b8e30f8776ad335a64693cd271682096c5ca56e1ac021f5ab6fc199032e0912a3cd4cd06ee15e4a3c4e05849238141225527818e549ab6ec06f259d5b6e2f7868eadb3072412356d78e921f62aa5c26b0e3e1c3caa553318f6e4cc2b6ac37b2d394b9611c92e4ada72c2caa78bd2ad330d3cb3b9698acdf12642ac83b509810ad6486966f0f5e0dbc0a39179121a370c15a80b510c607dc124412d826604b401656d186de5622b67c55923010ad61b8857928aa0ad40b2568fad1e555aa62c8ff0aea5312b66c25f17a5568e3da95a2ad97013402782a6a4770d6ca5d465f8ab248ea04ac0950cbd582e8d785630292582ca6056c98abe499cb05c6752c155b1e0bc8b94ad8b564404655e58ac20d64af256adad5a2d62b61c81b29f9579e1c581372bcd5b0645084d6ac1312842a0410986b20424b0456bf8caa0232b5ec19503360a8ab16c3832c591de63908778ad6b1c842ae96b4ad575aac5ac54c7870a531ab5dc2a10be60a9296ac16f25a95ae61c182d8a9470e0ca5156b784d61de2ab3c26b2acd55260868779054e09bcaa456b5821a4602b59c82b06355ac61a59464ad5f07bc0fa8073241d5ab61288b40ad572f645ea8b83164e1cf405c947aad530e5c1be8182ad4f157c34087ccad4b2434a2a5667826e599ab51c07702715a665ac82512d3108d61b6890d10a608d44314cc38b0605da628ccc718a2330ab50c64f0f555a7e8c693aaac5709acb15569d869e0e5ab4dc55908ad5a666938b40ad2f160c09b8176ad2b18743b9569386da0dd468e56918c3e1dcab47c7f9122d577eaef9556ad1b1944370566590425992af6ccc717d6577caf646718d4a19c2b45c37522f2567ab44c585233d59663079658ad0f1a0ca605685908a0e42b41c73f2d03125c26dc57309b559feb0d8188a8d715d4a35567d80de01cc121560b8f6250f494285850c2e582ab3dc357053e087c0ae53f986ae0c041cb81a906020d5c193832906fa4fe2b3cc68328cf519c1cb567786f60e5a0dac357036a58bab3ac5bb0b821acab39c37f072d57fe39b811b2bfd59c634186d8acdf1a44a6656618e7651eab14c34d231d349eb148b952cc20e4cb30837d06520c9c1ab8d26acdb127c3aa870f2b6d349e0d493f8986330c469a80cd1a4d344668d873b1a2159ae1f68f5eac770ddcb1d566986020e5ab33c26b05ad5986b149661172956460389590ac4b0d34b12564981365922b30c3012cc157de1a6854f2bed599648583b2acc723fc4869426acc358a45ca8357072d597e39f8ff4acbb01c409c565b8c76172ab2cc6110fc9595e39e947aacab206c8d5555f8aba557a6cbcd971c31584eb098fc6aca718443b940c580260312616cc2d16b20db4b294c2d985a327ab29cbd3164e58f45ec55fd9056245ca2a4d198ae60ddca1381212bf930b668c8c2d1a3a59461b9963cac9f0dd4a47564d85120ce2b25c53102ed59263fc91aaac8f0d5c0da810905415916038813eac87215c15f563b83fa090c8e580b50d2258ec6e15641836e48fa9fcc2a127f24682b1fc1f503de01cc96e563d8d2e567cb1dd1752999528e09994a2ac530e34b1456398eba50f2b1bc4ad0f7d58d625490bcaa6f19fca9b5629ac5258ce0fe818901624682b18c0b1044158be0558220ac5b1d8cb15c13705b558a612a8b58ac4f02c4b08557f8aba55fa9d7c7430e8e231c9d7561784d657c48c987b52c2d58968c793ab2b5b03dcad647d381ee1f4ab11c559293d58869608708921f16141c5890eac3f0d043df561d8ede1f92b0dc71b29e11f4e04d8152846b08d43e956198aea1f52b0bc26b23260e043db954a8ce3) (q (ReplayFast.packedGroup 6 0x582a535c38b2c7253ac09f42d185a229aab09d6132001004e0099696af57004c00880c6ab27467cac985408f8f1a2438b87c6ad93052c3d991af2d915ea62c094da94d703bcbd34a6794d6299cadc57a78dde09dabd2c26729330dbca4c544d868a1534a2657a38ab61302bd0c5eb0e655e7e31e842aabdf0d74af754858aba0d740559484af3b0d44618412b86e204aaacfc3752b3d5e6e2c1931299db1bec676579986aa30c2bcbc26723ad5e561aa8eb4ab8b014c1104adb84e22b6a3ecd5c50fb15e4e0b5824caf230d043e052a78eaa4a9ab55c755093e13b2953c75f2a5930b630e92a68fb330b45ca80fd06a6581c07e8d272d562dbc1a9973b0fb205e41bd8b2717b22f5c5c18bd52f1f0d1ca4e578d86de0ddc68e56abad5603f2bc5c1f906861fa2b55c3532e761f640bc96aa8fb31f641a9973f2f130ca496ec6852ad933261a383b28fb32f64183835302f25cecba08cc90ca2349c59385792f1a20ac48b97890f461cdc3ec86910db25e2cb1f81b90022012496e81f2af1716b42f796aeaf130d4cb9d974102f23324593978d1056245c2bc978b0ca20c1cbc786df0d225e22bc7c56106a60c1c32897412e76113c0ae87a929de58fabc6ccc92b3e2d62bc5c6510db20d4cb9d9741060e33240bc8b270d2215e4acb8dc31056245cbc4c7d90e6e1ea2bb8c5b926392b6e17f94448dd717ac0a4837b03fa46bc56d83390dd639642e5815d03923a248e582430c1e5dc2bc3c0f705095d961a1949cad8f0d84b9d53e9904a21341424d3980264fa2618c3792ec930b607e96c7185a30c469c56cd83c61ea2affc381038a0ddc2bc94452bfe0b62616c0fd2d9a0d4c616837b072e2f640fe8b272c760764b184c2d86a65cec61656cdad9a2d02bc2d2910e653ae61af8eb8af071bacabe578183b20882bbbc1ab2eed550e1af9542aa4f009400f9526ab9706b41104adb95b645c469ac35f067132a6ae58d3519515dee0d68224aef310d46ec41278ab2117c093845caec706b40f7565b8c8e596abaec71d2e55475e1a291d72e455ce699995e28937126c19c57178046007406452db80f64b6a132c75b262503f607e8188824f0ed424a40fd824e03f4693826503fa0dfc1a887b303065d6c0a591af067245c40fe95c9250a50f435786ef238e172a132d763024e03f4bae826516155c362ac8541088213226bcc6ff1af109961328182a89f198c11251cd86da513a132cd2716de0d44ba5971704ca2f5a434c6eb0e5909965ac87b306a20dfc0a5970d04ca07dc3d68345028a2e0c1b6826710d25de2132c34517aa1bf4b9c91cd04c95c5e04d977b2e2d5dfe8d78339044645c437781ad0b955df60d6868b04495dee410977992165ce2bbbc0af04415ce6b9c8bd6ae970dfcb9f5735a37621bab52c6f1094209da093c12717b159c61bd83512e6934de39e96a49a371944b384cfd99fa335cba58cd099fb33f4ba58d1a99fb34dc1738cfcaeeb09cc16c5773838a0e04b1d577184425b740f85761838a0e048e556e186d65b8215cc26705715b5eb6b80e101c63c6ab8ad02301ae3dcab5fd6bf03d95b5e7ed80dd1ee50ae617282b8824f049c0c4521b8f6a09d419c51718b8a00ac13b4127824e060a3f7d179121a486a093cb0b01fa049cbb08d2722e233dc3f7939119e91fbe1a89715121a33a42ba94630fde33428b8c3512dae5c5c04d91ad0cc61a145d98bd32e762e0cb8b83450aea1a54b88848101a645c45eb5717a3562f5ab6bc35106f62064486973f176615d43f78b8306e21f5439e8bd48fdf0dec0e282fb0fde5c5c8e5539186a25d0211ac33d2ea504ae2b896d6824f08d40c140078256001c093518fa31e4eac07b9390aedf5c8cbb6d1bd276d5dae32a922692330d3448889192ed33144aba5767832a065c0f74d35ab96096469a4235846a0622bb2c2fd072d3ad62ad8eb4846b08d4bb1c0fd2ec30d4475c51d781fe475abafc1ab015e0892baec0fd2eb70d44b9d42359a4e08d45b75759819205dababc27105b55d563009380846b2c2c07e83512e760df41cb830705c605141a28bd917aa2e0c5ac8267046a23fc8d28bd6846b1ebc39e8234aea70dacba8c2eb07215d3e34087c4ae9b21b4486948ea93b1cf4a4e40fd81fa2d02ba5c2e505d233d268dc2eb1a355d26240846aae8f5cf474b54ad87460e9cb7e94acae8b10fc260573d8abe5cf207ec0fd031152761b882e704ce051c2bc945528f64b6448980b503ee215ca4e8242ae871b9c3b940fd81fa0d54b0396ccae830decb9fc307072d5cf634387170f8958761c2961ca7bf157c93387c90cea1a1c9ef573b86f25cb617d8396ae1f03fc37f8284ada7184c2e556ad8d3211c2b4cc7190f895a5e00880c8ad270e0cb4b4cc9ad26327c1b88cc8abdb19540f954e18702071417d95ed1056245ca2a94cd0e6e1a44a7055ed85f60ddc2bc8dc302ca02d408d8d9d9b3a4b1a9c8c6f523013676197944481fb03f40c14c51869a5c3a07ec0fd0311126e24e849b04ed025611e809481fb2f5c07e8b0b1682349cb968b6e81fb03f4af68d9d18a22c2a6cec37d2d31314607e8b412c7257b41be8c510ca20e5c18f962d04a2332465f85712aae20644868d9d2bbe198c37a973b0db131465a0825118a11fbe0e293910fde5392b4cc397063e0c84a2287ef82d64b1a07ed6ad1682) (ReplayFast.packedGroup 6 0x1302c15c57b290d60a62a884c1304f14bc2cd582597822f4c2828ba6b0470dc4964c56b259160862ac84c0920324040de581fa11a450c13e90ccae070074b81581d86a259caa33c35128cd476e8ed81bcb037434c84a827d22bd60662a993210b35605e84583eb210d60562ab815cb02715448c0553d86ae06a4a9e5811ac524ccc0b2580f8ad60d041b58591117222ec462890d22fe21d4a5787bf07221cdc37a82e30f4d60361a093d9261222ec462917f10ea602eb0f878307214a8e951961eb0131a0463c574798f250f433a9746b00f0d54b03580587121f7ac01c38d2b0d600630983dcafff164c9399752affb19d4a0f57fb8d0e1c8c3e657f986ee523abfbc33d2ea151fe05f947eafeb159c280858eafe70d140aa57f186ea4c2218cc30506315576390955c9ddb00d477647c786be1f1a0b0c36f02c155ae102956aa8e70dd4a39546986b251a26dec03f1b795fbe199805d0cc60c8c113483b80da20eaa2cc37128b14b661b892d89d23151c7485685867e5a1290dc14d243559062f29640afdb0dd44d254958ad652542c757eb9eaa0ffc7ba536f8a164dbabf4c34b0f7d265e2a38549132d5f9e1b18338ad0b5a140ab57e5a8a230aabf1c98f132e1bec4ca5171817245c2952c56d25495f8603e8622a2e751248d5832f22e557ae05c95ea9e2f035c06980db1e2d3c4e07180e11e255f7e00d801101655f7631085caafb7059c06d8590afb30ddc93057d797c6142c5d64f199e323c9c06e8f94a89f513cbeb80e31e4d5f5ea27901a9e33034c06b8f18afab14dc29484c4afa70d6c3e654fba9f6245a964d2c90b215256a4a88b8afa3163c8f484d8af9f15aca5757c5832a5f12be6c5630f995f2e1b59260aaff0d64abf53bb893a4eeab2fc26f2cbd5f2620390e8aacf052cab357c7867e055abe2c19904455f0e2a38545158940d61ac95d72bf240d26ebc66300b936a66eb80dd1b515f062f285e905455efe2f383beaf7b2e4427c8b92af772f1427c8bce955f5eec2808507155d5eee55d84f915995eb61ad95190f994c262b59308af0f0d64afc82a505460654aeb57838ac2115ab96c11b29fd57660ca95d8ad33096c12a89c8a77709b49dd56658e520a8ab2fc71525a1566e1ab959a9813151c2a48545181157660cb81ecab7f442489683fb1ed953fe2b694ff02c956f61579244ab2b141c583428fab2a14042838bbc850f0a3c14353c98f6609ac9e455b38ace163aacbc16b01e956565e684f91785561e2c48188aa4346bcad98338a9f721ac2c8544f81ae036c7b65433a3a60d048d153938ada0da49afc5911046059a8ebcda702cd45c61b98ddca06b0574016852701e93ffe5c8850717313f0e5a28501167d3d369af8bcd09fe2ea26d2c2a50dce5aecaec4cf790d6164a47ac8f51136135a679c255198f096c5984cc58ace135a654cfff1e9a03447e14c9980365652646c5c50b761dda642d72326665592386c70d2cc931e62ad969898cb052cac3817698bf156c93b87c898370d3440d917f23563694533c09b289d1f6637f91d68dd71bd4bc342c784ce5e2a07ecca92b7e299c07e81490fb21ecc1a9837f072e5eb41718301058e1ee42b194f1298217ac60d87e10fbe45c42c0865b027a56f45e9825f04b2317c3758c7918ca3214b2f8c8c98bf327c65f8c5f0e7e331260dc0fd058e53c4a6085eb0ac61f641bf8353072e0c0417187b3029246bcadf8a670e6e1b9c5e9939304be09643ed8581270e317c60d824698bf32646108c9f2f4a32fa163c7d906fe03f41a9839706025eb4adf8a6702921ecc16387e10fbe160409e95bd18be2f4c12f8bd517ae41fc66386fd20fa33cc5a08ff703fa035c12181df1e6d33ce928823d2865331e668873f19e5317e53395bf0fb20dfc16387e10b0256f409e80cb2b2e3fda163c7d906fe03f41a9839706020b8cbd695bf14ce05245ea8cc717a6097c5eb82c71836317c0fe8cf698bf31e481a8c5e99ef0d4c1cb824303b258c45a04c1b8e6e0dfc3d992512f4e0ce411e81fd24da319462f8c1b0b02099ca4c8c84858f331c07e83530fb20dfc1cb95bf06021ecc1bf814906a646bcbd6872f058e33dc373970b0e5a17aca908339040653eaa90c55d1cb25482663ca670fb203f4bd695bf06a60dfc1cb830117aa032cacb97bb17a6096464c8cc7206b1bf481a55bf8fb20e1407e8ca92a4f0d4cb9651718f66032c1c495270fbe08f48b88338ab7b56fc5c15171a2e25e0aa7dc5b3093247fc0ad920529f602241eb95bcaf7733dc97385810ed616bc35b926caf73178c8e753938f66467c9c952fd8d621dda6bcc5f30e5933de373872d0b5a4bf2676cced1af233da676c6fd19d920c6043883125395ede81790010f1e40d2bdac15b29f55ece17d830104ed031603780c501195ec62f781b8af5f18fc3d457ad86a65d2abbfd2ef037217bc22b558785a20ce2654c18714cf03f469387d902f250f49428617071605243d9958706ba46bcbd68a67061232a40fe86af06725dfc16886ef22e23a34954922f035a178c0f74a6781fa05e43ec87b307160524ac3835d195207f4963833904e22f4c1308a672c5f06acb1757ad8fb21ecc1c580fd0292561c1ae91af1a4e05e4942943d2c721d4c65481fd067245c4abe80b12b955a5e2ae84c2ab0f03f40bc9586ac170e2c0a487b306c2))) (q (ReplayFast.packedGroup 6 0x12c1df8559094a07a4005865101be1e643be83f12252422c13e85df05e620bc41a86bb11ca1c242d1940920ca05d427480cf230105d61f883e7211644a413e85df05e620bc35d984300960efc252883511ca1c242d1940920ca21842ac8175098a127417782ad2c8905d61f3908b04fa177c179984300960efc2528175019d0bce0d0940f041e3f5422a912482eb20bc41a86bb11ca1c242d19409276a419480c817525c5033e1f3984300960efc25c908b0072156425e859b087e110489282250d9a083c63d8479191500e676b8ec107e23b9a017c0070f320bcc01780391dae3b9c725840b03d236ca01cc799000e002c179802f07ce236c06780df0c9618443be844521220654a1584a5071e09fc01c904a888b1e64003800b05e600bc1f388db019e037c32586110efa1114205908d032a50ac252838f04fe411401cc3dd074600e2222c00b1c861e6400382f3005e0f9c46d80cf0746037c32586110efa3d040ca942b094a0e3c13f8f3307ba00e63aa84e50072172a1c7c2af05de217417886bb0b410bce8a791430816390c7c3402f81be001c1f388db019e0abc325877d04fa177c01783bf094a0bbc178c85f10ba238c35d983a819f41bc839840b1c863cda01cc435097900be01792448017001c1d183e701be192c3ce87990c220c943da87b71dd63c2c76c85cb08160fc40ca81972d7a36dc7628e4d1cda4e3c46d827d0ec639041578a1e800f0e8c32883e70c9618442248007283200e4005832d064a1ed419a87b71c36033c2e58f05032a065c22382291c9a39b41268eff042608dc4e4400b800e5064224800b1c32035c6d980750839002e1f380070016001c1f3861113ad00e60038449007248e47df40398892037c1f3800711b63ecc6f287991fd2379c3be82af001600bc02b92451f75002e005864b0f3218441df8445087212f486a400b89ca51da003c44907ce037c32587990efa00e4005804b03d2111c0038fe91faa3eec7f38fbf04fa177c10781a1105e1aec470929b1f65001e32583e70016012c3be879901be00e400380d327da3fea003c64b07ce002c02583bf094a111c0f4847701be1df4178803b10fa424484a8211000e4a6c82942f18c960f9c005804b077e1294223877d0f32037c01c847705e20bcc8a7912922be084c003929b20f90bce3be827d284220d4430882f0d760bcc94d983885e70bcc12a944285e30f9c02581e901a64fb47fc400b80161124c22400b8f32611c3be864b01be00e4224879d1ed63d2478d8f7b08ee0f9c3be81ed088e50ac7c184a5088a10e410880071e6e002c7999371230209fc24e82c3055a034c9ba8f2e85874a2c994400b9b6636dc16184bc800f01b426888e1055e20f441f8807102a2184454800702520bc428680030016034c051854927250b0e2cb84e902de4bd42c341fb855a4ca201cc44907ce078c0ee9841308e00e402a83bf088e1294c22827d0bbe3c6c7c181a3041a00ec4198835248a236447282ad01a61c2479785a7245e19b43618f84807360fc13482c31e663c6c01c8dbd248a20d40fd940a858700d4c24942084d3434c7bd41fb86ca20d44728811105e177c0dd8737309236c46da8f331e360e3c2568e65041a1c2400580e704d2169c79b82c303ae215411681fb0fd1612641b82df1dda4b0ac23d14f1f0e0fe48945845a5860fe48695843b086611488f83f5226d61161fc840b2225610e7bd8f7307e23daac20cf4121220fe4845509ba136444c87383fd223d60fe13d827d20a160e689490a12b7a4192c19d4192c6b035cb1a5817a1ce101488f5635a05e101480653fba7f63d747bd83fd1ee54fee9fd840b080a43ba9fdd0f9080244da9f9c0d7205d4b0e06e8fd4a1a703747f1484990923dec1f790f890930fac1fc8f5c84c701b411893171092098a84dd09b21f20fa489b509b87820fc4c1f505db02e424243ece4321151c1610981e92121037e43e87050f3a434482e805100963d3c1fc80df218d417682e8f4f08160fe486690c70892037a82ec3e71c8607a40f190c72106426c1f8860d219a111c22490d31f8e068c41786bb276a4fb4800487d8f3a1c1443e8f4f1c86431c86884210096078c84d806d0c1a4b0c82e937b1112210c046806f038208bc80052c38e0a1e7443e8f4f00964fea06fc0851f8e584c06f9419219943568c083dc90fb1c143ce80dd1f8e112407190cc8e0b1e743cc90d721a21df485e963530661c147a7932d10fa22a406e80d701c63f1c80090cd0122506486390d526a2417286ac4d10a1d1fc630692c28e0b1e74c2090cd30661e6486b90bd0bba4344b1a864b0c221df4c2190d303d2420c021931510f221f444086bb11ca1fc432a865103c64fcc84d82090e0a43549f39317218e01a446d98388e0b1aec32d91cf1be61ee486387052872168c9da9000b0871e74c2187990f3a4344b1a90bd30664fcc107984383d2420ac20d8330f321e748689635217a07a484193f3041e0834869844f1f8d60ce3ce90bd21a218441f39832b07f43bc1f59112b07b42f4882908720c260f484e5839a0fa4174c1c9052b07b0abc13e82eeb0771c242d19408b073010ca105837841e3842960d2c1034960d603a9228ac6b58d486b5601ac0252baa7dc56b29f652bac19c3eb080a3d3c9d390c6b0631544260582f892a44dac16c5370a52) (q (ReplayFast.packedGroup 6 0x3a49e64877874a1edc29e83370a6614ac0ca861d185a272472e85ef0be6394c73183ad1cd100060ed81e51bca201c46891eb0d761edc29e87b5066e14cc29587b3032a00047098877074a18742758c2d13921dec2f982ad1c96397472993151cd1392e9a681bf045a46547048dfd262a385243bce130002076c0f28de5100e23448f586bb0f6e1ecc725806d1cce21dc73c82311b623aea73cc1bf055a46da43bc335065a091430b89c91d0e174c1d88eaf094a21dc98a8e2324463af2725c1db03ca384c000880711a247ac19a832d1c96091430b89c91d62394a725ce5700ce48ac6fa4e1383b607946f286bb1c26392c7338e5700ce37d2733d34d00da380a725c331065a392a709ce131cb70cc419681db03ca392e16c88389c27384c0ed81e51bca1aec0248e4b269a385c1588df89c9737d406d8e5b08324a6a709c331065a076c0f282d90002379435d87b7066a1ecc72582431cf2399c9a682311cca384a733c7b70f6637d41198e651ccd39e60df8c9b1bea106406d8e5a9c970cc419681db03ca0b646f2880711a247ac35d83351c9606fc8db82452872553420c8e53252a396a732c6190d79392e1168331065a076c0f282d9236d39263c387851ce9390e92982429bcb07a40ed81e5119e201c77b4db18c2e1af24e4c7b70f6a06541d185f50b950eb62eb84a90759239611686bc900f1edc29e87b5066e14cc2958195100e0e9447285f5185a172c2fc8619139231ee9098c7b19171e443c38ee298f7167492d86cf1df2111c76849c9939239d2472c7b70f6623947278e6f0c024ddc9888e7b0d7e3802472c3a50f6e14f43da83370a6614ac0ca88e5185a172c2fc861918f63a6474e878724b531ee2e993770c621e1c78049d79df24ddc74a48e58bde17cc47286011cc639a4365930a91cb484c9dc8efa900f1edc3d988e513ae36d4645822d1d06201c7298c7b2622185c97f48079d8a510c42088870fe21334752806d0f66174c988880724161afc3be93051e21322e6da87b31b6239bc64593109b6b17fc3008e569b631edc3d98db10c2e1ad435f93111d4936c678887b30f0e1674645c6bf0d7131ee72b8e531cd61e1c40349d78f6e1ed40ca83a30bea172c2fc861713ae393c73592130f0e398c2ce84470d9e396a4ebc9d71392484c3c8859d0d9e287c4538eb7088e3aa250fd161088e3b524e4ce7f247a1e142e7859d0d9e27224ebceaf00da39d490989011dc61b3c93a48e591ca39c475d925b0f223aba472cf050bfe496c36393770c5e173c75288e527ce27243c88900939339e42238e7292033b742238ec891cb393c3c88e5c90fb08c4724485fa53e1aec9a68e6726c6395a42ec5d30ba23a6a42ac48d2855212630693b5230a384241ac3550f91169e03685a69063083c94e4813841e3eda408c3032ced201e2e983ed25e11c2625485dd0e11200e14494408e0b180431845a78c02200a2d1c36b0a8e60322d0c5070a8a4f62272c69724c112e624480b905e1111634286dc85e70d2c3358e9085e315b42a3935e85db0d448dd42c3817611fc9c941a186b61554a5d417585d25c7a067c37f0fc100e62f08900800f083c418400381be1e640038003019e07a40f1909d216642ac84085dd095200e2067c007019e04a642498171ed5033e1f3800700064feca0c9635005f48447a4400b81ae4032001c77d0f321e7406f8007001600bc001800b21de0f9c094900d045e033c06b8f5c819f44140f4908704fa033c0ba983521cd05d6306928d25364182094d10507ce5064873884903d2417413e80cf25360b0c1579060819f441402384c7054e4b4c81d40038efa1e6406f80070f3a002c01783e7080a0fac00188db1ed644a40f485dd0952417401cc04323b65082001c77d0f32037c003879d001600bc1f5840507ce033c2ee84a9007207a49fd8f371ed6506415780691e5e08bc0c7883d107e47ac40a9477099a04a400181bc819f1df43cc80df000e1e74005802f07d610148949143306a3e1a01cc77d0f32037c003879d001600bc1f584a900724174832827d071d00e63be879901be001c3ce800b005e12a42ee84050072010c13e9421071e20bc41a906f0d762394a0c87091fee168c9da403987ce18449d38f40805f0f9c87c914f226e00bc4248f7b3066447a017c1e92122010ca10882f0d7600bc46d911f0c1a510c9da822d245640ba017d5bd20e5002e1f3847727f6426c0f481e3271e236c266800b005e43e48a7909120e6010c1578069284220bc35d9317031e45341179439205d00be1fe9105210e60f4830885d055e01a4409933f2489002e84e83fd2155001e003800b007200bc855403980720fc4067984303c64282067ce43081648e47a44039a14e00be0f192393085002e00383e701be192c3ce87990efa00bcc21804b03d20efc252800b2286607c1c7929b20dd002e003802f0072610c32583e700960efc2ac81e90016037c3cc80cf229e447c848827d0bbe068441786bb26522384156907302ea13148c0849d2c8905d60ba8e0e83430684a07820f1fc611548a541758f32453c0f490910bbe037c13e84a50ca2192c308877d0eaa05d427485830af641cc47082af05e220f4176922d071a503c0c2815b1fc505d625c83a3097a10fc220843522963f8c11285cb0d9a1c144f540cf800e00bcc21864b07ce) (ReplayFast.packedGroup 6 0xc9429585392856112426282271b69188e311840d287d188e3db853d066e14cc2958ea91da630b430c8ed51da21dfc363862c8287018467d8143081e101c1fd862291cb4bbc19a83251a4513d635f84f511ca3b12287c5cf0ba2143a311d31711ad050e67d87870286240475280370c45240667d8143192e24040308cfb028603744679317269a39541168e991bfa37340488cd3260e38b403b818f268e3a1a669ce990f6e1ecc6d88e9c992f2174300862f04b23952311c5d30f6a1ec414b85f30e6635e4252877d07624754382414380c24c5c311814301c63b420a1c62319f627243c387b50f62185c06e8cd3028636fc6f888831a823a246e98c971bc135063da87b11d9a3bec64bc6cf27c635e2441c2971df611546f0414399f61e1c300806127024d3431189c90c2e220c72a822d19a64c1c06e82ad0f66233c94f87f1099a1cfc3a486b902860c140d48301192e093c6a041438f0e079c6f281431b5236ea6f2cdc11b533a243704cd381c63b52441c9c90c32038c754462380c24c5c67d934d1392395411680dd1bca186430b86231c063afc6e893070122220c7174623939233ec300934d00c24c5c31188cf11aa0b7c06e8de50c2e4a7c9c082ad0002334c9a68ee31b5238249838091283638ca669c7f1099a18049bd846111e638f47128cd31c2d37962248dde8c47018498b89c919f61e1c0f38dbf0c46185c6f246239b7e018498b89c91bca18643114de5888e3be26dfc6cb1b7d188e4e48e55045a1ecc31186b90d7e1b4c6df8efe9b6b0a549774d238892111c1134cfb8f0e079c77b478780021e1c0f94cd380ee03a4a1b4a598f6a1ecc3b88773099a0ab46514a41a4a24daa3c3cca11d060c941968331148218fc30886410c1e0b643c3839714b1333e39d8f1094b32ea45bd82e9171929466678cfb19a60b9c691478786620cb416c81950bd2327c299853914a23afc276878694a30fe47754a41832a17a464f8ca11d061edc3da89c90b963b1419683311d4a0fbc6da82d91e22294432a8a41056239b2528c331065a0b643d98e6d05622964528873b194536d675283ef0a5614e46da87990caa13045408eeb09523c2a6dacea507de1ed43d987710ee613341568e6d19474c3c3f84ca1800236da64fc7b70f6a0e94b694c8b874a30b2480c06111d3235416f887691cb1edc3d98e0091af3abc7478edf0c32272243bc4072711217e3bd8e9c900f173c360862c8f0f0cd419682450f66395c75d82b10462328c64e873b19490eb675283ef1b6d00060ed81e500020f9c1d688070f0e512c198832d05ae0cd43da85330f6614e46da84ef10be1dd43bd877d0c2e091447288771cae38bc75d8eaf055e1b1c118840919423274754849109fe327a43bc3f707e6397476f890110ee1b1c2e788d691cb39d41fb8e7090ef01b447093171c711e1e40383ad000207940ed81e911ca14cc29c84f71b6a0cc419682d707ce217c3c38eaf285639c472b8e2f1d7e21dc15784d325f6345471184bf0f4d239603a800107ce4fda454cc8b1d0521de3c287911cfd201e40380008f0f0fdc1f98e5d1cea3b8c480806d0f0e21ec2e786cb11ad217e42f83ed07ee3a3a42fceaf08063a1a403c3e710ed143e76984471df513d63638f04875b07a477b418f8f6e1ecc732400183d200041d6818f1d650eb600081e91bca1aec0f28e7703b6397c1d68e35253e1ecc036860d28864ca43f89317276a08b4156885f099a4c7c778418f800207a46f286bb03ca39dc0ed8e5f075a38d43da87b309ea38341178065276a063c43d85f9055a390c77944f583d2076c0f280011bca1aec73b8e5f075a38d41f28e5a875b1edc3d9806928120abc98b85f9031e239477840019bca1aec0f281db0f6e0cb43d98331100e23448f5800105ae13d4300934d0a1e1ed429987b30a7238ac6f78e3300de22a471e83ad1c5e13bc036877b262e185c71c43ad8f6e14f419b85330a5606541d2861d185a27242f785f31c5a38dc1d68e3a915338cc29985390e6e0ac445384f1037e38bc11893c11c71143e0349409260e070498b8e7b1cfe08b46d844f583b600046f2929f1c5213d46da8e5726f6397227ac00103b638a40f28e4f06620cb416b8de5100e234c45488e90a6614e427a861d1cd6397427893bc89eb143c1d287b70f6a06544e485cb1ca617cc734878d09ea39ac15986e50e9e134c72e44f58f6a1ecc3bd84cd09e9143e1d287b70f6a1ecc0ca85f90bfa27242e58e6b1ca617cc3bd87731cd213343be84f59cba12a4287400183b6079440388d123d600042fc86011c2636d2000cde50d761ed43d9800109ea4d340e09381045a0ab442f8e1f0c3a390e275877a9c3f4a7c35d931727020ab40e0822d269a14f43da85330a561ecc29c8e1f0ef6185c8db92369c3f13341e991b71c05217e15681e510be46dc6fc485f9bca1aec43d91b71c2d13d600081db1bca4a7c27a8e5707a6133442f8e1f0f6e0cd419687b30c2e37d672186bc90bf217c9298df49c3f076c72b8de5253e39ac3048e5c90ef012494d44f583b60794727880711a622a446891eb00920cb4198887705b239ac3c38e130b5a392c70f8e631ca6105427a84a5288e13342878e5c9cc708ac72e4e4b80e2383c1ea808c9c27076c1d280490f6e1ed42958539032a27242e58e530be606c473488ef1c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc1e68472946f2ae4aa78cfb04c2298a4e4ca3713922afc43b8883129e153c1d48ca1275624243fc886b2c5203dca5b8ab31a461642650ca370dea257456fc5591b0d28de4e48ca1157e21dc441894f0a9e5dbc2478a371a46164445d881b22fe58a48d593ab1b5603dc04d86f50cc624ec4b8954f2a7a24ba4e4c8770a9e0e9c1d185250aca2b7c43b888307460ea451b976f156627246c34ca190ee3282691c3a50752159c2b4856b153a366c5564abf90ee0e8c55f90ee985b30b42c84cfb8a9e33ec2c985910a0e15a454b4cfb869a22ec8bf946513c62ae4176825914112afe43b888312d2153c1d383a31d423a9455f919f0aca2b7e2c888bb103645fc8d58dab0136198c22f4abf90ee220c4b4894f0a9e1ee42d985c5074643e467d8559091e1cac55f8adf154a4414256916b23ce58a267dc877110625a42ac83a321f2334e283895c910732842cc888299430e8c8774c9781ee58a2474c48d11d121de43b894e98f70dac1c8487790ee11dc4b488e98aa623a251bcd27146d21de23b83a3185a21dc45d881b22fe46ac6d5809b2e6130b62b48956945325e42808962943f2574283897890ef11dc50f887712b9287e2a7858f08ee0e8c1d284250a0e255c4bc847d0c9e25c24ebc47f136112be40d917f2c5212bc9d548f387460ea42a888f31393130c480c6f501ee57a2479c3a3075260c2477c7b30afa467a474c3a70746547422c88e58cc6235e04d95f691070e8c7508ea50b2e467a43bc3a707460ea42ac84c12d36116437a86630136364242fca8d1502262cbb78a2890bb123cad048058f3e1cb2400c4af0379001e2ed80068f230ac411881be8e13177c02192c10e111e361a5866b0a8e1f022ecc04b230d0bbe3c482ee807b176401e47878f1a49121d8c0430761188e2aa88348c031d7c27645f59d061e4477b45ef8d2a3c12287c34d234636aa27ac4152739063e116818e852f4c548ea829688231edc30787b30d6507761ba85472611073e033846526b900f601e83ae839b193cad0414384fe2daa031c7b50f66187c165877280631964360866c8003050c03183e72422018c018814303ba00046d18eb3081e3aba031c0311d8a018c650814303b207741988539032a0e94310808100d617bc2f981ad036606c420881cd01ba035c6ed850f1c1907361d281cd01ba035c2fa84f5039d17d619885391bc23854287d2e90122056c9ea44f58f1a167446888d523d60b7c47784f51c3a490c6e044f580be21da208c4f50822073635f87b70f66073227ac0dd01ae376c9a58e0c8823037406b84f5082237249a58df889eb37849a58e14882300dc3c6930d0b39073e73e84f50b3a1e2c73a41cd8d961b1c3598ef880c7018c650803102860654743808100d606b40d983a5066214e406e80d71b9a37f4974809102b600b49a880f480c7018c6508031028606542fa806b1d5203742248dd080d71edc3da83a52fb9018e0718ca08067151cc074031800236dc018814303ba3bda018c1430f6e1ed42ff83fb08220e8c2fa89c92576187c2878c7b028610444e4861f039e07340e483fb0bfe233c94f9355099a235416f80e300c6021c018803300d6035c300406b8c46378c0358dc08c47188c03584491da9188e2248e308c03326409f80c901d237aa287c1430822272430f87b70f6a17d41d192bb07f617fc03181d91cf639fc3638e490b3a233c94f83d108c639cc22480dd1b9113d601b930c882310442878f0b0ba600dc03187b50f6217cc43b925910021df48f5872b094a13d2287c4111d360fec2ff80630c02143c9aa46019112221c40288d5010e037490980331b9a3a54710829f1d11143e26681430a1e38b42e88e9d11e63a3a2e8c7b50f66187c16a877a8a1f1344747441187f617fc0a181d90f6a1ecc2088e6f2772233c94f9355099a03746e680d71bfa01e4967809102d6032471681c5039201ac42f4411828607641fd806311d217fc9dc8e828287050c73643378f6a1eccb4a41438002050c6db42978f164a3a0a1ccfb0f0e050c41e91eb052e240467d81430d76233c19b83fb052e36fc06e86010f6e1ec442e862f0d7e10446f88de10a1e3bea208ccfb02861aec467833707f6180431786bf25e21df40308787052e48c46df884101ba221c3f884cd0f6610442e887750c2e0bdc4eb8e891bbd17463db87b122c2378c287c21f2db510463db87b30d66296478042978f0e33ec0a1884105be1aec467833707f60a5c44387f1099a03746df8cfb0822143c3be8cfb0f0e1ecc17b88830eea17443bf9415143d143e472850f282a17446f08e891df5143e7668e891ba5104667d878725e216742e886cf1106239476942978bea1ed43d882970e6612fc2878eea866f050c35d88cf10820b7c41e91eb19f618043c387b50f62104464b83ab0bea0cdc14b87331af212fc3be850f1d92235c206925a8a1f11847134337939217d41d187b70a7a0cdc299852b032a188c2e8850f1d7a3b8420686cf185a16743c28f068823104464bc90110ba018464b88771d361e2c7474c978c021c14316840f080e1b1c46b49018f6a1ec414b85f30e66129475284f58ba6101c99e441188ee1ed43d884110b9e143c14b8d790efa13d42ce840f088e3b72208c6010f6a1ec420882971af21df427a862c8823111c48083e7082236fc75b4901866a) (ReplayFast.packedGroup 6 0x2dc54b897104be1be44974a979292098405b8970914f0d3c4534a4589122a824c4c989007a286a4d0c3fb1ea5081e1d383a30daa1b44bc140b7934202dc1c6820693630e340c249a19c4a380c7128149016e1ecc2b08e1d1c1216044d0854715d6270c5548ad506d21404a8449a19c4a05242b08e090f6638742c08cfb136202dc16180b704b626824d8c0b71c4a2aa455289b1153a0da4bfa8341117623148bf887523a6587c45a817507222a5c37a8a2b148a0b8cb5b4def871237ba717d273072138b675c94ac9c57052c7044e29932a00f45754e25b00602da4c6c98d007a2aa2711c38b29d532361a783032ce52ace3fb88bf0b1929aea3688ba90bf0dcc49a40b7816e2522103c589030e00ac01080270b0a4cdc1c58a6b2eb102de2c485b300420064013820706a20d4c1a781b91566323406480b70ca6060ca1e92ed1d1902de103834f06a60d54441885f131602dc5464de587de403a646c2fb0d5a07148d44ab3840e0d3c00c85b306a206e4190837f0b76323418386512d5e34143568ab30491323601085bb191a1ab49078207069e16cc1a8801903720e54010801903de07b4329808c840f0dfc3d9858900561714ba596732e765ecca9f8339191a1ab418098070b82009c1038cfb1bc932361bf926d0fbe16046464e218ad215b44d84de58b66171439683a31bca220c263885f1c3f194c42e4e1d829215848cf4e1788fe263270ac5590991297e23f8a5e8a3311fc4ab431b82f20dec0a4802b0b8a0e5c18097b3067207dc4b884890aca24a418d89412da2255a18dc14722f220ac45c8591125e250449d851906de099c1a1831a9c2724d475c96c70b66006470a961b03720c1c7094e15b00e3ae44b4817912e236ec2b28e1513420dcc24480b92ca2059c4fb91790b0222e451485929c2b601c12989709c2700842dd920f00325afcb574e0dabea0e5a503c1672b1202e45034e098f665a22701c681298138062a686ff233521e62af88789bfb5c8ca4984b499f70e9c1d1868519f537e617586fd068222d4a38890b062255d26f8c55b0d06533a6f7c6ad049137ae34195349bcb00ac00c81109bc746346d64dc986d637226f0c3a307525a5a6efc36102b9376e17a93dc9b6b0d3c6da4dd38abe48ea6e8c35b054937361d183a90e4e156c2644dc9867a5d34ba94dc184ce0b9c39f94989b7f156c2614dbb8f6205242b1919e908b21140aa4db584d60bd41524db18c9e1b826d4c47f155123ce479919f06461f240a48da3924600f44bf48f387463a941d484c111e63baa6cdc3a707523c2478585409a47046c39b84f2954311fc5504cfb8ac202c422f49ad917645fc9db48a786060e5a2f7d25f0b150f366c883cd0bdd21e61d383a329d117be43c848d0bde220c5428eb9135921e62f78883074a0e8c43c868d12e2229c21389ad84be2762453c5ef10f20e8c2aa83a708b2009c00c868d016625c4010817b018e17042dd88e90d66366c44181e3048e229c53e901f1409229e1d185ef0aaa0e9c22c8027003221e434680b302fe366c0f183a90f6205242a0857b0b8a23a42dd86550ee207ac2e086b312e2229c52f825b13b9229e4748883074a12044d68cfb221a44c489f88a7214933ee86589ad8d2a33ea474c555110315f42cd45ef8bde220c6cd88e9110223be2be93ca910315f43d985c10b76220419587e30d6e0c8c2dd85b3091a195cba0826114b523a62f788ef110623a2477c1490aae23ba2f7c8830bde17042d983a70746154c43c84590d1e02c44d688e9950a2b8c4748990935b220c2f788790b66170434783a30aa60e9c22c80b10b761acc69189ad15ea23a44cd49ad9b4623a44d68aa89b4726344d6c48124c917be2f78881029612345428a7d152203344d645ef8b8216ec359848d150a29f42f78a909b370e8c1d28d91091a10926c8c883129d35062bd84ec9a472a3401e898a99f7098453c4cf7a36a474a50ec7330f55284e4dd80b91425271e4e380b9143932862bd84ee985b0dec95648318bb620c256fc57b0b352afe107884895670084013934494c713547d6488380320f9c010808d110528de1068fde946333dc48449e3a71612ca4e4c5810a81247638c891c8073010c01c491d87460ea4bd148f389522572441c3a3074a04a2440c3a70752220243cc5532a3900f601e80f910f20e9447988831dce0fac76048f390f20e9477583eb1d89220e1d283a707460ea484d88818b32165c2a04879874a0e8c4418477213521de99487eda30a508207cc03d074a0e8c07c909a895f101cb3540f9895e03e237cc3512e9503e607c895c8d2706440c987e889730dcc25c44af92ae11dc01e89690a0a164c45d917f069a5194bb78151095e24ec4bc8665831217261a78810895f24d423b803d12d214142c988bb103645fc45c8dab0cc646ac04d834d28ca24348bc85c90b8216ec2d983a70b8a0e8c93f947308be1494ad2802b004225e44948985071629ac0bb403d807a25a4474894e88b702ec6e143cd874a0e8c24983998ca6109205bc8f3016d03e61d183a923fe240456f40b792d200f643b854f185a272443b894f07320e8c45c88bb23de206c8bf84af2c5246ac9d58dab01ee026c01e86f50cc621e444096f708b624742478ab9152e553c332809d0ad2278c51b80b70df254f451840b78bba1fb446380f90d26)) (q (ReplayFast.packedGroup 6 0x52ba1d3c01912910e662be87dc80570cfc63d4027807a4a12010c019129225e4175893a80330f344b48399005600640108a971d722bac2a3846880430e6400c803d0042009c4c54399807a26d4015801902f20e6475c8e29074e22fa1ccc399132a006245fc3cd12d212244cb899b09ca2622015c02b117e05e41e689690a8e150c0a4877d0732006401e8021004e29140639201134a1ecc8cf85811452164c45c91791c26270a4d2c03d0032009c010802b02f2262e0639201138d22fe015817908d1217e23b8d8688d30e6400c83cd12d200f40108027148a031c710920108d226ec12c89a488d3164445c917910be281a015c9d70056255c4c583cd12d222fc1e6896908d20e645228591117224348d9898493af00f466989b58b0a49b2015c03d0e6e170401589b5138f0e644e3431b86f20c6a4e3c971130a24a4b288934936b1cdc01e9581130a1cf4369498f8ad652a2369c03d0e6e56044c2873b0da5262e1cc89708057334c0a5801903fa00f41bd83512ec2368c01587b1067123ce24484e586ea1392015c02b0b8a09dc34692b690230dfc8f043a986f6472a1d3d39100310e66c038da319f600661e68969003224bc491950f12ad0c6e17a941c80330e9c2b194cf0732113c1d38019063600ac1a9856302ba045c1e694f11c260a64b3b43a787520c6c1a98399005600642b083a7089e057408b881111e50e9e1d3803d0db20e9c32883a9879a25a41d3831b2f860e6423b888302f20ea445d917f091e27645468a892d622a021d4c59115ea15b44da43a787320f344b483a71c3a159423b898a8637263c1d4831a931f0ea40a483a70aba467c2b2839908ee0f344c5896887530e640108019091e0234c03855d0b6617141d183a90982130ca77898f021a1cb24c7c3072979262e497897105e625fa479c92f04a224d218dcdbb06aa0e9c1e689690636384a45fc54912452176b6188ba9017193c3d445c186fe1f7a1ccc92f1b22097c4b883a507460e6218dd73b063511a62b5898e88af3f6c7b980d120450e9e01e83cd12d211a42e08883065a14ac1d183a708ae387c3d98a910f6229f454685470cc627641a587c111fe2434a398a05066a275c12445c18a561ec42e085b30d1e5472234c8830f621ecc1e6896908ee11a442e83a707461ec42e085b308d21a3c295845f01361ecc1e688f308ee25a41d4932715c602144c5817902b638842618a090a8a164445c88bf121a202c0728a13138e2ab436189f09317262c19a832d007a09224c5c7b108d217042d9868f0a5629e242ec9d9151a2a14548446988d2220c1e689690042009c42e89d9018e29f4a8781791315366e1ba86a1017a51aa234c3a5007a220c42e8a7d1c3611a4762485d91e6217253cc021004e29e2479c7b1064a14cc196852b0b66171447983970602201256ac20f1dfd2a162b582f315092ab6000803d074a0e8c75b8ef91c8e3a5477786c70c0a010c2f083ed282129e6063817915c511a62348f0493af0e8c29583a708b2008401389d72df929d63f987c094bf0fcc2068f50807b00f452dc3cd12d123ce4798d9a93ef000411049f1a99a5fb43eb49dd860e5aa24ebc179018d02de05b8984931f15a455647db869e376a369c3a5075225044b18583026e13da2ddc20f1f75169e2b587d0840f0dc493040f986aa5d0201ec03d0fb602dc35f85c10b760e941d189d7040e1b4c87791132276263c2ff85d301f24234a0880371ee6076c35e90a7045a169a369c9d70fb633ec01e848f0fb61b4ca6080b70d2227740bc8ad50a8e25fa4eec7db0da6530405b869113ba27c44fb825b14f127c62a3926106d6220c52d49dd93e2096c53a49d78fb638b46d149d59eba38247b540f98ba6010ca08403d8fb60e9c1d1847710f203e4bc1803c931b5db4a26403d9b5200f470b40f981f21f6c342866308ee21e405b8a5f1b522634488917f0a8e1f041a5847f13b9263634894cd13ad03e623b87db10f2198c34280f91c2e05e44ea8da90a8e26343e049d58fb603e470b8179016e23fc48689d514bf11fc55649d58d2215ac3eb836b14bd26361a0834b13a903e63ed86d108ee21e42c480f902a211dc1d283a3131a1094546498d88f22632704c3ed1efd37ce1aa837f2d9116362b4858c95c700641d383a3004e02cc22f4a1b9be620bcc1b4a09941226d24e1ca1b13852aa62b6858c9543560c1cb4995932200f475c8ae2931f0e941d190ef22260fb489d47db879a1f6c0c487db079a25a45509675152e263c7158182931f26541e689690b6617142af8559131e1cacbf18507229d2a863ed8e09079a25a42e085bb007a2a8435b96751552543c4f8835119a638ac226844b2359334e1e6818295430f344b48aa12ce92bd62c985910a0e15b44df499b95ea00f44cd47db8b8216ec3ed86b295ab24a4bec89849373000419a832504451f6e1d2802b0042009c3d98e2502f2031c70e8cd30b021f6c09d902f223e454483984d51371286e56a95e31435282655c8a0909722b12712c3cd0f66563c70e4e09879a25a4b3a8a4519a644da6c3c3a7074615840588458953b15746c349b9953a02ec4dc4cd3879a25a454b83a5075228a4712858109da38246694e25879a25a454b89789c1338242ac8e2a9c130f344b48a97074a00ac01083a9145213bc3b7813895434f1c2af8e2a952f) (q (ReplayFast.packedGroup 6 0x345497c80070f4101ae02f8f11000239342998539010e3bdc2ea8141247a233c35d806b1c8213c498383e31cd901ae02f8f11010e3bdc0008e4d0baa050491e88d1245a01fc0c78db7006a233411b8e6d032e01ac2f68ad4846f00047268f111dee175491e88d1245a00d40d2827911aa0b7c46786bb0bfa000c03084612702389c15693a500aa1cd490687a102f20c220c7c07f26d1050602f8f11010e3bdc3c285fd0006103c2048db71db201d49cf844725ee3c1477f8e1b100e077c4678e6d0d7608dc03281c0810f1edc3da85e71bee487202fc00305c6017c77b80df031e021c00187b50f620bdcb858f0b175646c45d4408780be3bdc775861d27521edc3da80751bee36dc2f384051d49017e30e805f274e36da02fc8db1c82000c77580011c9a00d402f840f010e1ffc35d81410efa018c19b8e6d055a5d520a0ceeb11b639040008e4d006a103c02f808705be23542ea8705242239b2003d3a51c4d000e0018141000207d2001c007055e3a0c0008e4d028236dc19283311dd6000c78882d51e160a8c3d2827d0dca338c51c91fb0e120fe47368ea51d8a179c03542d58032000c78881411b6e3bac0008e4d006a1edc3da85e505aa172c64f86151d8a398473642d580063c440a08db71d063bac00382af000239340cb8e6d056247ec51f827b080a389c9d28ea4800700640038e83000239343db87b5064a0cc4308818f0c961e6400185cb1e160a8c13e8a26855f3a0c3be82af031e3c443c48eea800f0bbc00382af8bea3baa003c1411b6e0bbc77b82af032e0b54762806b000239347418035055a1e1c78585f11d4a101c2f58eff075a390402f8006875b236c3d48ba885df0abc0cb82d51d8a01ac74180011c9a05046db80350bca179c7858ea5284220dc919932d1dd50b5600c82af032e050474180011c9a1edc19a87b5064a0cc416a8ef70c2a172c2f285e70bc65f0478583ad1dfe088c13e820f18b10b561e082af000239340a08db70f6a14cc19687b3066214e416a82db1d0a1df495a42d5800239340a08db7055e0b544548e84855f0ab40008e4d028236dc19683311cda0b6416b88db1d8a4ca442082df1dda3baa0a0ce83066a14cc19683310a720504037807300ea01c470d82431cda3b1472082d7045e0abc2d98f1109ee135464e418f8f6a1eccb294141828239b49088019032e3bac0008e4d1d060c9419683970f6e0cd43da85330f6614e4762818f05de1714276861f256a0b542e581e30efa1eac2f585f11dee3bfc1118ea5041e501c63082e518cd17167758ec5031e0bbc74185d11e221e2426796cd1aa90bbe7628eeb0a6614e46e58e40831f00640cb87b70f6a0fdc1f58ef71d4a18542f385ca82833bac74181411c82063c76288e123a220f491685c4831f00647208e83055e0cb419881bb05ae1edc3da818f066e187417780030c9628fc2e542ef837600040f7418f83760004299853909e24b840f7414183763bac0008e83064a0cb41cb8331031e20fc459814111b63c4416c87890c160ac40f780190f6e1ed49708613099a1d3c3728f0b0bca172c5278a3d0ca2098452641419d063bac0c78841110e20fc430883d245a06ec19683351d8a0bbc0a08f05048a17149b1922b1c3517160008e4d07e20fac76c8ea50892111c6f381a31dfd16ce00087b50f66326cb1f80032ca50bbe0dd8eeb1d0600047268533065a0cc429c8f1105b213b41588e0f1c4e09ec177414180da18340dd87b7066a0cb43d98617037e0ab40a08ca3099a37d20a0c61707e20fdc1f58ed91dee3a9436a8003028106fe30b87b50f6646e43bd84cd07a60fdc0018ef6831f063c762860d2652510c9da82ad045a46dc70d418f91b63c4430582b10f2206fc0c78f048a7b011c94d452b8a7a14ac22f45a1a9ae3374672451988fe45a2234c49909810f3600c82270446024490343a7865e0c8415043a5af7a2e521d1c015260107362448d44816f03dc8b3403da8e645d493f4027867e05d2010c73b295d006652d89691246006454e83a70042380c01e4021874e009c50f8a97130a36444bf97c30caa0e941d1842508ee603a00cc0270032008450f810d1bc1008637a83a7152e1c6c390897f130a5f0c2b5961f121221ac28c859080331bd42d985c5004200646dd80b70e65006601086f5004e162400c80b712ba13e442f89628043009c2d985c514521cb40108dbb0aca160c2c083a7074a261449d8929067a36b41e6886c816f0e9c4418a97123a26144bf894f0ad6151cb0f890904c221ac4b8859108ee0732013c019129225a44918027016e00f61308970804f009c2d1803d08d216842c98ac508ee122443c8ab888d315ac45c9179121a52bca2886d31252116c4ab403d804e168c4bf80270efa11a4010803d0b2611dc23f892e807b0dac01e88b9118a243443a94510722096c12a833d139e27ecbb08a22925f28ac19e97ff10f2291242fc583030d009e00c894910be24bc5778027137e0da4a848aa4925f2a5c4c2485f90be096c497485f92f2098412a898b1322217c49a803d2ec20dac45d88c522fe21d44bf89410a8e0d04b0f87c107221bd433182e5253224ea4c8c9691245262e4b4803d1316346c4c8498bad0e25c242fc85f0b2526262a493d924e600aa4b4c5890032482245fc4890b2511a60868dcc879b45e448691651a46) (ReplayFast.packedGroup 6 0x7c0ca96bf2ecd2a3624995a6951352dc0ad9282950f1bd41424a85803e009499b80c8950315c4a578c1b122129f613394be94f3065c0cd8383026e1d8c1704a598aa2166a509ca13149b0d840bf960714b62512509c937002e00a40888a59149a247c4ac8a4501fe057c3d8801f004a5c8c40c9179018e254c53c80bb06be284c7c54a798332066c05d95891bd25f9a526c5550e321314526982694b3247c01480170222296449b4a75891a166a52dc26112d9296652285550b7a005c00f8eb9124a15fc2cd848d011a48745268a130b6a005c1df8197032a252c4ac80ff1f363e747d18f151f423e7c27d92ae949b31e438c8447098d291600b80251d7202ca132c58104c928fe00b80290336065415182a10e42044a51ec1490f620d848d742d78b7a065c2e3819b05ae0b741c287709457151cbfa4a2993da289e4e686fd13dd288e4ba89370dfa25ea50fc57d1a09286e2b685790aee35b2509c91f014224aa330c66f14261f8c292853123da0c843304a13863a0ca48f685290cc128262959256940f1dac4914a0585ca5e5a501c6ad0fc927ee309937893e3071492449d99e2e3c4c79280dd1f25275e244847f17690f3e12483cf04850bb617688ba939f22e428c49c784925b7c2f849c382420b9c39f836f231526fe27e96829377369c0b249b58aa20ed48f98537098526961e185032239266e346956c932f1eb42a58864932b15bc23d83c308e5264610297fc931713fc2428592930b116c4bfc8230a3125e644187e092e3159c4214969894204bc2784963804600743c8495d8ed61d940434957a91e45b4015494fac8a005494d49498ada57aa4a0c3610ac6042ca82493b8ad615143f993b6926b15f40674845867e2114015492f903645fc8c744c1898a50b4260492988261e9a491c5810fb924762aa857b0b3631e438c844708d123f640d917f2c5246643df48e1a2f249fa46ac57d0aaa1f8444187e291a351fc93f421d8dfa0bac95140618a9a03fc6fe4035806a01846e393808433086410e8338919b1844377808691531f24292852d0fc246bc230488987e6122c958935c910f0d7caa187c723da19dc04348838c2e47b432d81188ebb1d74a06487d80f60f7a43cc65b0c32021a430c2f106163a4242fc64f0f41210e2a2858e801f059cb14800f2355210632886de90770ee40568458856343448a882b12155201e24b856709b11ffe19887b1064a000415087328fe315ec9c647cb8eee4f243b8401980325d1a3c8c0192f0d1e1e00c959a8e9f0064bd64735803257e2386c01920691c2600c95208e0b006462f46d38032575a35ac0190e1904b600c812c8c630064953461580324f7a306c0192a95182600c957c8bff0064b9445f5803255222f8c0192b71174600c93d68b970064ae045c580323a4a2d9c0192c2d14ae00c957a894f00649b6446180323a5a1f1c01928250f3e00c934e8583006416043b1803252d21d6c0192a550cde00c955485df0064a9d42df8032549216ac0192a350b3600c9506855f0064a9642978032546211bc019240908ae00c92a88387006496641c180324aea0dfc01924ed063e00c87ca8233006408c40878032172a016c019005901de1a78e0c80d716043ad87dc80c7151c2b58a7480bf21d4026c2e52e3d001e62780bb182d000e02f804d1dee001c76280031dd60fe40f58db680bf013477b800300c6006400180071d8a013477b805f031e1edc3da87b300d63c1430780770b96021c547418f8f3a3c442678eea810f13343da87b30ee2333c54340778c1e000472687b70bce178c3238ea514363bfa035c0190d2206ec0268ef7000e3b143db83350f6a0cb43d98245046221f45018cb10d2a596c657405f809a3bdc0038ec50006017c782806b1112210c0f093ff1cd901ae3f8806383c239b202fc04d1dee001c76280030c1e1edc3d981e103d639b46db860d00da1fc44448843038208b407186b50daa3b62026c0071d8a0e7400180011c9a063429987b30a72175477583f7009a3c1402f8f1109da133c3c28d591aaa0f3c17f86950d364ebc67f405f809a3c140038ec51dd6000c02f80631cda001c762804d1e0a3bac1fb80011c9a1754a80405f87ee17fc0008e4d0baa1df43cd86311e162344467922d253e36f49bd93631c4e390470d80e9059a01dc41d813f1cda13340ef93551b6d01360038ec51dd60fdc2ff80030f6a14cc3d98539009a39b430d805f256a0b2c0ef879b0ef636dc78584cd26aa4c6447e405f80321ed43db80071d8a3bac0268e6d2576186c0cb83f70c4a000c17185330f6214e478884ed099e1e146ab8d550f421c7c37a870d0be2337c6a68ea5094e12aca38826705fe33fa026c3f7000239342ea806d009a3c4491e93190c11013603680011c9a0fdc2ff85d50c2e29643be87050386233c156929f037d001e775805f1e2214cc19683310a72001c752804d1c8213c426983e31cda0b8415b8cff0806101477b938f1b6d0136003805f1e220134a128ef6809b00047268ea50bc2010c00187b50f6217f43c28403052e08ac9478f0b1c4e234414c80e923d639441d8804d094a5e84295400780be01ac31086131dee001c043840f1b6e0506025929a810f017c03586210c26001c03f8e6d046e063c6db40079e223bdc3c28e6d0a660cb419885391c8213c417084d3056e)))) (q (q (ReplayFast.packedGroup 6 0xcfc00b8029003e044c15486f505262b9c7878f1106c646ba154c95303360654154831d29d6108c4a9401f92a6153c2bd833f003e154424c8721230224bc27880f7241a21bc4228e232e3e295a3b8c91f001e25ec3b8836b06d20a44492943d13011dc6171833f033606541c88ae710de1bd440d917f2c5203dcc09868f055228cc3b8946112e91dc619f839110da243462c8a93130215d4a57450f8dea289a148c291060a254a211c57b27de0b8c4c08a3313a10a46211897b001e247c2da80170052171c14882d78e5a0444c09868e85230b8c19f819b032a0a443b78a3313a6269c1c88ae710de1bd440d8c9705510a46171898106d627441ab829105260b5cc098ab504ba277a211c5bd0b8e31643b982e305ee003c48f85b5002e00a42e3872d0222604c347899315822bc42a6884485af153419f819515ce0e44b4294330a1e21bc40d962901ee12b451d9091042627b20c5c81b1451047eb9c9556823b0d5c4f9400f93e2247c4bd8771001e274c4ba811d05d624dc1ab892b0846553c4b6411d92f627c44ba891f0ee2003c19f8a5b143e047449886fd06ce2b9a08eca1f2d32274c2a7819506ae27e41b3968514ce143a007c029003e04ec19f818b12ea246c4af892506d215cc16b8a231b5a50cc4dd827910da21bc08e811f22f2206c00742d792ea0b8c17482d71279288e2a7833f1492242c51187be94930cfc43a8dad12491a3e34789932bd128ee0cd819526cd28ce1ab8a1293e30e340c0877113e215f4a63801f00522a1409f8e8c93e31dc41c585c7071a254c3d985b50b7a066c0a587870561255e17b89f08ee31dc44a9895705c628fc1ab89cc93e7066c0ca89ef8546240415049578ee2254c2de85c712ae1dec17c89ef12a628fc1ab89f293df254c51f8357123e0654519825b13dd28ce1b5833f0a9e28ca4abc77112a6247c4ab835712f6254c4c089d186d628ea4abc77112a6255c48f895f13e60dac19f839110da2434a13825b13a127ce12d89f294770cfc0cd81950a9e2b9cad6884494672b9ca41884492af065c17c8a328ee3247c51d89750b8e16f43b8819712ae0b8c519ca9705b927968ba96fa92af26041b589e512ae2b424f2c98106d60cfc0cd81950a9e292457388450dea1bf407b8a3305520d5c12d89e494930dac4ab4a3b923e0cfc0cd819514922bc452b8aed159a0d940138ae710de1bd437e881b147658a407b82a906ae555c4f94a4986d6294c015886d121a293ca478a4928c62a62529c97505c606541748a5314921cec540841c959b295c1748aec949f2b34a138a4e98b315f49f74c4f85ca305e1a095770f7d2bd61a082eb1bc622d2577d1e52fe92bae2a3961e95cf5a7c1c849d38296274a4dfc121137d2b8e6e196eb29992abe39b943c955b157cba74a8f8a0e210a51cd17f29a5269e1b48365134d28b62a3858e945358a4513c0f73025054e050815293d7124437049e9884e07ac21249db86b260524e6c9cd04b624aa4e9c7b3071646ba4e6c0251289264e55689588b1b11fc2c64987a2da5d4a20ec41d2ece00944a5865305611cae90e84f28b77158c6ef441d883a5762211ca1f049e24c220ec017003e0f9c04642b1942629b412f89d2804b16ec012837f1302108c1808195004a0c74211819b054203dc15186f5130e0df41b185b50b8e0ac4395810d124a15e420e8ae72bd2264a20ec73d0faa24448bf897b1256247c1a5918885635764211841d032a009418e819b05420a8c2e3837f06f216f43b9898706fa065c00b801f00521c9c09c811302fe0234329841b01fa13cc55782b0930f00941bc893c884700941be8925084600941bf89808b770c1c5474423804a16ec0128379130e24f41b189370f5e051c2114987832e00942bc891106c620940b380b506c608c43eb41698d4202fc0b445bb86f624c2118c23304623fea211c2672f1624aa192c6bd0db90096012832508461ec451184230b6a171c01287b1064a1cb47854325860e00941928396884700941929668883b0c04bb340258332066c0128355067201743319266804b10740cc801f03360e54012441d945a10742dd89eb13de0d4c4c3854f069e27340ca842313da254c4f48a91117645ac4ed442393de0d3c2da85c70efa289c39684228b775d9c1a789ef0b6a171c328872d1452108e1a789cd06a6261c0ca95e921ae426407b983e883b108c516402586720524012841c88470d4c2118025032a08442dd4025802e00940594a2d8332066c57183388d1f1a3c51686fb14712aee1ff94108d1f1bf43818aba884701748d78423032e06541ca81ec8847108c1ca97668847108c1a9834f032a1a3c070908d041a24aa347c1eb002e009405985c30b6a007c0148195011a04441f3865308421a3c7e58fb91f8a3f7c9fe8fa48847005c00f83952ece108c0464ae3802e007c01281490166107256ac19903360d44be28dd706712b16346835f2f892ae61be8355235d2ab649b80ff123d2a761a886852f892a5e0cb801f0052066c09d96b9027d284e12d826113d5254e54782e3155a284c1a08a9d152e36b454b836912a52a765098aad151e0d04171819504b624ac17f8a9d1279284e509897a955b2a3c1838944954b0b9454ecc1b2e412a468bf881b068e2a4254bc92502f6247a4a9c86d22f256244a94a9198a25c9a547c197002e) (q (ReplayFast.packedGroup 6 0x2a5e2a58a96953b581c4b74a998df6152c2584a9787360e841cf87ad0df6516c4574999891a0e7c0a38a970aee0e843d688650a9e150c4cb80bf073a166c29785310afa49fc41487f708ea1a844cc8a89158d2a5e412927e9527160ca434a85950a02f405c8c3e950b32dc05d8c2295030adc01a4a7982b6571408b4a6d835a191c0fa4287842e0a1a533c6f52fd1296e2f8817694af05448ef42a188fe2ee2049d57f021a09ac1ac82f702120a8400095670126294c09693ba94a709ac17b8109294600b2527ca4f21fa0fbc8904a4f880e0fec8734a4d84d63742524ca0d0a2e366a1d8c1fd292e37bc75392cf0eb21d4c1d88226948b06a4b1f4a3f86a25cfa51ec39f0742219251dc38129c528ce28a85130e76135a514c34d1d2118d62ac95e9275603dc48496490c69289e327848f085d288e17482e716c9285e5b982e517311f362aa87cc942b33b467a8d770e06363a2dac63f035245bc2da923f04021c3c043423f847e0244af04a138a8e51bca284a1186d60d042d1854707221e243c7945f2f9d28361ba847f0d424982504c68523b1280e1bf83550abe08c24ffc4d3099e415a4fecd2719c127e685582b720e527ce1c491ca93e31224a8649eda0ae416c267905893bf2d9c58180ff1741258e140896293a71b943c093d292c758840d2400f801e258a4afc00f12bd252e007894a8463003c11842a9801e0aa2158c00f05610666007819885af003c16b49d1801e282243cc00f10f12576007895c9107003c4414887801e221a46ac00f11a90f3600783cc8033003c00c49cd801e327a3a7c00f0e9d1c36007870c937f003cac94705801e1c12369c00f0da51ad600786b49377003c645412d801e04b2318c00f0c61185600786148b87003c2e14609801e18222ffc00f0bfd17d600785f48be3003c2f845c5801e17122d9c00f0b6514ae007852a894f003c2534461801e11821f1c00f07c50ec600783b0875b003c1d64337801e0cda177c00f05dd0b7e00782de85ab003c16a42cd801e0b32157c00f055d0a5e0078296846f003c11b49b1801e4a22115c00f045506fe00781be831f003c0c74119801e0462043c00f010d00b6007802c80d301a499542d385a61f22073c4ad007e039a4d3c57b23f9003e4e68209001d264e2bd93ee930f1bf484c49818a8e14624bdc48905e525e613387e892eb0d5c9e4496da8be5fe24b4c1ad2a69258e2ae82372301257e1aa861492b31b7c32d86e092a755b43318e909297030c060802d025a2b6a4a2c651009307cc02481ee8827104c9d2493d84e25342073c0e71b9d1d5e3ab827305b51f4e298852f25061f4ca5b49378c965c92498c48d2d3524ae1b097cc924b0054008813e8b870be42e147ff8f6a1ffa403c4f9100d086600082189077158441d491f86de26fa010c56b0041200607f8e008083010440040318b9e00c2402c5e5100912be1ff84ae919b154456f419b8336233248dc6d12f7124662c1896891c30d44b3b48458712280a3b8c01512c511a62a88468839f0fcc0e7472d8abe5fea20ec32908391a3e33c95788c1b10649d045cb869a463a253d537094d171e1c496e48b870e0430645bd8ae2516215cc33d057116ce17c85b28b6b178cb20428780020a1a211c3792a4d107619a85ca85af160492e899112b906662c0819885631604154c35506fe08c64bc926c833325743f0419586fe53aa0c5c49d098500a60fe92dc803f38bc2c7401791c222e2007c92b001e007c00b4025846240cc11790b0802f0d440cc8195044202c41a897c50cc606640ca822101360aa2007c025125606640ca80292f8a08948b7835f06ba251449b809b04aa003c48f8195142e28340c5854f235627f44108017121622d450a4029804a24ac01489448553247cafb897a80531a1401441978f6234d2014c93104ae25b2012c92b0b8616f40cb8029075200943d98a9d0d6500a64a2892b071a0654154835f1bd600a2154c2a902a20e340078188855306640ca891f06ba58c2148c3890671062e19f8aa4804b0dec56a401f804a1ec44e6835f003e46bc56a9544803f0aa44e6835f032a0d8c148801f07260decb3c818a85230a441c382d7056229b412a8a1085af27341af86832f890aa64e6835f13a6009416b837f05510b5e4e6835f13a60a42158c26104b227fa154ca3d03050a460c38025949a00920c5c96d130224c4b1e8924823b0cf44c34025804a52044e64025948a0092014cac5056100960cc8195004a0ac41af8220804b06640ca83550442009200fc14b0f622ae200bc017001e26c200bc937003e247c00b8029070629e40889639023a062c39b898106d62464be7418b832e066c16c82e30056260208ec54910de21cc40d886b2356257c04d85672686164427f84772e5e252a00fc91f12f624dcbb78958801f007c007841c82270e0cb33400f92f6044c007891f0b6a005c01485c705ae25ec00f811d123d044e4a9801f147e0d5c007857b27de284a00fc00f123e0a4439b818b12a60be44bd893d06ca254c17c82e3067e005c014801f15ce044c37a82a88317003c48f85b5002e00a42e3818b0e5a0444c09868f12f5062e48f800f05c60cfc211897b124a25d41b48dad28662b9c43789590dea062a211c91f05c625ec12d892b06ae27444e9898085230a44007891f12f61dc44a982f905c6) (ReplayFast.packedGroup 6 0xcbc13881cb125a0f346ff488d806a259c2b3888c995f0e841cf8cae99bb00d44b387ad0ace0e841cf8179199f249c657c14727b524a61cd839d1d5624a4745401f87420e7c2c7801f11720c3c18688aa992f151c1a0801e932f11f44cb4aef8a8e2bbc45a4c8b90d622fa56fc39b07420e7c7518e9f27b52b5e25f90f8803f0e841cf801f062a0c5c9ed4a7f891211fc54f4a5584ba2782154c55b055126ae1ce83a10ace5f424cfd1e3117a163a446c3a1073e4f6a319c3a1073e3b949ed457387420e7466291e912e100d6446817f006a15cc49040359356129401a863319b915ce4cf89ab0a9a05142b9888d006a0e6c1d0839f0f5e148c455882111265c8c25984b101ee1bd44b089391b6a29524cfc99f130515ce4cf803514fe15e42b98ad694ff267c446817d006a26dc2b889c4933f22340bf8a7e913f227c18a899e94ab1ebc0a28adf0e9224fa4d5c9ab128e29540bf898314ff05f453f892695bf0e841ce8c8a94ff063c4be803512c21eb40a389350e6e15f431983a1073a0e7c2b9894d1242153c2918a3d105a2274ab284d7127e531c6574a559356251c53f8a54953305e44db4a7f911a29fc4bb895b2f2a18cc0be8a990a9e2a2c4e0837719d92a660a289270f5e0e841cf857910ca326a53fc88d153218cc0be8a7f124e0e740a288a1113d2a6601a896094ff140c4a6489f8f5e0e841ce839f0ae21cec44f4a5582fe24824d9c39b07422a6246bc37311ad22be2338dc2806b00d4446c9ab128d166615b92f882330d5433a8118806b15ec9e58633000615ec1cd85a50b3e0e742cc888d1dce447c87c8ccf2422112421c844721563f8c2a084df229612642709151285627e48488213006922362bd93ef02fa18cc44688af192e249c0ca896f12aa03344c148af94fe33ec55e8ab7152a26cc0ca80cd158d223623b857b27de05fc0be892112aa249c4b78577019a22bc56f8983111a0dbc0c792810a1e295269ad6290a9e4efa691c027127d346eb2c86568a1f45fc40d96290a1e4eaa68ac151030133fe2bd931299f714244ad4cf5a4d61362672d4051271326e4128c9a996301448c349ab95aa339424893ef0afe18cc4d58cb1129933b665b847b154d32c6658847b12a932c6658895499a7134ca2a49ab8c660e744d589af136e11ec889913728ee511c6694ce593262b52667c39b073a333a671c0030a81265e2ba839d073e265a66fc07f243933764a6895b09f62582669d14509a641ba667cf7b21f2319c88f4c9b9936249a65bc9c115be2a9a658c36915bd32be2818976993f187497b4c9d87360e849db87032555326e22d8954992f2534284897695bf02ec56f49a386ce0da44d14c8b947a50ba55ccab912ed319e02580750119317e51a923b159d2b163d783a1073e15d456248d7817e2b7a319c48d0c66249c2bf88d7187f15542cd48d791ae25f2578c1370ede5e6a55cc36b133e2582519c6ff00c1267e1d0839d0ae21cecb60948e91af1eb457888d7146605142a78ab904b630fc3278af106d618cc1d0839f27de15942bf8865133e2444a5c93e4987f2b545784ad19036571a55cc55315712b36135962c91af235c519ca3302f6248246bcacd119a235a566caf1187e18cc49389771306052c3d9895b23a61becbb7890b2bbe24e4496887504aa009c56648d794662bc446b897715a22b044ad48d78afe296231ac3b50c6a1bd4ab0982d0cc6235c9414c3f8c66249c0bd89210a9e30fc2ba8954987f2bc40a2836b06821eb41d0839d073e22ac432881910da23fc488888d23560e443df94af01a603843c1846d1545308e37a87c10cc65582578c94702fa28ce319892691d315d41ce839f0d2a5d22319c633146612344744aed86c2235256fc39d073e15dc90c8166946728cc4c14acd9266464c49f4a33891a28cc3198eb90af20ddc1ce839f12aa24b405d9589104a20a440d87f727d611b4490848106c22a72519c6330aaa166c298852f12b63ae446594b724864a0a4cbd7070d2a51d242fc3411b5918ce566897d10be18cc4cb8c5915a9265e4be885f0c660da41a08983132e25dc5198adba2f220ac43689171b5a1e24a5749978c66265c4158917299a1a445468ad584c225ba4cbc369146518ce319894702fe2484566834d0a961eb40a383a1073e265c4558825103223fcaf5962929fa46ac49984ad125a026c1d9866323b129d62a98a748c67256c2a88633091a2ae2319c3770af2251c3d6814707420e7c0bf892112aa153c319958895a3258427e895a958b5174a4848af873a0e7c05d846c90bf217c0a3896112fa22bc4bb8ac512b62a5c566c57712a92b1624688cc95830e6c1d086fb0a964aac8e94a33ab122552457c8af130615ec2a9859b092626664aa80cd12dd22bea758389126626644aa485f946625f442f854b12b60ed44574ab99102260a457c39b21f1217e3d68573028e0e841ce839f0a4622bc433882d23c6245c484956509ae24fc39b8ab912de193c42f87a90dea0bf4b0f894695731d744c194ab12a928ce5198976956b0e841ce8aa582421364451882d2ac9136e39f836f0242136a519c573028e0e6c1ce897d152e256c552848d076a43a4450898318b225bc2408954914328cc45097f8954b051c2b987ad07420e741cf886510ce21bc44e890909ae1cdc39d8983126a251c1a083693015))) (q (ReplayFast.packedGroup 6 0x22e445d890d115645fc18a830d028e1efc3ea89270f0205e44bb894704c200cc328896e8013248409288a10012151c3d78893124e05e44a3825504b60984499892d005225ba004c00904662582159d807030d08ce092892104660acc0bc8927300e2662159c92104660494450817913820ddc159423392fa0494450856b1242110c07b8947046611d44ad836107362b5cb53966f0a8618bc2418a9e8a87265c23c8a82899311fc4aa42338992072c2c988c510ea24e411a82328993164c07b88bb112a256c259c39b074215142594443824a22842a1844314de12242c988b923de23a452e44438a8624842dd85630f6222840928149006a061c2c184c90932150422194c0899357bc2dd856b0f5e0e6c1d0839f0992163c9ed88bb112a1d4449586f50962295455b47518736115474545439c062482264c5452bde096c4f0447587360e842a289e31085072e24c855d0e4e5be4086957f08aa1322092c03512ce04944bb84750a8a072c4ad443fa98253c433781bf0d52281a0e5c7510932248423a8543024a00240e5897d087e0d843d8814912821cb44c185810a8210dc21a895d11461e0e16f979a887f0ac40bc89c5300e29fc21f8aaa88eb00244908125039625f43a889210ac611d41588179138a224c18b9509155511d64a3875112421e0c4c18475003e15b42b4960b135d11d617182e9127e1dbc1c2847512ae507449389a32e591e0e3b6801f0ad22aac00f85690ada26bcb0589208edb0bac49c47518012258221fc0bb0f061db20e5c961130622840e588a1087e1d4449385470f2e22d4484886b02f2260452e47978f2e05e43d685470b021ecc0a483a1073e28945308499021a55fc52e85690a324f6c45d830d22fe5774b86488d8ad229723cbc9b3112e2414a32830d152e15a40bc8a5c8ea329c40bc89bc887f10fc4bb447587161dbcb15443f914210fc23a82e305d224fc3b783850c66507449c4633826e249a23acac1192e15a423a886f10e645fc4358aeb0b261bd4242862f952a59bc53d4475868216040ba839106c61f843b78a42887f151c2d485a50b3e1bf410e82eb116a305c3a88261120a242445987f510d6234c3cb8593090a18ba092c921001200d421f89830c66227c0928ac9032a29a2092c7ad0a8e04945328893153104962a387ad07420e741cf85810eb606540928a6f1a0a01aca1e8a5d14021a444d48569017e051c4568474824b06542a387ad07420e7c092888d135104960ca875b0a8e5604348812514b9227e569819514e518ce01a889f15b22b4c3ad88f115c2122445f88b923de18cc4e095810d2222745534633806a2b640af863291e31d6c2c0803515b20e741cf8d0500d650f45538a1913461a444e08569017e11d490b8166914300d44b341258ad211f4092489f9142072c47889b704c2227c56549298ad22a6a478c75b287a0e34451c035030d228601a8ac90b0203f46828255141d227e99b8255141522761ce839f0ad211aa449c3a1073e22360a3856d27b5216e250812f02064eca403c7b109321c64ba2926e887f0d8401a839b07425304a788eb50dea10fc56e8ac70a8a3ae434084b113ea2b9444a88bb04ba29dc24481791552271221fc361100e10fc75c960713ce0974565443fa9e253041b08eb50ac648ec3d8814910b6160422a843f0b761284923480786c23ad401a88a11146201c2a28ac9113e29a2403c3611d6a2284a7886f5006a0e6c1d084b1112647bc446806b032a22743488a690ad2201a446d4f10dea0e841cd83611d6a228425888951176582c01a8ac909122232451c8a31c062b2a451c361032a581c53748a19562298444fc581140522760ca8a5c911b2aa44db485b8e1617ac1cd839d00d621e486e48178d5201aa403c39d073e11f423541cb8ada072a3c1c88b0b251db61ce839f0ad211b2319c36905672a9c23f8cb68397051c1cf83a10f5a151c43288bb1459002601a8967124200242a2854712b625f40e58233a9ee25da0e5c03512ce00242a2895b0a8e25f41b0872d073a5304a7888cb0cea1c4449c80870396249c450898304661cfc49f89d10c32447a119c03512ce0e841ce8cc51146216c4e1893f0eda274430c912a839700d44b380090a8e25f43be84cd2c16260c55c8179128d002601a8967073a0e8400487370395002601a8967073a0e8400481cb998a478c45e95b2801300244be82330396260a119c03512ce159c3d780350c66259a0e5c03512ce159c1d0839d2c16249c0e58385154a24fa0e5c361006a259c3ef869112aa049401a896708fa2a72092c39d073e2acc2354009801224fc01a89670ace0e841ce880709b20484159892702f2325c4a3400983961eb401a89670ace0e841cf82ad0466333c3d6803512ce16a40068009074216941cf815f024a05e440b858f27b6251c47888bb061a325c3a6917f0f061efa403c035133e259a119c0351356259a0e5c7ad006a259c2b3839b07420e7444f874912ee24fc0e5895b193a24e41ac82f90466046c403889d112a12cc25880f70dea529a119c26b006a259c16d8383195e249a0e5c03512ce227c4bb87ad0ace0e841ce946912720d1c66e894706d6163c64b8063292a22e445d8663113645fc26c87bf02361bd41718691006a259c2b38caf124e0e0c1ce888d29c624cc16d82dd125208cc1279211063e) (q (ReplayFast.packedGroup 6 0xe841cd83150b1e22ec44a84b1073e05149ed830f118a21d418b833b000a0e74013975102024a14a1e8ec32502185c33d430d867600143b7813709922a52080ca470e4e288200cc33b000a388c00c800d1142148c2d28737061a0404530857314c90c364508a470ae6292a080c009067e0c342d2873700320404450971f05ca110c2b98a2f158616a43378ab68b530c3400c88a10b4a1cdc004833f02025c7c17284430ae62b0c75c8a548ae713e42b94443861a1df4569855f18bd0c3600c88a1088600243d6830c8b4b50f40024523ac720012186c8a10a9205141d0839f061a4f6a259c44311410066259897d00320012259c4b30a45167e004834d0f5a22842a4814507420e7c4558797103222e447f80f7235616449d587c1013611dc457452380121eb44508549028a0e841cf89610ace4f6c455879709fe206445c80f7129a46ac2c8809b08ee5cba259ce230009040600488a10a9205141d0839f10da148c437881b02020014439886b1c4612ca291c97d0f5a08cc45544b391420024186934312c1110e2b38928800b0014493400d801a25f400488a10a9205143d689550ad228f445d8980862b2284119c56912a9003619d8233001a0aa600488a10a9205141d0839f1dd24f6a119c565140500363178983001a00141548585124d001600488a10a920014119852f112508ce450856d001215240a283a1073e12cc18a87ad069a148c4338a3d1042242445d93ab24d208cc0068a60862b12cc2218005114200242a48ac30a0e13e4574831515a514be3d6897c862b227c18a88ac896712cc3d6859e896700240a2839f074222842a4856d10ce242429784b30dea4eac2cfc00512f914be450856d000a03dc3cb897c8967002400288d3098e00240a2839f074222842a4856d10ce242400284b30cc636ac1da93711516126427f8ad28967002445085490ada0e7c1d081450a4620840ab809b2faa28f445d859108ee492a119c009028a0e7c1d088a10a9215b451e88bb0a4620b41194443800a22842b6862f001215240a283a1073e2bcc3d6834d0f2e148c4338a3d01ee208448488bb02ae4eac3e0859101361bd4934866308ee588c5634035910621e42764005800a0e340af88a2800b001401a855b06760ac44a3433b8c5e260a01ac8a100121524379815f0012054401a8185001b18bc450844308e900164508005001a0c32080c7190ab6002445085491d6a31e418e833b02aa03dc26384c50bda14bc3f087e30cb61182002c005001b22a40af89770012054401a97950309001600488a10a92224c187856d0b1e22ec40d8155112a22e444d88a90f7218bc2d483a10b4a0e742598ab5198a1d34475880f11c60014b91895a800b002445085490b520e6c00680050742167c0808707096112ce00488a10a9212cc567923b258a114456f48a9801222842a484830de73ba4449448389062282317c8a9001218bc3799795117e234e1a6897c8de70e841cf88a10012548c488856b11a61f5439b862f115215243d7814527b61bcc410895b2e46141449c894d0606202c4b78ac512a9234e31788a90de6208400488a10a920e841cf87af028a15ac9ed830b06ee0dd41b88927126624fc17e88bf12b60c34b9181370ec6339245fc00911421524379882102ae026c0aa80f70c5e22a42b583a1073e548c45d859108ee1ebc0a2886712125e544be93ab0f8222be37a86632c4518be00488a10a920e841cf87af028a15ac9ed86f31042548c45d847512ee5fd42858961129a1264317830b02aa03dca5b462f801222842a483a1073e1ebc0a2856b27b625dca9188bb2fea258423a8591104a24443eb862f115e2552454c947114215ac004854907420e7ca9188bb0b221bcc41080e12f8d1c161aa87048fbb191437047c58ab606fc3e246f3801222842a4814507420e7c3d7856b0a4519ee8fe83e500f63a32259cab1096628d2337c7b124764b141ad871b0a4e149433d866f1152118419386f30fba1aa416a44b391420024b9180ff103a225c25948ad91e22b8244ec75f0eaa021a421c20302591f6617a96d48f2f00240a283a1073e34d23a8c55b0f921f1418f86870cea14ac4e892d10c11198624f95b68c67099c17387d88a871a9433044c98932161427841258f021efa08ec3692865002600488a08067160c16f817680132484019811d001225f4092892702f2251c7018ad4824b256c2a2856b0f5e057c0a38a3d193500264c1800900660474092897c861b0c344ad443f92ba066449183890c321ada092c035087e0494b058443030d10fe2b182b1006a582c0c340a7814e02b40164315954e11f418a88d70d224e5450c411d823a00cca7b897c823b00cc4be8977001200cc26481cb087e24e42a1892702f2251c1b5811d0c5f249c2b587d528a21cdc49f86332f35150e004850b129a0b344b7895529561a5423e89150fee2272264c977090714044b0443f92fa25dc2808961130610fc4b7855d056209844a340c99d1a2a4c03d80970be2032223ac95b0a0e25da221c98312b60654186c4f912c100ce019830c862b45ac445889c861b0c344c1892702f2251c12a826112664cdc4b7430d8ada1eb42a38147073e0e8445588b913022552119c56d0a8e0da4bed4125824a2b3c2838ab0824b140427c8abc80670024264856b0a8e1eb41d0839f0b22) (ReplayFast.packedGroup 6 0x9ac9e4892d874e528cb2381ff020600b2495cbcb04c22e4a02fc33d00bd24a6622825f1831249e6c68d891a25248645f8c8891e3363412f8c8891d724dc23042cf859e1bbcb7148e98bae20b2471d643122523761a2815691af16c49d848d38cc657ea450c86b0a3120b645093568fd715b441645ab8fd616aa464ca6b0a31208e28c88232da1231e40d9172917f321c39e8c629163595441248ad92fe2522416c56918751ff62b687fd12911a8e5e782b5105a0d043518bd106d609545ab88ad164a22c440c886d072209845e587070d0a00a4bb98b09170246ac172809b28022db2458d179115f116c5d848ad8afe09849f78bca8d471a8c50f826117951a8e12a8b56800b1a8c46e8004915715d4b7048a98f6a4932401c14906ba02c4af78339100608a2451c1a922dd19b633688a191b2001600288b08b5700142d5489f800a231a3f5c0050fd5224e0ff812c905b0ad45c98893105a05fc50f817d16122f445928bb108b6209440d91ab2aae026c5048b3e905b2f2c0bf8b09105a553c59f482d979605fc584889f06a207f40be8b252ce246ec5e888250f6649c449a86b111c220b45d8848d09025b4476b82c51701227e9c8825f167d224e5c982b516ae17b40be8b2511262f4401e8bb091272d5c0be8b2501720dcc0bf8b0909222ec40659589104a206caab8893167d17b62f68b5682774e8c09d439b8dc2198c1f1839a91370d4434288e103fa1b840f382229127408c1a886852ce61b840f580e31e5d2236bef88fa90cf0becb9d831f288920b61bd835111c207f417d80032b3a1ddc32b86ef0672203e02e87ef8d963bd23e5cd172da235aa3cbc54b0e063322249c4931b611e3e2a9848d11011db634280b129491d360708f968de7109430e958c856b0ad45e44667876a289a259c6850162574215ac4b3056a199c5e7854717260d041308bcb04aa2d5c5d8856908fe260445c88c5121a21d4379870784b62cfa379c387036a4cdc5b68bd106d649841c887d50d220b8c172873729c62e020dac1fd06ba0e1c0a595372b4606d41d68249138e040c8c8826d0a72565a099d5e506b209ac17c94a702661dc4369867b8be25bba337c0b12c19199e0c484b389662f22297c569176112ce2598bcf056a14bc5d8950f13020bb459f45a98dbe1aacac644b3979e0ad425985a916ae2f34333852f179a2f2c1a684890a8e2ec42b4916b017a1a64514833b117222ec3318bbd23de206c23891ab0862026c09346678b0a1ecc2a3814b24da1a940bc943d17621a443548b090ad211fca8780bd069a164419d8b3f117222ec5de91ef22fe306c2ac8471116a10c45b681b7137d18bead187ca8b5316a45ab45ed84b22f2a2d4c2510df22cfa2d2c37d114d167eaf98c652e2e09da259c4b3179d148e23f85228ae718d47a644b396ae12cc5e8452f82f22c22259c5470965132623f8a48856b0ad40c3448398461efa23ac00506960ddc2a3859124c222e445d9179121a45fc22d94552fd21f0437286030bae199c464439fa37622ea187c26b2891002617a8008856b2f2415a8183061e0e7c5e78b2517a215b42a383532e962f2c5e684890b2222ec8bf88b5001a2db2221c69107510e7e1878bcf164a2d5c25c8bca861f0ad40c18353073e2f3c5928bd12ce61ab45d8856d0a8e0d4cba5842306022f345c08b6d06de0c3c45a439f979e0e7c59243a1917226021cfc54716ae25248bc89cf17610c2e342927c856b060c15a830b18860e7c6c180cd1ac90e7e1cf8029197d0e7e2418c4286170ad40c1839f088607f41bd847506161fbc45c852e861707f42b58c450a5e122445c890d12a60c2c1a387d5184e5b5418182f50741110e2218547099214bc45c91792b3e116c659452f8a8e15ac4c085910a4712246b344c9983e23cc622439f856a060c014839e896728345d844b1835246840ad8076856b0ad45e44483807a359223acc491b1603346b4444398923304b288d8a873f2f3c5928b572d16110a15ac39f06f62f3c5928b3f0696110c8bc890d056a2b8c0e28b80888722e44c08bb08743311c39e8c2a873f2cfc1288b56873b194452287a887375cdc1d9413f86ae06a413589ee81df03bc09f433ba8ca4794547413f80fa04fa18dc47d0d2a5f2a178c47d05e502fe1b9847d017e0bc218bc86d117223fc1c88a2d0f1e2baa187c8ff121245e443581670b2202d42338465048e54bc8934009869e09aca248008861b09ac17b95fe859b0d04a29916d02e90aa60fe899a82031624920401f820a52da00cc15f0305003618096d48013209448894552df61cdc08d831a800b007c08084830676001400c8af11142040400680090a9225542b482a90b22231443a8d23128d0aa645089550ad211f400c801f11420404285896f129a0b342cf897c8033228400f801908e908ce30e867a820300644bb401f8032007c4508aa30ad20aa200fc01f001222842a4814507420e7c080852f27b5040600f833b000a003400488a10a9215a42598aa714ba0d345608a95061a290c0ba82e906ca21bc4399515182e5a1440d886b0cc61bd404d96290b2603dc23b96f724960eec1de8435086e02de4ae8782803f2284119830f0202002445085490b1e007c45d82e305d21db440d893f016e293218ac09b2d090c3e00688a1111a0aa2080c00d128e1bd400488a10a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x200a4b7c2f91599249e2939402915f288c50b479baa061e949d2845912de117a3c3c68b0cf2021a22bc92700590f4e01480ca863710dc11b419fabde040caf2835d0292067a075c68d234e460c114401b81d602c400d87868513034c7f141b781b6115a00dc0eb2bca16240c3885b0b060d740a481710036067e03d82890386568a00dc589030e03ac42d95e502e202c4af7835d0292268475c80eb0352162403781870b0602c42b0814900361ed424f8541044a10ecb6b401b8b12061c2c180eb2abe5794058885b125206dc02d879b07ce006c4ce82790412133452984f30ee646e42fc861127ca067c40888af0635067e88f90911fc60f4c01d92a1033d1e6eaf780b10ac205242c48003136613ba0dbc0eb016206dc3c3c589030e160c42d95e5125205dc194835d035208820dbc0eb2cda16240c3885b0b0605c40db8289abca57bc058856106ba052403d86d3038610dc4bf82290d0a1a2c33c808707aa000c24a89ae836f16240c380eb10b657940b880b112521e1caf7835d029206dc14495f3113a13ca3c3c589030e03ac42d95e502e259b42c180b1125213cc277875f0a6e14e43cd89ab06ba0524af987870c7a1c7caa9479babde02c42b081490b121e6a4d9c5370f371e6c4d7c4591d8e11724d5d5ef0162573225ac6fb09690c6e7ff87cb10220c6c5068cbb1353141c66549a1838608844bfc0012c9925f6811845781a63f6a094d4f9095e268486d40eb82a216240c3815f0252115c8ef95ef016219dc1c3897d01d625fa4d1cb8b05ca2dda4cfc48508fe352a324d3b7178d18f631e8649010d25fe0fe835d029225fa4cec38714b5266e24f84f0933315a45dd4997891211fc6b949838a322eea490d0bd1e9e0fbc8634363949e2752094d5ef016216240c3835d02923ae422b812912420d8c0b888f103fa25f4075897f93ee0ce24bec1fd12f90d8e2c1817706520d8c1c388af12fe1cdc48c897c92ff15ac98487d50f96228448b497dabde0d7453c496f8d0a1252490c1292bde115c2c48eb90162061c2c1897d02e223c40fe89212bde0464058858306ba0524075833912de000411448f182325c5c478497dabde04642c18177065255b44b7c68b0cf2227427884f3093e1ccc4b7412988ae162475c95ef030e160c09b812f02d6045c92381288f3719bc24a4129abde014c023811901621e6c1849613117e25f40948a510856190490781ec92fb47d40f6479babde0464058856106ba05244be84e30eaa1d7c4b380870d16192c11485f703fa1e6c907976292fb02c42b0858912fa13b49ac96ab2bf61164342868b0cf21254bcf808692fb57bc08c8561029213844b3896f12fa48742dc85ad0e6525f6058856102920f544be845f25221a2c043497d816225dc11248af8a8e15144574977887627624b7d76b0f41115e0a48589030e160c2b0849912ce02c4a4295ef020a24a475c835d2f362a4c30e896108ae4b9cba1868b0be65a4c2f892da88af187424c85832cde6084001921d289612f421c807b2d260c24b098a51090a115a4b3d5290d1d258624c86b5113a254e1dd9820925304d40b582df124f070c9b940a5a34e1ec4af785610b06052424c94850a8210dc21a82df046e06fc1ed8a92813304d409781c3025e0d7416f8117014a05742948098924307f41ae814914f246b4110815d0432149c27887632f4d22fe0fe88be815702ac02385ba91e34e6408b48bf86ba58ba026c33d009922be6b084c9197920465f18507178d1f2e5db8507175d065e13881968e0b01d49be467784aa2d822f6c2551695171e12a8b548b0f070c19c45238dfa1c0c5e144bb86025aa21ecc2c524050a6675c86a2846316240c180f98d4603e4c03870682330074008811681f31c1c0bf85230d461c1c1aa973b02fe03f407c81190b76254c11880b1053224a2118c95302321a8c2dd80f90e0e05fc07e83550ac6533c1bf844f07b212ec1189136897753c42f5856302921ec433b948904360b4c04343d9933a032c81142998532245c435859304634f3c12f8fc282331c1c2f6837b0d460d541cb80f902fe53c42b194cf023203f40ad895302921ec4b9d8e5906724cc40fe820329de171c25f84bb0e0a08dc2918587046215047a6843b07b227a22e3c775128e42447f19151041a2482118c593117245e44868231115e1f2a14cc8f1053222fca2a429991e2097c49394548463312cbf28c4681f31c1c2f680f90d45046638385ed06f6056c0bf86a30ac60d541188835299e14c42f5894d12b653bc33a81190e2212fc382860908b217044e885c7092a184412281f10112080c11b41198d46158c383883510220a644a694cf0bd60dec4a9814906aa1ec44a395170e6204641699805047a08ec78c92e3008e045c00e91fd011a0f9c83990ab223e454415b8ca292b7158c1bd814906aa1ec40fe88e1032e0b4c07581492f66065a4a9c1790e0d251e1478bc88a47148c4a38d8292570eb436e47078d46254c49594810e0d255e1da842681df03bc12147c78f8e11824aac4613009254e4a987078e0e2e4a4a9c18912565a1c351494d86c253c4b9e86150e162532443c7c7110e550c4a6c6090eb260124a3c4811ac925063a98608803f127400f493f9d1a5bbc09649398dda03c425146898d1219dc043492d85ee06a4135892d2acd24ce0a582f70352) (ReplayFast.packedGroup 6 0x150432089d48fc720443e584f30992146439b89a9117224348d94263a28244f485391130d86098a02cc583029605dc09a82912eee5d7c05781ab01160ee419a897700b2197c08a41b58fc206d43f143db939e0f6c065801b0b12060c1a892dd016219bc194839703ca104a4e7c3db0b12060c2c48495019602c43a643db80360d44b9d81030b12052c2c1837d02f20e5c25d8a6b07b61a144dc86d90dba191c31d81e713aa50a411243db803616241a881792e7612540e683db14e620e44e74a738036162424a837d1442160c0bb8135052202bc3a64a6b86a205e425d837d1442052cb9d8a730d7229acbb8868504ee26e4baf95f306721af40ff861905be13ca539c35106fa28842c1814b2e761f843b2876b121e5e9c0da87872be65d7c53696c50c8e288a4f4c3b70d1606b432685f687b70f6c89b49cf9526327c4f447738ee613ca344c9cf197202ec61242d385a61a22538c647010d29be4dc8351154129b61bf819884970d4435c837f072e092c0f28a6494d746e430b931c94d32df45db94511775299610095ce92fb5c5407180db1e5d1d360db874d12f9092e35c8dd9049529863198bc094bb0dec0fe835104ee470452dc3a91c0a5e0252ac0cd173d294e61681c7052129460e88c2c949f1a545a949c98f662722526c4991b7d292e292932081334cec04c4a499ffa034c7e04a47890a2e7a522c5b12385290eafd9820947b3ff406b8f4a901b3dbc06b901c89ef46dc4f084f681cb164c40680e48ee7127c3b944f7af4e13da51ac499147a28d40464a3d8096011c261409981321ada51ac07100ea521a506ca0d0a8e2d7a506c591117224345064a2f965e289e2648b20941b2c5ca2a8b6083af075c27749af82f226bc2dd493d962e02ec5a94131826224f24d4c9a9141928960e183cc944706b40f8444b8442112c000854093bb0d444ee4a2180460054b8b80328d1f282c278410380360d4408185890d1e5aa250ec33913c22866bd384f0942f11fc2448d711a1e300c6758a7d1abd283e3da8787137128366af8d7f099232ea505d42509d9281e03c806f03e5280629d89e093ef05ac0c149f5abf613b23d3d4312f4e1e9a4f7c14d244927a60c1816b2f350f6e2c483db04b260924f3c06f282d226618397ae8f371b7c4ac86bc8d6b02e405e8b208207006c08183510d1e5e241cb468f860e006a31ed2eb1439104e2098f2f01ba3e5a20bd3f31ef5104e06b80d31e350f6e5aa850516a1040e00d81950b12104c2e4966d06061ae40bc80b12bde579434780cb0206573414895f1113a021c1ed8495039a22621edc3db0c7a5f84279441380360d44ba0801b032a1ae434781792bde158405884130f060c1c3d287a90c7e1ad2209c01b06a230c40ca86b90d1e162408c920d060e0e5c20983292b962272209c79b2a061e943d484f3082e104c22c4899adae06dc062902288bb046490680cb0b12540c27991f508ba125420b841903e5117622c845d13b2015420a889893c722a43c349e18a725a9419c49d5893e5a94af98086939f02f405c8c40938f0d1c1a28bfe85070a0c66449c1881e100c7a9439d860a0e72132c6b504c926be08c920c93572e3c0668b1c802f005c8b549a18b023412338c2010ce1258608394b692a71ca44a94929893213b403f931284cb1d6c3d0864f04c9147628e8a8e9247184c279474f8abe1d3a480c60905ad23c6b3789012dd122be24c887084cb12642c0875b04ca248c8cb84ec90075e6c3c1c75f12c1073623f848503991dbe2e795008d071a0c63c4457829a582200dc01b2b0d0a4622b80a9005909d63d981fd052106d63b287b3036a09dcaf9895c836b16b42d885af04ee4a4a075c56d26bd02661008226803716240c380991c46006a052c27529a102662c48187036a02942c48187036a0aa404c8fff036a5a1c4e34099803606d40758098815709541308b5a813302c4af782a911e23a34b498099047e0c240558ca881d7162407581868dab2d742838b54833f09545ad40eb8b12006c0da885b071616041ae80b12bde469caf2892901d61c947468201033e257427941b58b1206d40c3423f935608fa0dac01b1342006c4d781b52abe05243d98581093215742a094850162259c21b95d10f065b143b7895d061229b211fc8af16f106d62c48187036a200c7ff89c100364cdc9409285287a1f2c11f890f06121a9423f90cd12ba1b54bb141b590063ffc4e08589030e06d49cd85070b8d271e1308255136e141c65d49c59bb21f8a4e0c589139e061a4dbc26104aa332a4d5c8af1381200e2c48187136e26ac11f880293832e1c1758b62847f006c45782e30b020d744e089af138a2e1cb0e876f2d2604dc11f49c585d62da45b589c716e9270694089c11389200e00d9281100508feaf382dd065e08fc11348039356273c00d8309287a1dac3b2838b0f6602c4af78029100623c40ff8033008e32a24e7c01b134350f43b5876525020e2c3d989a103fa200a4e3c3410ad20cea4e2c2611a3d270617489bd84c22e12499c35d1265200e3c38802936f006c4d589b7115e4a045bc49b7803626ac4d9872f25020c2486b49b39366336469f87031a6126ce9798cdb0df633524d7c38b0ce619fc0cc49ab90b6006c2c080b12bca24a44ce89a10d0a58424d0c38b0f664a14a1e92810eca1dac6ec87870402)) (q (ReplayFast.packedGroup 6 0x305cb7085d710da21cc32c890d10d65f3c28c86e50e8e001213dc54713050856342968c82b3056413d821492034cec2d691ce900f201c443c88713822a7a443c3fd0812102c7ab48839ede56fc1fb8f5e900f5fac7b64801942a435a3fdc0e92579158e30b80868a5b14b429a85631b711f7e00881108b7b0d0c0fc85bc8a871a042a196070f8a0c7435487df0c221b5a3a8ca9324391d3e24c89c88e4b160c40347138e261d4433a86870e2218244e8472390021fec4434713aad61d443e287230d622742330c43700590b5e16b86750d0e24044ae87130cc10b5e2af97d32ad61d3c39286b105ad16de1c4973d0b6e185418f88830c12264404348838e16498a2dbc5b70d622552295c6750d0e14aa170c33904760b822b1c8830fc1013e1b085632986013a2dec6a10b792b5632581ad03e9221e1a2970e90f313cc493887923d91f1e1c488870a4a536c3f086af0f8d24f617591d689fb25743304193892e13f451941918322064c43146b58d6a24f24b6c6fd068e25b2569caf702422bfa567c749170d2b361a6834b15f12b2e2b8857517612b261a3834d15f912d624b84b4958f0dac67b948e958b02d4a354ac38e7a2e0246ac35b11a928ee17f8a3a958319fcbbd4abda66657aa55dcb532da22d3255cc97f16bd2ade5ae873b16ad2ad6587873b16112ace1c081c505fe0bbcbba485fae6a217a508ca112ac9239647288a29563190c33f86e080c31c0c03048fd869a23f2166c2cd15fd2aaebd593ec859b15d41664113838a044a54eca9d07b90b3e4d082ce95530d54b9d4a4f9a6e08d234bc697149d2a9e5cb8aa584b62d0a551c19f172d2a8605d8bb4953f43ac89684051edd2a7643e8a92953709845c8419783fa0e040cb4a9984c22e32541ca83149e2d8254bcb01152b2e4407f8b6495271864908824695172df45c782e9176d2a0e34c869717752a0612c80ab81562d3a53fc17d165129f60be8b2e94f7096457d4a7784be2d1a4bcc34712f129ce171885e94d71bf4175844c94cb05241ae827494bb05ec5864a538eb60e6251cc0cd177128c6b688bb4944b046c67f4a1984c22e6a50bcbe51a322e224b1c04d16e10c6699b890f0631177e2ef89629127151cbc843cb85f659da1e4c3c9079616aa187c3471d210a8e17c830e85370d5c0a5838305f209aca539701054657ccaf8829b05de224a508c82b122e04aa507c26b141d27ce12f8c6e87631bbc13a42cf83fa0d441bf87b30d5a27cc6dc87df07620b3c13a4a0fa2fe206cb124a0d8d623812504c32f06420a92449c89327c125163fa95d2821309ac17b8109025a5112421c2ff038a25144a592c7108636724f4c8bf129613da0ffc9ef022d06ae1138225065e07fc0d5812d05b52786a138c1d2c9e30ba18bc5670ad235aa092c34106d615ac2d18a11062e21bc486917f024a5f3a20cc41902e9275651c88ba90bb21742c949cf84b62c524e3c49f2a8d26a635596d8903f495461847d1832a061a3d1c381257d18e6355863883ab0754123458b8a16162a3afc56b0bde1f4238dc145103e53f216ac71b2cda4b1418182d50ca21d7c3d1497f84a22d1a163c3750f5e0b1a158c56305611e362448a310f1925de3b1897185fa202a4adc179165924c61298bdc925f2d142838b3c925b094459d48c7949e2d6a44dcb510a162d720ebc1d709d918e631c86de90c32d24a878bba8fc74dbc5d48507174119e64ad85ba8b6b0d7449643b1a66e0ec2225c3050b690b4e244844a85230a44169429b853625fa30dc4f912e10bc62b482f08bef0ed44984587867a271a14cc01b0531159620a8c6689ef07f496340418bba0102258c34d125d11762e98aba889b0cfc573444b8ada218220cd16d28a10996132806a852f0d6c14b87c884cb205c3528264846f0d5c11b43db84a22d221c9cb4528a22cd219ac251166d0cb6b36871f010d0b4e5cb825f04b23132148c26104aa096c62941b999e62cdc1288b4e809f06e4029804f0b75098e0f793f703e508de8bf82368497184c2764237a91a231a10cd7a70b0d040e53286b6804b182c540401b8206006c01288e106f607f41a88589269200a4504977703b2283c0c1889b0be2160c21e844d08ad040e00d802511c20dec0fe810306a216248e3973b2eee0c04a9f81d9046e060caf780b12ada239c33c8001043229b44f78a5c846f0d440fe837b13c2160c0b585f1243613c411583a92f525a420ecc35103fa5ddc8e3837b240230b4529861b03b2486c532808684371ec4a60856305a5085e3528a6c83b715641dd84c2838711242fb40598d9644f2012c3db036a162402c818300360f6c0da81c306fe1ae41a880b10652088402c80cb26e60e4c258956d2eee0cb4af785612e763ae4209874d0112076c23b843b052208dc22e84570e6e00920e1c01b07b606d402c80cb06a20e5c05895ef036a0d44b9d8eb908261d34125808b011210640ef847729960a4490684f309421cdc27780258aca009450641b58d0a49ea02cceb900360d441be839705c65cec0a58583144216240bc84bb07b6016400981112dd2285c41c8103071a06d44f081c3042e3b6450c8338842f10ec227844a838726e4512833900f613da0daceb9036a0444b748a170d721cbc4f48c09038601bc03d80790fc6085c10d8268842f0cd4104826304d2085c21e844d03e2) (q (ReplayFast.packedGroup 6 0x163c5f08573161d28be2b3947d0b22151c5f046998c36159c266828f0b1e151c5e245b586060d3c3bc8327072d112e5e0825d16790a7e5cb8b3712f62e6a118cb7f1a322f1a0e5c021046228bc56c81850042072c0108185053e112cc0385b50a8e2b922dac56d2bd645e445c882522fe601c00d85890ffa14642428ae909325ba49b88d4914ce31ca225c021030a601c14f8ae3003615b4af5844b0ffa20acb368477122e16d43488af28b6b53341ed429fb00e16240ca858124da1a4410b8aeb0ada57ac41487f70896145c238829e889715b4af591791172112c8b841cb839616240c18b090b6a5ad457189d70ff916d6065801b0b1216d408696e9039a125405c90228b6b2cfc54741cb8b12060c0e58dd3161215b45a585170a8a16d45b6869908fa23425b6d6511ac52d2e8b887cb130a2042584c589030654fc2c087b31612126432f957f021a11048ff4b098b02280c0ca8b09167f151c1b984b9150a3774075847f0f952c2600d8a8f86e615b405c816722f222e45478d7d04a63202547ca8f17c12bce36e86df0c6e0aba517cad9030a008436a8a2e95d7156439483bb23e22ba608681828dab0d3c36a4ae796420bc459641d7a3ea075a55dcabb1ac12b965dc803d17c92b8e2a38545053e2aee01e8d809137151c2a48b10902f151c2a28bc4865b59b43ad881700d61a9419680870c861e8244ac6a5010e190c37045b59abe00f46bf433b89121ff216ac5b518190a7e2a385451ac106165a58185053e008419d8b17191a2d8416a8b571a321f6c5a642d5991a2d8416a85ed96be151c25ac98516a50cee6e98b5f0a8e2d6c58b8c8d06762d82161cb3105e22d4a0c2c0210b120614010829f169e586c5af8547162e0b0c5a9429f80420a7c56c433baa662d4a14fc589030612d4c038b5f16ba2c5c19d8b310036557c1e995ef113619bc5aa86b5053e1bec815433bb00e2d7c2b6834b06762d5408685ed0a8e15b42c788b9117645e48bf97e90dea36d455d46d5860259ca25ad3c50daa2d74571801b0532557caf7889b0ace2b8407b858f117622545af84b516a92b8e58b856d16b62cc44bd8b5e95c3151c2a28cbc8dab232c36a80cb15bf1ad481745ed8bda226a56cc0211d590d6e1ad960683bb5f542a0402183ba00845a581790b124fe457d8b312a1e2d4a010c1dd00422d3a516c5b92e311bc6378827683bb2b7c0ee8021145a2b6414c858516ca2b8412c8b7095c32bf42a4926d0d222da405e8519117247bc4ca81b516cd167e3d9814b2b0a08042cf4adf8042077456c8b3315fa2b76a878b6895b305e45b24ad189122b7255ac3c322112a4e0f780492f6128b60ee8ad8945308cc9e09580941f22ec30d499195f2094c58646458c8a570a4c1c559103645fcb1491ab275636ac07b809b0dea198ca4f49338a8e122451485910cc622ec56895fa91a706c4b3244bba35636ac04d88d283bb12ec0ee447188fe02f423847dd84a22d1225dc34f02f2162425d444b8a321f2a19ac48f0fb90ad65869511168507760ee8021089616240c48359056a0cd400d838b02964a14a1e8dd90c2e0804317433585220ad62c48189056a0cd22f7c5011731112e0ee8589031217bc499890f03520c140f792852672112a2f7c5ef052124b66948d2d12f631a22f7d639121e171432183052a71139639d8bfa804f51cc01341dd89ca00840ee45a582d64eea0eec5a503ba05e4c038259161916960ee8b01173a586c2b588cb1ffe2e445c7854528e611fc2f741dd83ba2e742648b8e83bb16948ee81dd003605e41288af883bb05e45878b11156a16d40ee458b8ad211e42c548e985361a4ea138b7889cb008427284c904a216245a493f9173913962a4802109ca2eec2b586930d02601c6e996f91a563ffca8897f118d21cec14c469397761a4c4748299125923a627f84f9177226445cf848f0c691a4e1ba86bf0a925254bf8869d0d3e23a414c856b0a92163c45d917f10360544a888983069a1efc372869291d315241ba94950d3e1a74bf8873b0e8215ac35f95110d2634b42d28d748d2715ac2a4858f117645fca4a87af028a0d3403187bf0d2623a2272c5491776275c2728bb4931f13e45e3466d89fe18d45d645d78bae19b205bc3bd077602da44dc50116ad1af6a138b4c8bdb17b4b74889a8b6b140458445a38c1e1af2297c8f117c9067e2b3852e82eb151c27c84ff160e120c5814027931e2ed2010c255169609540108eb9198d008612a819f16ba331c14c85670a0200843d9980316be0d0451688c510ea05d42da8b4c804300845498b610a020dac39d85a326121514aaf8cbc804314041ab9343117222ec462890d10ea00840138ccd194a06a45074a9397da2a4c5f74add88fe33aa56ccb6909922dda56bc5470a922fd2549c54702492706244847f180526465d784c9178d260e63f9513180d222e8bf84828e8f1d24964458d8b1a222c4ca419f833e1afc1c68a808bdb1c84b67419f833e0c642f6838d0b1259fa18cc25516bd0ad63429626833f067c3dc85892c7209545a58b6112de0ad418c88bb22fe2bac37a829b19e50c662b5854727b2164430d84ff08ee2d545a880930c6a2bea0cfc19f063209545a643198bda1d1c18c8cf28e8f09545b0874711722434a138955853233ca3a3c5470a322d4a1b2c56b06ca0d042a395152e3e) (ReplayFast.packedGroup 6 0x191610790428c8305142de451d8b5a1912283d723103622ec283851d146518e6a13916d009911f623e86950ebd18be13382e70e4517d602894a48bdf1b9c97e45d191c6509a272c74909c9136e28084da8b870d3440d917f2c6e05522d2cd2f05e234922adc4891add136e1b7812109b61454a7f40eb88fe02ec07544a791fa22ea24ec5470a923052225d06f228a134c89b4417979a2b0c5e8431796561cfc58d42ab97360a7612d8b46851b1624159410d86ee0432136c36906de2de211ec49d12c107ce2b387ea821b0dbc5c5408384f208c40418589001a061a072cb1d01270984594408381060c1413c82310106039439082ab03e6020c13c8231021a17240728387029616240c483590ef2024c19795a2847315ac18b41f38b4a17c2086c0830b1209e411880e5021a557424a83052bca1c841c387710ef208e42f8832f2cfa25f20e8c55b02961c920e3c1fd114619cc25341b196862ed4a878b0c82df072431f81f2826744dc83784d1222503d61fa911481cb020c07a8dd304f208c41c3814b0ca20c140728003021a57940b7808d018607440e381ef036204cc3d5416fabca0c141c3814b2ab607d40f981c9038e08e4099c70f053a05ba072c279046203d404183050ca217246e98589091e04cc04280890116043442d80f904721bd438f870f075a1b6c33182af135202d406092530e1a026c0728589074a5eec27c889323ca2782072c567047a0a84072423d8a8e1fcc3dd42398ee219ec3c84133860a19441c3814b2bda556c4e481f5038e00040d7866506b21c24b7787350f221c3c2e840f5810603d413c8231070e56d494286090c961c7c18287aa821b020c13c8231070e1624453818881eb020c2c4827904620e1c07a810d04d60e1c0a5835902664cc42e1410d85f2105a07ac083060a09e41188589001a58cc0418dd304f208c42c48ae706b2216caf280f5021a195431f864b077e1e943bd826f11ae5ed4152410d81ea1eac04140f58106374c13c8231001a2b9c42d80f90896159c2b08359070e052c38f870f01ea195431f87990006021c2e8843504da0a34571815d014e071c08640f581061c7c6e9827904620034573885b01f2112caf2856106b20e1c0a585ef0182030c0b9816b0be21b4c39a80f50e1a1ffc99883390a6e1c24b73823d047223ec1f387a9137617d2225c589074a13e422545f5a292452c88f914d0ede42aa2f7c0830e1e09e4118885b0f521decb0a96d88857091c121860f0839105eb4e8188852f2cd4a138b4885171a4c5ce41cd89f213fc5d0416f85161742084d2d7159e2f8a049c9a906b205bc12182490d4e070439485f481072b9c1ac827904622a3c266814b0106024c1478eeb0f46080c084408395ce5794041835b04f208c41ac9337151e13341c3814b0eea0a5cb2f825d03990a5e26693370eea0a3c34c88b9121a29a414b847f02d644dc2f7848f15390a5e266828f205e105c06d9137091e4a6c54e85ee839b000c54e864102d603bc4d485d1055e1ca432381cc84bb123c31c82af066a24aa0ead06709aa44220e8c6ab03a907360d8972a82df0cbc469841c821b07348a88ae913f2318468182f31a0d020e13c8231001a020c54784cd0b1204349c18296821b09e4118800d0106030c0608a8f099a16240868189021257943ba85f127760a3c2f7915123ee27ec9e089f9229245343638b84821b05ac041c27904622a3c266814b15ce07440b7855d021a020c3d98585250a50f435786b12b3a1ddc4df87152fa9020e573816f2afe09e411881d1151e13341c3877504ba4eec56f8641014e071c044808284bb09e4118814b070e2b9c1ac8a8f099a0744077933102de1dd4b2f800d2abe13342c48adf04ba10ac24a81cd226d10ae00f83b50c5e5914215416f84f208c457381d102dd2ba62c483e7090a60ba0e8d559021105be13c8231151e2b9c0e8816f06b2052c5748a8f099a0a3c81780db226d2ba6266828f1dd6105c2b08e0f2c8a0574078919c95cf09e4118800d2b0d19062668ae88bdf13341478ae684bb13342f793cf04ba3f0a317c6410c9a021a14bc387029618bc94241d1870e13347468adf02ee14941ac814b051e41cc88f84d522a21dd4982826b2a3e091c99881d30596074414b86d31b492b7e8fb8adf048d2ba67a68ae7a0e6447c26a915095c7052c96a462fa87a08f4358862e9393072432081f281df0cbc07740b78932052c2ac89c9086a02da547cae3151d1c2606180c1070e052c0fa870903e52b8e13c800d046124be49787cb2a1e299a384c239035e1c223b9c77309dd2b7e12191c1237e186420e4a2980fe28a256cc20326e52a3e13c82310b121c1c42d818894cf56545874a2f8932043a498c4891826324ca878d7290b70e1c42d95e50be25bbc019448392622d1a118cad9039606140108483191a162411881828b6b16c42d6877a846316d41a78c310462186c45c9179121a252458d9427165d28ae4eb859093c32f144c08bae8dab2ca45738b1489072b643ed84828ae7226c2b94483804206140e586d50b12278445c88ff0906060a118c2311645120e266856714ce1a6451784771456285c2a3858f1e9a151caaf8fc30696120a515cb2b14562cb24f0d179121a25244f08b2e94cf13344658a668dab1b5456c4a6781960a3c56f4573945e11dc2b384cd2fea)))) (q (q (ReplayFast.packedGroup 6 0xc5c28088f728f9094e0f984db04be2cd20f9c25f1689025600b82cf13ae0ac407c894d06a60dfc5948bdb279e2ed426d80bb012a2e120d8d3c5002e0b3c1bf81b100360a6405881f323b2275c33186f9291202fc499830f127906c69e28353002e5d0416781b104a61224139856d0da909ce2a382f30b2227545a24253859e29dc0d8cbdd16522f6c2a3856d29a624244358a2a830b238c5ee40cf859e06c205fc1fd06a24764bf789e2802f033c1298021002e02fcb0d8184819f094c01080ce84a7005c129960b017f02fc1678a7b1619094e13c80cf030b005cbca8355059e16244af855f24ce4f142dc8759106a032c4eb86b50b8240dc81197990582186424a844f135e3fec80c83e711f23fda067c0cf002e280c9e2858101f1033e2668017059e3ae406586b5205e4f3c2808fc304a62d7205fc0171be64f1a00bc017003602fc01082790b0a0d44167837f030a09ccb1c80cf24f216142cf4273804209643ff4185802e006c35180bf00420b3c5ee8aef0df22f6a05fc017059e4f1400d86a30ace02fc0c28b5b16be0d1c2a384891d22164430d8663117602c45aa917f058502fe00b93c500361a8c2b38231059e09cc2a380bf0972122458c85910c360d1c45d8b231d2245fc058866305871efc37a858901961ad409385ff0872408a05fc54716e20d1c05f4273859e09645ee40bf96e22ca430d87fd12922f0423b8485104a222c5d34017802e05e416780bf04e62d6c57d954f166109ce00b8021017e09640418ac9059e2d0c586814503f21eb416795df2a261bf440c8bdb239a204a05fc2cf14ee2f7200bc58d032a020c16786d50586120c05f81f90fba151c1a5852d0e6209cc5b4801716e11f7616789910daa0b0c24187dd017f2d0c05f8b3a8fbb25841298bb485872d6c1618b5e8a5b2ec400b8bca84e7120c3d6837304e614b45c247c996222f842838bc48b1b1f24167858903061f743e4858d01f11f2604188228b1b275c3ff88790ffa151c24142cf86fe16341a9973f059d0e864c2812122f22df41d08b888e630d4c61842cfb00e163404181790f920b3c00d80f90e62208a43ccb2b15de2cb23e4c7c910f216341a989a101f2020c0bc8b731632136cb9d8b6290f316341a987c92cee0b8c4d080f91d4e1cdc0bc887915de2cacbd2973b170d21e62c683530f92268407c8179127a5cec5c447c98b1a020c0bc87c9104706145ba8b1916d2151c45647c98b1a05e43e487dda5021f7458b8b5f16a62d342a388228fbb25fc43c94d30fb921e647f890922f221ac4a4898116411f2607c873181961ad438e9023091e3d34817471d88fe0a845778bb68be711dc2478f4d0b2516362c685f327891636c0393c5266e00842c6871b91362c4458788c9160918c65888aef161d163699b8021250a1a442c682990c621f745ae46318a92008455c86fd29a6577c48488a1167516362a484cd0ffe18c438d8be1176e24ac28c80bd0b1a22ec5d4848f13051c6e2a4850715de5fd45e28bb9117202f42c691ef175611c41da84310d0a123cb4d46318fba2bbc4bf4337860e19443d587a925d61c7431883368d4b123c352431b8c9e123c33383b5003e109403a80a725060c6cb9746b1a9fa5c8c64146a58c9e0ed4379880a8bff60b4093452d969a094c59a452b8d5e17fc47587a485c307e438d4273828e1ac210dca0d04350256a7894c10bd64a0429687b30e2619d4295873113a209cc45482e1012a0e8c96f901b089e16ea2f9d3372c72171432192850d4a50f430b83072d5e1ea43d585f308c11dbe5a78251166e1c5e0d6866e8b1b13fc2c646878d0e19d44ae406ba9d60c9c3b7831d0eb601ac43c89270e2e1f220c9cbdb03262f024c8c99115f522565898af715fe2bec0b48b04855f0abc44a4985aaca2df493f8b4c912b225436e4061892e0182290c233287911ae290846a88fb133423e4961abb649fa49ecb2d09b62f82499cb8715de2e22495c2790e5e0a3c291914e91c72bbc5ed48d7976e2bbc5dc48d396ee23465f28aef17c5228e5c888938c362e6a409d63917091ffe5ab8b5f15de2d723f1cab10b8919ee5ab8b4f16c218e45a64587917222ec462890d10ea1ffc2c38b9d16261f8c5f245878b0e51cc5828b8f0cf62ee23ffc8c510ea22ec2c38b4f15f62d8433d8b5e8fe72d5c5a78b611b922d723f5c501161d11f65b08b5316ba2adc23e47e386ce1eee1a288bb2ed223123d1c56d06d224f234cd7f7231a534a2e8c4ff0d31170e3a485d08ad3153c2e144718ad211c23c8c6bf15011dee2bb88d084370d7410d43358cfa0cd227ec5b109f91de62d88ab28ee31f8cb7a452d864614b20cbc14d032d1dbe3aa89c6846309e411841cb84f2072a378c0f30de111d62bc8474806b00d48f6475f94f204522efc57915b5086e0a4821a807f00fc2ef473588ee164445d84bb903645fc25d44a79266129a392cc73130a31d2391c2e704ce4fa4b6844bb897623f238fc32128ad1c3e678897b19dd1c36a878d7484231c3410888128e1b28dc84746db8db634ba384c56d12f61ff423a46db8c3634f2369cc5b276e31da30dc9ad0c35169669985a518d51ac613396b32ac91aae13382e729351a9e25888ba8d3311e455a4693a2f2243466996fa8cf7314463d447d8a0211f2339c61d26f10556a8581548ccb41b489a84d12221) (q (ReplayFast.packedGroup 6 0x2c4c11c82578532218211cc01704ae072c589801b00425dbc5e3856704722d24a8682b12a2108e600b825703962c4c11c827300362e741be8a3e84e7005c00d80212ede2f1c2a387b904f223441618be317a22424478886b1776162c5d64239802e006c010825703962c4cbb78bc70ab2151c1b386990f762f8c1398bd104724d0c2c882b188ee19b2139c01b00420d1c13c8017093212c4437887113460e4212bc01717ca005c75c83da846309ccb9141cb803609540a8815f002e477a013c0171625006e00d8b170036289c0d8801ba78a095c01385ed004e006a002c3470f5e15b40a388b911762434349819122fe1f5c3ea80630f7e1d143a086590e020012013c257046215b401380170562072c14c894922f222e4163831b059e00f45dc85470ffa12141288724859f005c4cf85910a8e2f92163c949104a45fc12b82c3007a005c5db8b6929a62b92161c01717ca2ddca698be2856308c401382b105860c6c4a491791172262c1288b388587020c12b89491056245c16197f916e60b0c01e88d68587020c00b88d28583005c46842b1899a095c0138ead05625e7409e80b907a60e847fb42b1846213340138949017245e441588b9122e262c158803d2ff212cc6a342b18462009c00b83d3096617cc4cf8f4d203508c69e28257056208c457084b48463009c12b82b1028e2524264882522fe08c416082cf053203e4161854704aa45c43fe87cb090a34943698d4319ce0b1c4bb8d0a859f02e4a3d8737129220ac48b84cd284e0b0c2a3825522e22e4414781cd12e22dfa161c01715750b064a4882522fe132416093b716d10b0600b8ae48563005c5b0801706e625248bc88b9056236044c08d628563005c2a280eb17750a3600b85490a8a302a12bc28d004f009c12b8a27162d095e01381b1802e2cba013c02716b606c4066802716a506c600d8027804e06c20d9d3cf2f2a1c1a013c9491056245c01341b1802e2f7c4a488290fee02e42b6833b0912145cb5680171775006e5b080178362005c00d93370041005e0418016812b0d5c0d494890f0e54d200bc01b16e2098400b8b650037006c04a41238e96048c2d540ef91760ed425d401b802e006c0d882571c461c1c077960b0b8a4cdc18c861b0c8614842e3831b0cfa0eecbae81b32d8a0d8c155c25516a1095e12b81dd01dd095e0d8801b04ae0aac2e286430cfe06b4bae42ab84ae0a642b381b1003603bc19e85890556151c05889d70b2222ec8bf87bf0f82095437a8663024e17fc21a83bb076a10e423095812ad22d4c35b8b510c32174212bc299036203bc158861b04ae4cdc2e3425783620a64158861b01de09e45e0825705822d52158c1b12c1603bc155933706310aae0d8960b01de09845ee40ef803606c471181b10b0a005c07782ab1a0a2e5a155c01b0362005c1588017172e03be15580170e0e159c0d882cf01de0b0c4bd8b36858706c4b0582c281df0e2c2c295ef14ca521408285f1133a24fc07742cf802e06c4b0587070ace1afc167892d08fe0b0c1798b36859f005c00d81b12c161c1c2b386bf0556162405884890586151c1a385911d2222e445d866323de45fc09387bf086210d437a85ff07761184ac08691171e11c45a742c3802e2e6a155c0170e0e06c400d960b05561b6c99b82b18ede1712155c1b12c16005c13c86bf05560ac4160c38b0f660d74af781fd13de1d7a158c8930b490aae00b82ab0c36096465342ab802e096465642739036283a00dc01b012907761308aa4803706c4b05801a819f2cdca888b008037006c04a80cf04f20a64577861b178606c42c29485002e2e64af7810504aa2d74a1e8a6505a22672067c01b019e2d7c0fe8be1002e2e6c19e826117ba37bc05a87a3266e2cb2067c01b002e2e6c5f083672fee21cc43582990e3a51f200dc0cf036207745a2801b16ba2edc178933717b5006e00b801a83bb033c2a3809515de1bf407c81dd189e4a0410dc25b1669077606794d3121221ac00b8981171d06c600b8eac819f005c1554095802e561a00dc24f1731005e00b80cf003606c40ee80950b92086a0eec7c7043502560d88179002e0254067801b0d46159c1678ad106a22b5c2c881dd1175086e1a8814b04ea07f4ae487b3287a0f6447041dd96ea46ec57e41b1802e033c0fe837f010606c410d93c483630b3c04a80cf002e07f40d88b7516e22c645b480bb05a6198cab641b1802e025406782cf15a2006c351856715ae164445c88bb22f22dd41a891bb17ce55941e58bf0819f0b3c04a80831666097c5b84095812a161450180ce833f1c3464a40cf83621be400b81b1032a02540cf82cf13ae05e444d8591117645fc40d92850b0a49e430486a30b12033c53b8acd0c361efc3e0897b167a1bd43318af9077646ac04d85fe836302540bc8273053202542b3801706a20b3c0ee849d0362164445d8be123762c3a0eec01703fa57240a5835104ea161413c82cf06fe1ecc5778bdd091251f445d881b113618c43e497f311ba156407b809b2b9602fc43486f103b909ce04a82cf02f2226c38d825304e62edca878b4484e7469437e89092bbe21ac5a1916b1675094e5a3950f177106c623f855a812b005c1bf93c5036202540fe821b843619e204ac01703620b3c4eb93c529e21bd415880f9129a0d4c13c8095084659dc17182531656) (ReplayFast.packedGroup 6 0x3ac082810b8532001414680170d610416002802681d7001400b8b13018308c45e3405f800a4f12027d48b24f90086426800fadd21bacb3740058036020c0938005001e2d94014825b1665003e0278083000a2dd42a3827b02f22c641bb80eb16d1001609386bf04f6006c00780050042151c014805f08fe006c1168b7d12a20b941b2405f8ad6164412d88c500be2cd2010c04f0542001413d856b001e013c5c4804d10da2434a5787370c720cf417296e10d2221cc43591790d4610645f0826706d6049c3d7801b0b22146c40b886309320c6c0fb8bb908b62cb41c385832f3613b49089792800b006c007800508fe030413d8b8f06f60d4c010973f176d00865098b7c800b03041a38547024e013c13d856b0036164445d917f0f7e4edc37a800505321a8c080810506f60d4c0bc973f004104162b0814917222c74b3791810b06000c082810b0cbe267421b82de8203151c2b5859111721afc3d7801b045a051c1bb80eb032211d459d4005917224340608547001e049c35f827b003608b400b9427051605e458d837701d60012060c04f1736013c0078179165a006c1a9837b171209ec0c28b4706865274b9f8be0801f049c13d801b030a003c0608547024a081c23f8bb70202210c5904101871a0402103c36b00364b24930825b0e6e1a4451d8b448183013c14e400f830a09ec103800f06a630c40bc802108fe2c840078353186209ec0c2820702f2008423f8bb704f6534c47f917901b6370a010c5470ad6164445d917f29a62d144b982c2801f003c23f8b8e801f061459b8943009e00843518207068e151c09386bf04f615ac00d822d0b2211d445d8b1d22fe5a4c3df93b70186030437a800f17210086103804f15de0a7c23f848500420d4c61888d68043049c027802117320c6c5c6429f840e2bbc2a3818504f60a7c1a98c31168a25cc0bc82c38e122caa14fc185040e2bbc13d81270d7e006c1168943166e2e6423a88431639081e027827b00362e6c0bc94e11659061600d8029024f09ec0938185055226f431c829903b9061610389d7009e2f740c28b4312d609ec2b582c3053d081e0c2812704f615ac24482c70a8e25ec59a82070d2a2cea163c27b009e15ac0c2829f02f207420c2c127009e09ec0418299058e12240c28b7516c6151c1b88746858f0a64093827b172e2e1468c82c6830b0a6413d856b0036005c24480b1030a151c1a38e910b22198c45c91d9121a0a2a0c2c299009e005c5cd8a1712b5049e09382a9030a0772154c08304c22dc20c2c589024e0e340c38299009e006c13089e90309049e4eb827b0ad6013c093829f05522f744b58b430587151c38482c6855309ec2b5804f024e0a7c0bc86d5019a2cec4bd8bb883a328e459641278106108c5b295ef01620a6400d8381009e09ec2b5858900422e6c5cb8187290a04141a384890be23a44b778663025a592c093404f9c06013c00d82a903b9013e70183610036013c5cb81d12e822e1413d8bdb28a2245c4158a31058d0746163801b29c209ea027c01b05520d8413d808302921224179830f070e013c0bc8b6516f22cdc1b88343058603e40e88b910a8a0b4c93042c381062d945bc826706e21ec43d7801705161d244888917259221ac28d854513161fa45c88b8d03ee1c641da82c2809f0c3c179801b055209ec0418179009e15ac5b28b79166e2e6411f830906863a04841820b25b10c3e179836100360c3cba08eac861f09ec0418317061e2c6218bc01b1d5a0dec154827b04be2c540668b7d16765d945db430f819a2da2179c2f302f2006c154827b0036097ca708b1485e7006c15482f184be2cda169c695171d0b1e0bc8b288563097c58a427b8036005c13d82c717be00a415842c784c209ea161c49b30410ac612d8b4884f7005c52b858902be061c158827b00360dec1a9973e84f7005c0418be505862424435827a8563057c2c48187002e006c1548b490397601c055c25f17bd008604188a316c9006e0e5801b0042005c0558b6116a62d5c2b582b102f22bec2a482c7300e2d7cbb78b550ab223c45a884790d4e1642163c1cb0156006c1588179002e2d842b5829905a50ac60e580ab12aa2d3a055c1cb0036008400b84cd0ace02ac15882c716c22bec5a985492a1e11fc2c88b31300e22e43ff890d2f3a1af2163c2b10156006c2b381cb0042005c2c486b916c22bec1638b5b118e275c2a4834505a6081c23e8591169a3ae417e88bb16be206c8bf8c510f7e5fcc86586f501ee554424a42b1803605e4055c01b099a072c010801705e20bcc0558afb16a61fcc2a4851905621a0c2c342f3858e0bc600d84cd0396008400b82f116c22d4c5a787f30cf611fc19e838329ee2d7c2a3898129f622ec679873722fe0d7417f87c10cc602c40d542f1839602ac1788b548157072c05542f1803600840e58b4f0c362d7cb438cf285a72cc45ad89f115f50b1e0e5801b00422bec1188b5485632cc412d8b4e84e7163c2c985491381072e0e5801b00420ac413984c9160a15244798bb5300e0b4c1288b3b053213244798bb5300e2ee44a8856b04120c2c163898b173d0b4e5dc88d7176e0a6437e95df16750b3e588972317890b1e1a38375117222ec486917f0fae1f543df87c10d3e1a743a0870110590ac600d817904e7072c264823984aa2e3a0e5c0170396))) (q (ReplayFast.packedGroup 6 0x146934021800a344200bcd6d000b020c002801700422b745994017824e008414c8567000a005c14f84f909fe2dac0778b66802f00840938017300e2dd200dc9b90151005e0108b71002e001401180212a9e2cca00bc017000a008c093801b094a0a64075829e8037008400d80170ad6008c3dc8547000a013c0198cef004e1c3c24480cf18b9013e0028023002e15ac010804f053e5444599404f80420aa45b24033804213e414c8b7113e22cca013ccd504c233ba011c005002e15ac0108b7116ea27c475c8b32800b00840028afc802f005c5bb80218042008c019805f0ad6013c2a480c1004e1a8c080855911e212c445d8981148e1642080c02705325dbc0824027aede15ac27f8027020204140778b392a1e2e7a082cb3d2a1e2eba080c4ff0ad60404077810513022e7a082c345003622ec4628c51237621d463d83511719040618581cc804f13fc2b580eb004e03bc59c954f174d03ae27f85490ad6006c07580ef174e098424480cf171903be2ac8549076a1cd431a40eb899a15242b5801b0b122f041308489074a033e17685908183030414c82528183133427f97bb17560ed40608bdd0cce193c247842500ea094c9e093e4818315242b589f104c212245a38b9b0b220d4445c890d284e30c45c4404f80be15ac0198021004609c41a380c105321a8c067804f0006151c2b58005160614142428b070b2204042ac849911762bdc8bf814b0b061efc32f86f5086a1304401404f868e151c0028b05130222ec8bf804e819f001457c897b161903061a3800509fe2c0c0608b0d091e05d4484886b13022c12060c5470ad600144bd848904c22be42c88b0111725e740c2405f8042008c00b810504f6095c2a480170ace13fc4c7866d175a156423b848f076a16442538bde8067008401180330a92017c2b580c1019e0a64351810b0ab212640cf88f111fa22ec2c88981090a351a067c549000a13341478f4d17c215640778572818300cc28385010a160a6435180c104a623c437e95df1671030600287c9167a148caef405f8066005c40897d7018214bc3514033800a1c6a010c12706aa006cba08020804f13e459e89f117810086093801b06f6008c11898070042152401380cf0532042c2b5829901d612642af85490f62006c02f814b0b0615044eb8435086e164445d881b2fe603dc52684c5077a06fc01985f105be246430e9486824b04e43b940cf802e13342808109279e2e1c2449822804f0d1400b88112fae030414c80ce804300143f5829915f20d0c3f582d5004e299c57f8b0f04ce5144173850b12220084581410b800a24ba075c589128e06cc4f88fc2819f26642a48005002e033cb7480f712620552067c017191227c40d940c1802e14045f1406396f22e5cb888b8e8047030408580eb036215ac01185490b1e22e445d890d1036018c067829f024a1a8c2ac84b0824b005ca898296819f15ac2a4858f117224345c49511284e0a645a340638ad615242c788bb11722434002801700c631444c480cf05160a62031cb9b17120b944c44023836215ac060810b000a09c42a3834700c6163c33188bb22fe1efc37a812505321a8c24c85592302608497780550222008c059800504222be2092c10b01d606c413885470ad6163c45c890d000a04920d8c0c10216005c09381050a9209ec14f82070d4612642ac88fd117626642c740eb8216030409382730a920d1414e82fd036215ac2c788bb103645fc46e97f3013603dc075829f00c64eac33186f52dee4bbc54840eb8a9215ac2c788bb1036237404d82fd00360e0400285892a222d1c07581fd017e1a2c2dc876103a60f3c4fb82dc83630304085812704e60a742a4827b053e081c35184990ab221c447e92a503610a7e00d829906a20e7c9a1429d868a152400d829d053e15ac031858f0cc622ec40d917f11ba22d404d91d92a222d1214fc2c10532005c5f1971b16910a762a4801b070209ec2b5858f117222ec486881b11ba2f8404d80a1168e0a6405f88c303a6110a13dc01717c909ce093827304f65e74002801b0b122be43c68b0d051b210c40f427b84e6151c082856b0b1e22ec8bf88b5000a2c3a139c10b04e3001458840eb937203aa085c0c1021615ac11881272f2a09c42a4858f117222ec486881b11ba026ca88839300361a348ec4271af2a09c42b5800515fe2c3ca289807122e322c15a4271af2a15ac00282991be2139413988b9121a509c2d38b850d2a2fda118caa9024d042e06081050216049cbca8231002e0a649a1810917162f8c45e91a705ce2512085c105024e042c118c549002e2d24c03899710b9042e002801b0b12042a103c0170ace54445a4410b8f621a34075c0a90305030600280eb1812006c060856b0b1e22ec462881b10ea042c1a288dd2fe65c8c04d82cf00c63144aab866300562cf48ec8a968217001407580c102162c1a054c14b070207f41a891d9067202bc05482710be22944016410b800a30242b5858f1176206c49d82ce818303ac08280c10216208448580170c922f920c2c90d024b509c57f40eb81d615ac0c28125053215242c788bb10365c8ca888b3c830b03ac2b581250462544475c8b3c824b049c75c980701d615ac00282b504be2be2060c017018103ae002801701d60a64092881b1176164c09398071261049e0029586824b) (q (ReplayFast.packedGroup 6 0x12b401f414d8d9e455203ec2c903c2077c07e842d029a073427084e7085e01f40eb920f0772114c0df812f05be17c456c41bf859201f409c925113b105360a593031b8903f60ef81e1051e4844164814d0376046c11d80fd02a206fc183800f038503f60e680fd04760b240ef814d05c607043f8816b02fa2dec5d68ba1171a0dc44ec854d062907060a681bb02360b8c39b81c1057e215c4898bad06e258645cf41c185922dea07ec2c900fa05340e681bb0236070439b8257185203f4684425785c60afc42c882b163e0dbcb7d81650aee352a11dc2c900fa073411d81c109d20a7c58185570b3508ee16481bb023608ec12b81bf804606fa12bc17b160508ee0bc823a83af077c0e681e1059201f4b7886210c3e03d40e0858309da149c0eb423b82fa0a5a0ebc5830b360a7a0e0c13901e213b42bd829e829b073416481c103be05320e0c58100fa243c0eb80f1027105360e682570b0207841c4814d02960a4c216842f09d61f9411d86af04e20edc0e0429383c20734149825704f210642c093ca85270f9c147d21101e909c627e82932b45053612b82c900fa073418081e1241a04e4078814d030e16043d98a1f0302493c4ed8541088203ac2178a99174d095e0e682570b020b241bf95990f6601f41ca94db0fc248bc11d86af05a231944ae8339260637b212bc1cd05920c24711858100fa04e407894ed03ad06fe1b2830f057206fa0e6d1f703c20b240dd811b05c6095c0ef842d04e207349e8825703c2077c2168271059206ec08d82e316f62eb40be85c30e0d09c60f081df085a095c477829e839b0d241b285c30399095e0f081df01e900c60d18213106623640184253a18e42f41f490cc802f0e1c4d48154801f0b1c0c4847105860dc400b82b5001e0b4cb998210801f0b9c3198267068a1cf41b8837d0296160c12483610aea1f544888913109a45fc42b800f234a0af4001829f0742046c32f84870d2a330c2188ac4802f1df4011801706760dcc14c828f04a60f64527826705ce5154a3d829d122602e442b825705760deca4e81bb068658ec57c4017875a008c1ec801706c60d9c1389589104a45fc8d280cd0741005e00b965700460b941ec8a1b02ce20948bf91a50421005e00b821187421afc05440178176008c10880bb11fe2434a508016842346941084511ae4646f43cb450f80f64f02285cb710a1636543818d7a87430b0419ec2a905db0bb470182b485db601c904427b84f60bb419f828e84f70cf41a2829c84a70dcc13d873d053108c612983a1017a08c2080c1010485143607b97d484a702e405d82528a0f0c1c2838182865f0cbc97244e587020bec272831f072d13964fb82fb2889136eaab82b48993132480483e9202513261ff83f3200503d626484db01ea13947b0450b8dfa1bfc6be450786a659da282c60727090b2e2d0905083eb3e0c3608f8483e307c40fa82cb1d9d140647d93f489ff18ec53842078f5e1eb410344f997be2d6c5da803d1651050e79f86f501ee0a9c79e8f39095a050a272c4db07e63dd226dc4c901ea10241f88f6281eb103420580f48993220cadf840f07f2442a21fd529087d073e94f81ce898327fc86244af97362d943818b908253130409484af14bd130609484c108020fa47b144c19eae0fd486f44bb8afa0ca40fe8201138a50ea25cc3dd28ee18641cc44b58e7612ce1b59600896312642508116894f233424c857b0aaa533c3d8843b0a811276b918a050c6620648bc849d1796321453f449d81522e5c5ed819517be0dc45da817d2b122ca224dc12d2eae00b2245c3050f5110ae0f1842a891349c49b08934890b123461f42838a9e0a0a199d4d50cea188c2f583550c2a227444c432391962dc20a7cd4f06f647e40a68149029e00b4bef805d0cc60ccc191822301360e5c02e86630292052c0c194d505f6079c4f587ef09072f745da8b8516522c3445896d088ff0e7c12883a488fb0d44b024479849e0e7a23ac31705420bac238c02305e511867ac8f7107d23d92221c54f12d91076210804b077d00160028a14883300144fe43db800a22221ecc0052f190f2e0028cfc877b0014aea43bb800a14421d6c005164d0e960028b4087430014610439f800a2d621c9c0050a190dce0028bf886cf00146684365800a34021b1c0051a390d860028bbe869300146a9433b800a2fa218bc00517290c3e0028d2085e700145b742ed800a335a172c00519f10b56002896485a700145e442c7800a2e0a161c00517b10b060028bd2856b001458542a9800a2f5a150c00517a90a7e0028ba4853b00145fe4299800a304214bc00518010a3e0028bf284f700146074273800a122a138c0051a19095e0028bea84a7001465a4249800a2eca118c005187908460028ce8840f00146c941cd800a35720e1c0051ab506fe0028ce082a70d240a941b386ee15e42878911104a51540b28737144906c603795a8833f13bc9d484f0830b54a435941758ed6583a0aac3ad083a0922093c7b50f6e021a082c10502170e24a1d410592825372080c31d27e103f6afe96fa81df1a045568a4b19625292019c03313e634ea075c807110e03ac54f840121e103ae20697c8819f00143978800818328f406d80e31e3d02a600280fc810702ec355405f889e070a027d59d25cd00ce130825b191d009eb3187be8047) (ReplayFast.packedGroup 6 0x2ce12d8b4480a30a5c23a40218ee21cbc08a800501de412200bc01701860f9c01092272422098a010c02100a2005c06183e7011a012c12940518042005c0288f4f219a0fd4863405181860f9ca1c92270dbd003e0bc800e80431afc24883a10f72005c06183e7266e00840eb85830006052c0b58023019e23ec43f865f087610e4b7b8a2d2e861caa010c3e70296000c7a780dd00463f1c0678173087a112432f83df1241005e00b83e700a205f4c0393370d462a740108775049226941504051802e0f9c1c3814b00a211d411f81c70165014600b83e7070e052c0288309038e008c059c57f092205ec0bb8c99124a02cc94d89d880a3005c1f3838700a215fc2488177129e0302028c0171352052c741822b0b0a1ab47468def108a091cad5818906420814ace8903053a15844df843d02b9005e1c38cc3025e04d4028801702f605e405384752002034c7e34017870e160c66182930922154c0be8a1f00a226a409a83e70ea204bc0a5829d047e06bc4ec80f50c8e005c093849f0a8210dc01696cb2e864d620d7c38719860a4c0be813507ce1d440288491053a08fc29e808d11f606bc02583a70486078c147429d87ce030447d8a4901b603847c7405180a20c2414cc17d052f05e4149d337001f003c1504051870e330c09a83e70ea2052c0e3802309220d6c02840f5892203d2028c387198604d41f3805105260232028c38710b6330c4ec80510166080c03e824280a306bc0284293808a012c0f5828f851e034c06d8fcd1fb20fb47e4428f8992401480783ed203901464ec805102520784123891b051e035c0718de520090a3e230828f1e463c941f48f20851f036c8468f531ebe2afc7a1426f885a03d400441558eae0552115c3bd03af0084b7f41bf8296150404b8176825310a4094800883370bb405440358af6126446692b91499009e37d80268013075c5c6829f02fa002458f8035053e0a3c5818b6703362eb40c78bab2aae2ce40df86f9175106fe14f8b1f00122d9c1478b03006a066c5d6818f1756555c59c8351234a23fc8bc973b0525066e1478b03006a5c8c5d0829f14aa2e9cc038491175646acaab809b16721a14a528a588013066c01a8009051e2c0c5d08eb927d62ce2004c19b163e2eac00481bf06060a3c58180352356026c5d093eb16725b545a89651174e3fc445341bf963e066c0048c8d175900261478b03006a2eacb1480f7069e0a7c0df8b7b04d60bd40048da5126a2eb20dfcba9051e2c0c5d58ba1173e5b44a6c882483371f6c1478b03006a066c07b962911962eaa0cdcb1f16f60dbc14f8551069e06fc1158bad11961a8cab28a1110561a4448b826f0e420c0c3d584c5098e1e941528a090c9604e40cd8447283d09be5d6948f175108ae0df8b1f053e0a3c58198130e4e2eac0d98bac837f0a7c2a8857d126a49c464681bf3026233424c8765146a1ca4261895d0456070622480cb1b2e54a20dfc935069e4c9438a826f06020a9201ac29f02fa2c7c40c9179037e20648bc803516ce07045d1928105272decb688b9e838355943ed8b7a806b20648bc803503820a4c0af829f174655945bd875d037d0a4e14f817d163d070614f8035175207045d5818f175a2064486817d163e5fe45d141c19042242c14791a5160500d614f857b051e2c0c1a2882112162074427881922f200d45bd826703822ea4173863305260a145d080f7234a233424c91ff25722eaa149c29f0dea1bf4311817d186e5b446a441c1832a0a7c40c917902fa06fe14e8b1e806b0a7c2bd8279006a0bf43b187a50f5217942a982b90a6e14ec24c97992f0900d614f817d163e09e401a9281037e20645d68ba7051e045414f81c117520a4c39782ca85272434a6694d50c46545c2f586570d8e413a01acba9053e12642a8928102fa15ec0df882112160a3c5818293186a30e461991a50d2a30dc31183550e5a129c38880351e050a4e14f857b103254c45d641bf851e2c0c410890b053e06fc1498299055615ec24c829705730bf43b1868f0f510aae14987b9053e20648bc86a302fa2c7caf18b51143e0a765d6845b173d0a66149829f04f2207444b81c105320a3c581854f17422e8c24887030a22125c33184b70756606214cc993053d0a5e8d28ba88527601c5d541bf852606fc0768baa837f0a4c5bd8267051e2c0c1a28279103a213c14f8ba905ce18cc14b81c1037e354214bcba905262dec14f881910a6601c248817d119a30dc4e18d5685271ee45bd829f103205f48bc89930d46559458f428f853e05fc0eb8b8c84e3052c2be87b30cbe04bc09a8a2f0cc1095e47291a08477148488f41d783ae096c59c42158d0a27aa09fc2f7027d077e248821483af075c5818261174e00a415541d7871a345414f857f04c24fbc5d341cd83ae45640e6916283af075c3bf878b22a1075e8ad8781229107363c2914e838715e41bb9179121a5bec3ea97f902361cdc67f8706838305fc4ef41bf950e188a0d0c3bf0bea4fba09cc527304d03f67c88f8d09a23e52076c7b90d7e03b41d040ef856a0bcc07f836081db1a0407780ed0dc103be2aa864f01da6024077859a81db1ee435f8491074101ae2ab888102f605243ae857d0f660684a7894f729821c2c21d844f0a8216ec0768119094604e4035407d83be07840eb80fd085e01f41db8126807f))))) (q (q (q (ReplayFast.packedGroup 6 0x59e5be8121164102e605c80c38df2060205cc06b03ae1d7409e878f0372063c0bf9271018602e406586b5053a24040b383a31fda3fcc0608bb50cd62ee20b3cb29165a2c8433580c1202902e603581d70eba2cd458a8121166202e409e878f01962cec14e83fe818724d43ac857d24f2067203ec05f00fa0e940b183a50a0e096c18b407d821a017c37c818680bf04340b381d304021d743c79285020a1a2c325805f245e030c03e85012d8901f6511816680bf074c08581050c96059c345878f0eba07f41c5806b1d1a2494b6281ad04862b54112938700be01f2141cf6b22420b2c88f4201821a074c99b80a883a7059c0e982010df2059c2e287170311080605481d382ce074c24887e283a705f40e5c7911545059e0b381cb0749059e0b381cb839605f40ee41cb871650ec3ac8753033b1244157416781524cdc0b1c251073d043616180bf165e15fc08693ef17bd04360558261173902fe05f8b4901562e740af826117be04340148676821b02ac0c040bf8156096c5ce40ab817e2d2405581cb17c902ae5dd80ab079a2cbc2bb8b61017e2d24161817f1626153c55e94fc815702fc5a480ab058605fc58980bf16922eec0be9807165e2f942bb854f29fa02ec40c917902ce058c086811b10cd02fe0ce80bf06bd06765dd83cd165e15dc5b080bf05863ae45f2835102fe2c4caf58825103646ac04d82270402067424884450b4627aa05fc685017e06765ef825916c102fe33183cd165e0b0c75c8be502fe2c4c6d588ff22f207f41a68351177615dc05d81672bee058c188810d0136046c3ec8297017e074c1108b770752067430b828305c60b72211c2bb22750f360be82c286bf0b0c75c8be502fe2c4c1a891d92376026c41291ab1042242c9d5829714fa0434ac48bba852f3ae45f2979d0fb22f8c37e8b7680930bfc27b8297038a252cbaf80490c7e1e1a0cbc4f703fa1a341af819707990d5618e92ca85df03b41aa817d031e5d0435c86b501960bbc541903285df03b46e997952f32188c37a8b7102fe2e145e0849d1619014617d81c500a106ae113820105fe0bbc0d542f18846060a0eecaa703ba0bc2078c0f12cb9114e229901a88c3118406d81d58cca075426984cf20c51186230846f09a61354808446f9db63fb2230d017205a13447fa41a183426062229d00f09a23fba21fcf5d05ca3daa217cf7f06e63d72080c1fd020110b6216842f203a0bdc809442f857e0ca4807442da03640441879024885310a4803901105d24092214c42920060dcc809442985ca0ca4804441d9ef63dfc1948f6a8833097c12c8c5482ab0e04ab89563016a046c0aa4417ab3a4722207c10b0bde5372206c9b71956096469d437586ea5cca205c50b04c226ca204c57b0cbd101e09c8ca0880b01a415b84ca8807056cb81440180220efa0e1c1c310d905862bb833b092e04840608cf502c10ffe0608fec87fb27b41fe90c109aa433a1fec4d109810fee3e7869709f10fe64129179046e21b453941098212105a1d1c12115a62e245a6811f166904ee1d197df02750fdec0382a882af04f45878c59300e2f842a7834d170e5594412881b02ae048424887750212038483643f58f561ea41f686de864b085434285950c6e0c921ced79d0b920e721f9ca8d2d42124c32d83ed10150fc6060901887df123494143ed8dce158a1f5d0412072134481e43e99f9a3f5c2688faa87cf134c7d443d187a20f9c87682e522650f9e17b82df21ed0f4688d90e504a6443a1e3c57109690f16895915105ca441a1e1c3e70c550ebe1f383ae877b0f9c1e843a787ce1672139c3e704e500262028008872b101c0044373880600221b3c47b00110d96284800886c7121c004435b880200221acc3ff00110d2620580088687140c004433b89f60022196c3fb00110cae1fc800886530fdc004431587ea0022187c3f300110bde1f8800885eb0fbc00442e987da0022172c3eb00110b7e1f4800885a30f1c00442cd878a0022165c40f00110b262068008857f102400442bd8c4e002215dc6290011009e2a5802685570e0c24d40bf86f602fa14fc48f0a390a7603584b88533019428242978b7e1de2149c4e312710a3e2f3841c82eb16040ba426591aa008a0d5c3830355098e9ce980101d508ae00e87de83af1c1c0c786a2832b0d6405884bb044d01ae3ad819503ae08ac52994ed29d60ca41328c5904c650d49ad806b0e661e8499c956d0521099671181950301098e11594eb065653b452985810eb609942a887f109324d6c21f425387fa0022115ce230fa1086e239851f08dd081623c83a484074c4c24c8a0a83af008c3ad81d7065a1e3c52994eb063a0c9ca7685810f66154c9ad966d060a122c31f87a52672021c39093a50cba117c22b8d852681075e0ca94ed065a388c0c095ef0521071e38394cf0d4506be3aa899a82e707f41a8837b067104be037848d11f503d64ca800881df10f432f40818c4202044d340eb81d610bc00440dd800250ac067c4390cbd03061e1800880a30e04122824704064d44197401b8d0a006a00bd33705320144115400f801e49ec004400f801e15fc9f7400fa66e005c007805180460c2200bc017070e052c0288a1f02fa08fc0e3835b02f6030454580cf16222c4c1668b00819f033c174821a819f2e6c59b8b9d16f25a3ca3140c19732) (ReplayFast.packedGroup 6 0x2560be80a8806b00d404c810d015e025204cc09901862f7204cc035172e2a945da8035172e09545ad80b9170a02644b582c102f607f45868103009a095c5b841038aea0dac436886f121a206c8bf94af0fae1d0c072c6030d36039205cc0990582297405c8bdb006a2e5c04c833f02062f2c6e494b3078e2dc448882e304d6528c0ee81cb032e08dc5ee4103820602e45ed8bb50aea00d45cb836b0132052c4b582c1026e042c436886f121a45fca5787d728e61cdc30187390d362d6c67f80e517822f74b9193eb0f622dc48c98b42821700d45cb802b046a0b8c5b881130395040e05c8bdb176a15d404c8035172e206440d890d10de52bca59947300561cdc5e58b5b05c604dca7240b9813200d405c40e5a75636acaab85d68173077402481ca815f3ae40ee409981ca2ca405780b90f9e00d45cb809909f103965da80af01721f3c0618bdd09f200d45cb8b851652116c12d9179168621b40fe804d16e20fe48d080b11619030e01a8b971d722a9205cc035172e0b04086805f012a2f6c75c8b4325022e141278b5b071205d4bd4810b0d5e0b5c57686870f8a2dc45308b0c815f2ca401a8bcb015e043402f809517b602e45c2891f1b820c8c5e040b9858200d404a8eb916862e5c1c28aed04ca2c345b8824f03261c4c5ad40af97961f3c5948035172e13e468c8b850133096cbb98b42806b026401a8bcb058205fc58680c316522ed402e845b1686209441380a11036215c8d593eb17ba2f0417786230e4e2f6c5b889c304a22e14a708b5a81330b040be82c102fe2c34086818f17ba49c4348857d006a2f2c02e8b432aae20648f78bb5017229d407a403585820264160817f161a1f3c061803500c22ca407b8b4301ca054a01ac035178202bc160817f161a15340618b2900ba2d0ca7e80e5903245e405c8dc2818705f416040af85820266086928102fa0b040c7817f161a01740578b42806b0b042bd85532dd21264c0981db23fe030c01a810d00be02649388a6d0e2a166c51a860902fa0702061c2c1093247fcb74857b0aa6000c2cd84390892150490f8d9e806b0b0401a82c102fe2c345ee81b314fd02be050848281330b04c0996e90af602643f88929243a00d4516409989320b040ed9813006a4b9a04acbdd172e0b043e7805f17b60264594814b071607740e5817b161a2ed42a7809516e2469437e8df92ede23fc4848c4f01ee47bc3fc8b8523565d8404d80d301c21a4410d80af17822bc40eb40af8582064c4da80c0812b07f41ab95a3012902665ee8099161a05243e7805f17b62e5c1a081dd039602c4af7835d14ca0e240fe9489235a03dcae6878716e222a437e8b850e462ed204ccb9706d21f3c02f8bdb14d6096c5b88b4306ae072c42f813f265d018e366814c80bb01842be8a7500ba01840c09271126a185c3e7933b01310176030818124e224d430b83510f9e018c04c86630f0e01741d840638f1e01862a9819500c6123403083b50b3604e4c1494b70a6214cc29a83ef151202bc9a988df02e50186031848d032a07f4061818100c20d441bd88e10f6a00044dc810304421a2c22a84112e0a0f3a061c063091a065475c8553029257bc1ae80b101ca166c298857b10761a8c08c813d01861dd4084844b01c23faa08cc1fd0702464c0ff40c380c6154c246859b0a62018405891f3294a0d74af7819503fa088406182952cf61eac21096d68187018c24681191a72031c3a640618aa6018c246859b0a6a06540c08173030200340c088e102064704061806104ed039624685530a66166a031c063000606540fe925101ca0d441bd88e1029e0ce408191c12f6503960318aab033a02d40ca81fd021a3ae40c080b12ada198c0e8917701c907465948bdd172e0ddc22d947b068220948bc873722fe21b413487bd0722177c37a82e30f4a2f6a031c195021a0674031819501720744100406384462ca422d947906ce5dcc8bc882b0d22408c5c2886d122e48043f3896300c5088e8bb820181ca0764470419d832a043475c8b2117722ed40ce817f03a709845c741d19d7204340ca81d1033a05fc13089aa833b0604b3880cd1609065608683fb0d72032c35a903282070dec0fe835114b502e65508b288133043402f80990172030ebad8180817350343b383851d7215f43d981492bde0d7405893cb092212ec4ba822913de35e40298117148610e425e4099821a15f42a980b90132060406586b50b36043402f8491032a08fc1849000813304341bf8351072e0c040869271126a185c1a8837f017215f42a9805f0186124424480cb0d6a026408184bb1bb2280422481e512ce37ec70380091b31030e477810c8173043475c87b30712287c08581fd2ad20604470835123b2088c04d81e70906203c0b982872f4e018692881d880bf043402f807d01720184082868b2ad2030a030c06102fe02e450f81dc80c3060405c810500c20c1c49b406180d6075c05c8a1f0f1e018419d8bc104be2cf2030c38d00d6075c05c810b0e6e041432585b70eba0184181960280c3074c0ce88c116462cb40308b18833b0dbc090819c83a72bfc5bf8b8900c22d8a0ced5632d02209459e8b072b5e2f1205cc06b03ae1d7409e878f01961ad414e80b902fe06747f680c1035b08e45a9419d833a0fc4590419d82422de45be826106ce03045c28491201d)) (q (ReplayFast.packedGroup 6 0x3c0be817b00ba009c041c48d0c6a09845804027812a003c04187cf00be1afc0be858507161ecc0a58027015e026c68d85af287a561420b919303b902be2a9959111f65b14025845f0f861ca4a1e92850cb60fb204dc41d05060cac1969148812b003c3e7805f0d7e025204cd0ef1ee60bd488940958a6e043c29b8953086e020c2a9858507160264514812d012a041c0c5823d08725b1468d826e812b28a42c2838b2c8a025421a843d087610e4521840f2b09026621a858527762674ac2409584de255c68d40838b0a1ecc0a5865f04e228bc9dd80c8801f003c0544021aede0bca007c7cf00be0a8402e87ad0b0a1ecc0a5809500460bcc1a380210dfa126432f8af1086e10d416380b704ce0b9c0078179266e29b415a839f0b6219f42a7836d05c25c241d280f7303a38544028ac101de1b82007c0950f9e017c0108af1062e020c007808b84aa0e7a010c09500461f3c02f82a106c200840458099091e0d92045c361012a1f3c02f82a100420c5c041809901160d92010c58502f249b40108335042d02663e7805f0542017437d854b08ea0c5c55792a2812b09243e7805f0542017400d82d308ea0c5c01182f3012a1bf42b7943d091e1cdc0608343043a1e5428a88f4812b1f3c02f82a100ba008c17986fd05a6092404a836701820d0c8999109145a0f7204ac01b01060c5c045c2552ae60e7a041c3170d0a01de12d83a480bb0aa402e803502fa287c18c8b9a80bb0aa40be8a18804f08cc9d69580803f12341da801f084a03ac03a808b014e00b4941809715b1006e00b801b18b2006cc0386a300ee043401397f9122e20ac22d805c804f01dc086801b300e005c0be8b2d02fe2bdc1a68b250e761df402e849101062c643ed87751636451401383670c6a2c8a041c54f069a1cec37e9733234a0c4c47f8905120e242448687f5108e1fe446186910dba1b7c22286630c4a2c543c980a102b101de086801b300e005c0be849102fe1a8c03b8af7165a2cac1a6854f03be2c54aab88191042243448586510dbe1a440958b1b05fa0e6a03bc01b300e005c351805d021a2b2c0be817f010601dc587815708b6209440d95572eb62d1203bc017003612442a9809900ee1a1410a9391064a0c2cbaf97be80ef005c0bf80771592026408683770036601c351805d15961244057837905fa30c418f80b905b6046c0b2809b104a20a4583917f0fee02ec2a5839b0ca6025205cc49107c627ac2498643034102be03b8099021a0ddc00d9807002e1a8c02e8acb02fa05fc0578ad30242116caed8b34815f0594412917f01362bf45838aff01761e5c0b086630925026e0b2882510366044aab8b3d01fe2cca03bc099021a0ddc00d9807002e1a8c565817d092205fc1a788a7073a172418187db064e2b341d18985112a6044412854f01ee206c8bf96bb00ee0a948d583f328561bd404d97310765026600d9807002e1a8c02e8099021a02ec22d88290fee025204cc3070d49025624880f50d222102041d807092205fc2a98b1117c202ec22d88251052206c3fb93ef0272020c04a8b75068a1f4c060836701ea11b43488517088a53f45a34095b00e0e749cb8b4701ee054a041d80716222f1416793eb16ea0e745a3405d821a006c00b817d092205fc5d88b0500ba2cecc038bb90a9e0d345908377023e53f45a98819104245e4486890b2df65fe40b38bb705fa0e6c31b864302a90176c038bb902fa2c840bf8b05092211143488a1116fa5e743ed8bb708862da200dc01702fa006c0578b3b02fe017200dc03504be005c0be803502fe006c02e80cd1629006e00b8095021a017c0eb817d02fe017458a8035168a006c00688671666020c59a401b84b22cc200bc01b002e02bc1d2401781320b1c02782a900360e9412482d3002e01f405e9427073e2444283881b02f2136a00bc099058e092416980c3073e005c1d680230171030e04c82c705a60a8439f801b074a092401182f301860b0c3ba8f0d0b79030e3d982a100360e940fc8099058e013c154834b0f5a0924169827904ce1bf417394c9075a052c0bc8585287a4a1415a959d25ce1aa40a2862f0eee47341b086ed109615642a0850d050902f603e8169075a0df40bc88a7056a190417940b98542020c17940998046006c23f8099021a02a499b82f081330bcc00d83a5009e0aa41698099054209441cf828d015f097c01a409984920264a3997f911860e7c1d6869102f21394a7a40998dfa0924488891722fe20ac9d582b502f2116c1d6404fb00e02a200dc01b1d720aa200dc023009e0b4c16182f3015209240578179056a0d4400d82c706e2509cb99891105420c2c04c91bb073d006e0bc82b52f3a006c1508375073d02be1d680bb1a325984163979d0541013e05480af073e5d6c16387cf00be0a843dc824905a6008c05e82f30d561bf40da83ad01820d0ca1e8521009e446a057c029266e060a04cc6a1017a04ac44780f4812b046c05c817d01320bbc0c7810d018602e401a8095015d030e5d88bb716422794bfc4099817205f40bf80350d4602545828099177102e61698095049102be0eb810d02fa0334592409980ba553c59d4095815202640bf80951482017409d848d0e990266060809906860254a238035015205fc520805d03e60bbc01a901901762bdc58a954f165902660609447223d) (q (ReplayFast.packedGroup 6 0xe9204bc023010a2764a27815b016202b404b96e9014a04ac13740a5add202144ec80b10ac20f541eb80a7025603ac1db844108aa4bbc093845709ce029439980e3211a0eb412483a505e602ec3228281204104ae07182a9075a0924179836101761c0c32a872f2041025e011808506920b2c15483ad058e09241d282f3101a1eb40a3836f2da2537c412908d041625e2027c17f009d024604b809123e504868a7912905ca441208fc11f024243e41ca914882430b2c00490fc823f10bc7bd411d86920bdc1298f50822700cc8e44111a0ca134c895410bae0621fa072d0e7223e0dcc89080b503d600cc86391c90f120f12061c95907e902ae0e1823480fb00cc68d405d82fe00b201ec45b049100b60af82f1004100ae02e803d073d008600c83d90d7e0e840119807040e051c12480ab05e60b1cb68834704ce2094415881b0fd2245c0fb9463054200ac01083a480571a141a892dd044e571c15a4021828e057cbc58507073d006600c8a1f02be061c4d08016803312440af818708fe1a1400c83532ce619bc0f386d90d22001423b839f0aba052401084310e9e005a010c77b0491004e061802b02f2004c27281c506aa5cea009c02b01520bec01181790042006c2ac8383093204dcb498a2100260444b7489e7005a0cc43da87b700020b6c27f81f0805b5a4c09b85830706052c2a081bf086a044c016876909fe281a015c10d062e066c011836b0f5e042c05486bf08ea039415a827b028a00ac436886f0322206c8bf82a9089a09242ba88ab00fa12ca085c021115e006c0548843062e042c1024113a9e60aaa085c0a903121a141ae80b1158206aa010c0a90046042c15a811300420d82085c1790215044e1fb810b80460bcc18b821106c2061cbb782b501cb096c04583a480fb1b94072400580fa042c002801a82170cf40618475062e0d84150811d075901f63e7807c800b1afc1d080230f721604035810b24da341410b872f000a0cd406180cb0ee208c4815410ba502030c03583cb075a0c5c1b082a104da50ca061c19b001d022e0bc8317015200a404540958872015425e97be80db422c17290908067030c01985e70c8e1934054806d03c6484404c406d806601b406186470c9a192c2f4908d0bce17942d685cd21de429cc0f8043034a20bc35d810b02264d6c116944322264e9c04a4113a9ba4a148a080cb0532408a085c6bb0bca450c2f1913d0bd242340c685ad0b9a4a5c8a086070cb20a6444f90230dca4bdc8a2911303f62912083cf8700124412019c5e70c9a00cc083810b2422043e05a803882173d2484e80092155041e32680330bce16b40f193a72156427417290a081ff3cac8148009201503d602187ec816b10fc195800921cd00e67bd90f905ea447a019c1bb0c8e193424a806d0bd2179c2f185e50c9607b401c80b500660dfc938817d072e4d6c55583548067191c32685e30bca01b42f481ed0bce192c07f80f52f6e00cc9ad40ff892a154c03780c92d8a14040ee40b5837607b494b80b5092a4f0c2a980f500de21fc06482a7098e05ac0b8840b13ce091486b832f047d03d6bdb8247081902d624a946702fa2aacbdb824701690326967922108bd02d620c8ccb04a2323a01cc1bb0c8e193424a864b016a00e4019868902fa1032019c06d0bc6191c32580c906aa59dc0194039837608bc01c80f5016a16b4326806d0bd207b49d38647092a179c2f185e5278603fc8df935b01920d541c482432cee56ec083826118e2315c37e9099220a21248944107992231b45b882eb2e2503fe2f485e7006a1b0c8939103157e425a07ac0b500da17a4323864d092a178c2f2864b041e097c12d80ff048e0d548df87cd071203d412195bb16e259dc4c38d3c807302d42d6864d037601b42f481ed274e191c24a85e70bc617942e6803904be03fc12391bf0712090cadd981b16e103fe12f8209150a05f414840f584be08240198ccb06aa59da01cc22f0072445c8798849211d00e601c90ff05ca448a01cc03921c242ec842944304fa562a01cc2e509524224861827d007101b62f181eb00da03d406b8f8281ef182c20240f581ee03fc0f585e90bca17347a08f871ef6010c07a40f781ae01b607f80f700da50643268107001240ba083c0ff01ee01b4a0c81eb0bd2178c2f285cd1e3a3ca47968043306e20dc91981bd09523c9a07fc5e703d603dc036800ba832002c7ae406d80da07ac2f38f5d21ce193419585e721f201b6326806d05ea002488f406d83d617a42f185e50b9a01b479d8f691eca010cc1b883724663d8425481bc80db07840f5864d05ca03fc0368f4481ff20bc0f585e90bc603fcc1b8f7681ff07ac7a0406d80da1aeca219317045a07ac323935b1f0903de0f585e70c9a025207ac8310952476a077c4df28ed03261aa89688187191c01a864d06c502fe1758dad15ea21b4289956e817b40f4140910e817343d4871832b1eb502de05b90f3059643ea05bc3950012451a057d149059244da04ac09521f244dc1ad8f7a812b025487783491eb9025612980091ee5020e247879a80bb538405f4027801e01740be817b01061f3c02f800f02fa05ec01386bf0aa616143d9814b012a1c1c24c865f146a10dc05b846923fe4714516822b243a026a04ac7cf00be003c0be81d3018202541308b98812b13341a1823a804f) (ReplayFast.packedGroup 6 0xa47ac8f7d00b2179c6d78efd3002489c0528011077e056421c806280533bf40148f591b5e3ddc15f8f7102ea3e049d28f3100b210e4077921122c23d1c06784cd014a150427085991e6905d67bb82bf1ee236bc77e817522c203be02c843901dd05d67bb82bf1ee236bc77e8059087248447a380cf099a02942a084e1016e3cd2067c1c7288e134c79a40b78efe03da014c0b705920b2c897802910fa112481380d11fbd00a616582c9225e3b7477e80a5019e484485484491fbe02942668edd1dfa016421c854109be13848b09071056e01a441f881513960344823902700aa00a497b412187be0f742d68400816f189405b402d8c1e178c99d802d242904260848775024105a60b491371ef60c5488f416982d20d24195911282d33dac17b8f7282cf056443e40f78dca03da08ec169023a059a0b4c11d22a9059e363915c823b1b2c3619156820b183c00740b982ce02e4172816881f3418416f906e81cb02940508a348123039404840718d4603e475c888c80a7026408e81e30ca2040c02c80630192022405286d12dba0414038824700a6447c12983430d12403a08ec05901eb1164298806280a70b4407a82e505be02640f581e303d2014c851908d0086178408e913510f620f48f5922d037a503c72284a51fae4a1c820411d8eea4d94156887707a103d617282cd05be02640ea906726ca0f440f581e303d2014c851908d01ea5022038c099020a439c02c80630a6202240aa96dd008a0234038811d21d2036c803411d85ee134482f410581921a0435140998132047404c81051eaa0b7c7b0416985ea3de20b3d119017200247b34121a2a2451417b912a820b026418a835b21b900b604581050059019603288ec81cb039415f816681cb039417b825321bd03960b490ea80db0dcc890404189e603943be817503d2078c3cc80df024205ec2ee806d307e010c0d28837246606f402084a9209505d60ba8179207e44841dd911e81cb058c0ba8179207e448488f80e5077505ee3be80df2076418487c909d095a09fc1c7417985d20b948a44175a1ce05c687c832921f905a6172910a82cf0244194837321b50596052800f0226092a0b1c00f0226248a029c16302ca0bdc0294165a16e0b9485f4163a182432416f90b88123024487490dd061e43c2048c09122120ba4896409185be0d6488a400581220012055c0ab00090586c15800482bb101c002415b87e600120acc409000902060408004825f04bc0024157932600120aac8510009054e53a8004829b08540024139827200120a4ca590009051e48e8004827f1214002413b8976001209bc333000904c63c78004825b30fc0024105820a0012095c3990009048e2fb800482332a34002410398b20012074c93500090326c0c8004818f215400240bfa7de0012058d325000902b60c78004815349c400240a791820012052c57b000902862a88004811715f400240898afe0012042c17b000901f60be800480f312440024077891a0012031c59b000901862cb800480bb155c00240598aa60012029c253216901360318059227500f64668004805b0e2403e402b9a820012014c5ad077d008e0308004803f06c4967401980ea4f02000c35d0002005e05888e68003001401488bf0026008c00b81fd02f607940f4800127da4e7400c4001800a07a40f28001005222fc00980230e0e005c00f835d03fa05ec0a48089278200ac00cc243071200643d492eb2c2900ae0fe824124a20ce410c87a7005500a600288bf06ba05ec12396dd00526052015c23f07f900a600296dd00de031c69c93ed24420fba00cc23f0031008e0028017003e155c2bd95ef008e12c427787050b35007e002835d02f6597407480b130290066383813d0eea0ff200bd5ef000a05240fe838106ba22a40bd9761117e13dc01480b1238e18248d682211c164854000860f0232007c555809a802705fc002400f8066195a002c0a90d7e00141d68013058e0e84176800f003205e415a8249002e008c17989dd05865314150401780460bcc00283ad003205e415a83a501420924054801305da003c16186bf07420b1ca6282a1002e26341b040178032005c054833708fd006618b807701521afc00283ad00260e84176800f05860c5c16382d50116008c15a82f30492040c0264005815200ac3e780050032017c2a182a10552008c1798347049202ec01680bf062d00b60af802d074a02a40158671002e060c1bf80b12efa0662016c02b0152096c18b80171342058a015d241058600b4163802b049100b601682a12cae02ec124402d80460bcc054802d002e014c154815f007a206447f93b706c215642e582b500420c6c124836701763dcc5559022807b45e401e405382be0acc054404f8ade0f2426c812309ad00860bf8017009e05fc0bc802107a602a2010c17f0046013c01080850ac20d4c0bc82fb00a604c40ae80a7015a01e4a738a0680a70bec02e805325de537cbd88a070191017617d931b03d9013e0bf8179075a0214054805d12f900860bf802306a605e40a4802110724944065837b009e0b0409587b30b0228740fe80a4825705fc02782c102f20eb41248097819a0432027c1790042032c0bf835313421afc1d0837b00465cfc1d682c705e60434bc782a0804305fc0278179012e04ac01083ac825705fc05440a584be)))) (q (q (ReplayFast.packedGroup 6 0xbc7c48f4f0efa0194305827925f6045c799401f8012046403c810f010613346d9877d0c26000c002810709520e4c45286bb242201640438f4909be01a47c44019889200649618f6a80335efc21c8003283260040ac8db301ae3862005c00b021d00167208e3f000a41bc03c8077003241dc00f90650c2648a404183e13002004479b80a5010e197c83980092f7e418200fc00520de01dc00f8f37065641ca00fc00520de01dc83982e520c211240258fb327da034c7fb4019a0e60014837807706e60ca4165906120ca159479b40058032001483282f720e5001600f8019000a418423b92273002004401e97be803f0064002906120ee0b241878f3718ce419200cc06f02a6022400c907708ee007c83d80371e6e03141374037800a418427a9065006e3fdc06a846500ce3ecc1ed8455017900deb6e8036803f41dc00f8ff701c6038479b96dd1f65007e362800520c203642338f3704e613d444881cf20c900660029061076a0a3c00f4005800a00641d5847706b603e41f08f36800b001400fc0e31e6d001600c83ab08ee106c0a980c920ca022c044817d000a07a483d8ff720a6118c3028067284622141de4019806e007c00c403781c23eca00fc6cf20ed006623b817f20ee0eac03780191e6e04a401b80d91fee143c83d85fb08b9006623b817f00de41dc2e983ab20e6054c21286f32b1a0224040801920fe17e400f905520f61e147fb829925660f0a062c0d90a1e3fda05ec6c920f1005600b8015018a03b40f180bc81db005c00a80ed02ca058c08980f106f20b6418f973a81db031405ec6b508510056054937f011a005407681c9038a02f2076c37b2dd9005e00d806d03d206040ee81cb06ba005a04cc085025e2234227932302ed000603c801b03ba072c3f380012e39013602680c100b901be03b8042809b1c1cc0386a2808701640ba4005800a45f2010c17528ed00362138098800f001cb6b8f7312fa008403e800d00860132006c07d001a010e96781732fbd003622a9704800f001c3a6806f00fa488407640078222032408890ef04be01f4003800d1d12010a003c11121de096412f80cb2046001c10f8043a11a38442f08043020504462108455009903b60aa842101da05d400d4103906e48cc1d740b789a602da076c4510099033e088911e8157044c082812a8107184c007405d80f2020c02e801302ea1c1c03c805d00c614c400980ab020604e40768e031512056a055c15700f2033cc00805302e2033c00d8707300201e4076924f00c6022c0b480ab051d033e00d8079019e01e40768707068644dc88f830f229103b60768151010503b65db80ed00f22c1402e806302622edc01f8079099a05ec03c8bb7160a04842668179007e064cc0091f7275a21f4a3b86d70f42115425f95b1063a0c8412681ac832700fc03c81928243133403c803f0312062c0908168831300fc03c817b84c61944048417980262c120adcb8f175e2ee45638bba81572e3c5908bbb1a3202ac12a8b7d16d20c345a9414d8096023403981ef2856016407286a3038e3ae44658a92827b01f409e4131814a1a8a092c5b919be06ba08cd801021d03f624c80db82ca05ea061d425021d02f60528124807f04c401f80bd05fa49f4b5085eb02b502f605e848f0292022418d8180817b00fc32780ed091e020c02e8175053e02f417f863c817b0be4061408382ae02fc00d819a807f055c0cb8083033216d405f80890a62193c24781990de60ee41da805901da1a8c116927d0232030c12e814d08aa26c437183052efe00fc4ec8415017a0fa406d80fc817b034c0708452807f0464327848f0de603b4351877d0d7e4944339922f248e06740cf84d1007e03840c4908d017a427c1068178807f3f447da803f1f41067e3be819f01c23ebc7d3803f1f31067e3be83eb211a00fc835419d9f7a0674a2186bb119e0e9c7ee80e1031106767e780e12211066e04481808333066407686a3091e49f422a81190336143c0ea80e1033a067c5318fce833f133c1f3419d9f623f842688fd28337276420a84608333193c24785a8832f055c09e8171811202fa041c64f091e05c40cb8199010609ba0ccc48f027203b420a802b00b21a8c0318089027a032c23041978c9e123c21280838106186408c41798baa069c91a83c28107193c041417182ae4c7c08c406d82e2447c03690e682e305e40b84195857e447a0c9c18b02d10646052819e831f157c0ba418b80964a6c2b2818b02ba006a0c5c5650096062c9f68651085a1b8422a81b68317062c0c6c3630069062e025929b02ba062a0c4c1892259062e09987068313442c2689068830f17f431692b300d105de04481768307008c0ee417fa0de0d6483b417d8c1e4cd207cc0f920c905ee0758077023d05ce065800d029e0dec0bd81fd1c0a183c019812702e6494447081e705f65ecc23e97a701d247020bdc351019607f411081e711c105d60528062819f4eb436f402980523e0c892832b229500a60148f830012452a014c02902ea033c880817b242242b402c8efd228e0d2489c843901de45840be9447038e134c83a417d8c163bf426680a50a82138483a82b700d220fc40a88b31396274c82693a522a505ee880802902ea3bf4c00922700225efc0ac84390079021e05281af086a192c04341759dde3a542f389cc819f) (q (ReplayFast.packedGroup 6 0x4eac5bc84330cd21bdc027407380be1f3ca39828b0b662d3a038c00f2a9e1ee4003807d0e0e00ac40c8821121a242c9d586f500be2cdc47484ae809b01dc014c063005100ae130800e8043107c0a04007801e0984003401d8056008444e84350099005e002801711b61ea2005c00b19c5005600e801480db007407e406b803a020a034c01d02c9019e00e810480cb002c0964063803a02aa011c01d00450186005820280bb0074089405b801627d202bc00b027d01560058a3480a7002cb55404d8016150201ac00b00c500c67bf903101a23f9200cd0d101be431c26790d8801f007401a4007803a00d40038013001e26ac02f400f800e004c5cc40078302001c00c8b2a800f00645db80970016006405680e924da185c018804d090202ec00790232f564ba40038aab2dad01366ba8c052a9e31f2007c01d00ee003c014c029002d00c600e800b01d249b430b837f0f6600641a8813b00b200c406586892ef21adca1a933b1c321504af980f3072e0d44074837f0f660b145378276806323840ec801d11c204ec1a880e90f6649440a78275058a1bbcb51803f0061012e00e849901ca036a014c02907ca01fc9cf812a802f005c04d404798f21c640a38447098e010c014853d016900ee000811b0075010e002980128ee1ea201ec01d001600640728499007a4ae407e404180de006a01fc06f000100ce00e816502c6020c019930301e20efc05c403b86ce030423584dc806f01dc31a4031803202c2017c05d1abd007e019842a803b002c05f4019801600640a980048033002c00e801f0142052403e80790032032c014813d00d6126435c81532de600d435a8a8301fe10e491b40198032007c29580a88033007400c802d907200a6012800080330094000800b003e052403c80a1003a04f424c802501ca0064aa0816f0309009600581528043002c29c8601024d007e005801d02a601f400093032de60024bdf91870f550076005801b0ec61ea43d2864b026e054c3ed82b904061ba439940198e3e5d02005c0a50036007400c805d0176007c00c8079001602245cc81810eda02ca00fc01f014a1c1c39d947b0039007e045810c803b02240c0801f003a01e4044876d139d007e0448b1c803b022458e80890125002e03080a50a4a006401f8651031200140c5800a80330224045818280235094913807b02ed002e3d4802104dd0016002800b0022005e03681410001004600580050135002e00594470001002e00880170016159403a88fb02a9005e05280110a52018a008c0a5024a0c14183800500160394a2593a70f4216b439987b1000218346d0807900b2029427085410876047401a400b800a029402c80630006000408f84e10872150400c8ee6800b07ac00882ff03d6000400284491072104a002c1eb0009002608f800581860006005800900f200d40028001002e007487e904f00da4524306944b273a12ac8ab812b01ca2f1c34a8bae803b01e401a86c700da183488183732299005e023870500d9000600483e1001600140008079001207a40f18041002e006c04c81dd039608941c381fd005a0912000c00b00f20014004804703c60234382801d00c200040b084f309de042c2018611093e57ec009878703b9002e002800b01220164004800500ea23ec07a400b80120f84002800900b2057402980630112005a002c009000a07ac02593ed0aca007c0ae800b009a0094038874c8017444c0ca9120800b0024025808d00e600a400f8005007a0a3c0f740058012012c9f68565003e001402c8063011602240c5800b021200bc6ce86b4805300240f2801f285600f400485650052013402e8367222500a600481e9029a159400f8025831a04ca00fc00900960234039805b003a4fb42b2844700f2001422480250052058406383bf230e00d401b8031003e40c2018c329057a3f54850908b224a068c018882f224e1aec8bd935a803f3f948aa9093003e023c01d81a30426375441981511012028a01bd14b0d964522014c01b0012012c9f68447089202340398079005100be81784d1203100a60ee8101039500960048565088e01e414781e902c2089400d81dc80130024008c16900220094014913b06923dfa014c2cb057e3dca012c169002202bc7bd401180866002004c003000a002408f80111dce3dec8a4832d223e00948a88439088e112490880291fc642ac034883d245a068c0689091205e059c06340259ef60cb488f8ee7004900460048011005e1074165832b224100be00c811f004b000c077401fa2b2424c073904e803336cc1658ef48023002408f8005003e134c00580a509e64c4c0638447089200a400c9187002248449cf80251efe3d240fa85cf0f0a061a012c2cb21263f9485785db0426009200cc01f09a6073400c401f9f120b2c8ad4019a422006416590af01ee456200ccf7f1f0e02dc7a4400980120f04087844904d200241e0810f00f2000c002832b09a236cc00580a502c613cc0b0879d0f323e1c04a8f3301ba039c0a1400b80361c1a004c079000a00240058019021e015402b903f211600bc00d8707019e007c089402f800a058c279801f8f32039c894401980120044914400b80120044914911e8013002488f8f7b28324fca004c0190016002408c80a5099a043ca0c8f2f00f2020c002801f0f3e1e6427893130942) (ReplayFast.packedGroup 4 0x2b400b80010236006440c91792df6043200cc007175e4fac59d4017802201dc0c7801a802305440af8180800f001c007400d800a0094014400782a2057c0c080070082000c002804d00c60d8c211400782be008a002c77d0007001c03e802b173200ac003807d171e001c015801900de052c001800502b210d43c1880300c2005a002c00500b201f40a5800d007e05ac0b68135002e00443258053003a0a4c3d28027021e23ec31f801f00b61e1c0dc402788921764209400d800a009c042807d00ca00340078b9117365dbcaa78b65166e25bc0d4805f001e2e445cd8b792ede5c445b2891129620a9a006c10b2e0600343fd92bd09420642006c00d244e03aa013c15f014d0066015800702be029c027800700fa1c1c00c806500ee03040238043223d0066027800f000e01f40158b9b00fa1c1caa7805f004e2cdc34a803b16ca0064488828b28e601245a74019806e00148bf8c5127561bd402180190f5500ee02f80370ade01f40a58721053601cc5bc8913122a1d248f187f70075013e003802b02be029c003807d0e0e00ac042804f17222e6c6e98057152a045419d904a809f003c003807d0e0e00ac0a58071235658a404f809d152a153caa787ad028a15bc4a18b3717220d5c24b80fb00e62444489917f054621942b491e31b56))) (q (ReplayFast.packedGroup 3 0xc006800f0576002c018400d80fa032c00682fb00590036003800f11c20ac2005c00700fa003c5908481001614fc0068b230022375c09140118006001429d800f00360aec03480e500da1124765400b800e01f40058b23001b000c02c800f003600d4037844906ca004c008400b804a001400d849900b2039403684410015001e0068007021a03340074013800a019c035803903d60052008c00305764522003c007160a003c00981d2800f00445dc80071676553c0074011802e0044012803d0035005e0038017003a2cec00c93ea803b00bc63b954f1ac10066001882112162ee41a69465005e22dc63b40178022) (q (ReplayFast.packedGroup 2 0x1140b58289205d0026003800d00ee00040b580090892104a006c0590069001e0058007001e098458e400b804a001c0018005001a01f4007801b1642002c034805d00ce12640748b23021a0d9434a80332052014435a400b800e000c00782bb001a01f400580590036004402a8b2306ca40940698fdc8023) (ReplayFast.packedGroup 1 0x3000a002c0068077001e00040048021000e0d0c1b2870700962a6a003c007001a01dc00080092536)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36403 : (runProg 6 (evenMask 217) (s36403,get4 s36403 0) p36403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h84 h88 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R (R Z7127 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),Z4379,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5152,Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6134,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3641,(R (R Z7500 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1327,Z4564,Z1327,Z1327⟩,⟨(R u8 Z2040 8),Z5492,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u102 Z2774 102),(R (R Z6529 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z483 u12 12),Z3874,(R (R Z7762 u64 64) u128 128),(R Z483 u12 12)⟩,⟨(R u84 Z1450 84),(R (R Z4910 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2248,Z5667,Z2248,Z2248⟩,⟨Z2964,Z6696,Z2964,Z2964⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4118 u12 12) u76 76),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z5852,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3055,Z6875,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,Z7149,(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),Z4423,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,Z5230,Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z6196,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3722,(R (R Z7604 u64 64) u128 128),(R u8 Z261 8)⟩,⟨Z1354,(R Z4636 u103 103),Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z5528,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2807,(R (R Z6566 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨Z531,(R (R Z4051 u12 12) u76 76),(R (R Z7786 u64 64) u128 128),Z531⟩,⟨(R u93 Z1486 93),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z5712,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2988,Z6738,Z2988,Z2988⟩⟩,⟨⟨(R Z905 u20 20),Z4196,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5014 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),Z5994,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6908,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R Z7265 u108 108),(R u1 Z44 1)⟩,⟨Z1194,Z4476,Z1194,Z1194⟩,⟨(R u102 Z1957 102),(R Z5289 u103 103),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u84 Z2664 84),(R (R Z6292 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z340,Z3762,(R Z7698 u108 108),Z340⟩,⟨Z1385,Z4666,Z1385,Z1385⟩,⟨(R Z2183 u108 108),Z5575,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2841,(R (R Z6598 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4076 u12 12) u76 76),(R (R Z7814 u64 64) u128 128),(R Z563 u76 76)⟩,⟨(R u29 Z1504 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),Z5751,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3011,(R (R Z6805 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R Z959 u20 20),Z4247,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1765,(R (R Z5038 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z6040,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3182 u64 64),Z6984,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R (R Z7361 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4527,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u102 Z1976 102),Z5444,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2731,Z6430,Z2731,Z2731⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3830,Z7736,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1412,Z4715,Z1412,Z1412⟩,⟨Z2230,Z5612,Z2230,Z2230⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z6644 u108 108),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4099 u12 12) u76 76),(R (R Z7848 u64 64) u128 128),(R Z745 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z5821 u103 103),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3034,(R Z6849 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1024 84),Z4343,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1814 u103 103),(R (R Z5054 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),Z6092,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3260 u128 128),(R Z7020 u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3375,Z7131,(R u1 Z11 1)⟩,⟨Z1095,Z4396,Z1095,Z1095⟩,⟨Z1835,Z5176,Z1835,Z1835⟩,⟨(R u49 Z2589 49),(R Z6144 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3651,Z7534,(R u84 Z177 84)⟩,⟨Z1341,Z4580,Z1341,Z1341⟩,⟨(R u8 Z2050 8),Z5498,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2778,Z6538,Z2778,Z2778⟩⟩,⟨⟨Z502,Z3878,(R Z7769 u108 108),Z502⟩,⟨(R Z1462 u76 76),(R (R Z4915 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2256,Z5671,Z2256,Z2256⟩,⟨Z2970,(R (R Z6706 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4136,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z5857,Z2435,Z2435⟩,⟨Z3062,(R (R Z6883 u64 64) u128 128),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z7154 u108 108),(R u65 Z31 65)⟩,⟨Z1146,Z4432,Z1146,Z1146⟩,⟨Z1867,Z5248,Z1867,Z1867⟩,⟨Z2645,Z6244,Z2645,Z2645⟩⟩,⟨⟨(R u102 Z283 102),Z3729,(R Z7613 u108 108),(R u102 Z283 102)⟩,⟨Z1358,(R Z4644 u103 103),Z1358,Z1358⟩,⟨Z2150,Z5537,Z2150,Z2150⟩,⟨Z2818,Z6572,Z2818,Z2818⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4056 u12 12) u76 76),(R (R Z7795 u64 64) u128 128),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R Z5728 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,Z6743,Z2992,Z2992⟩⟩,⟨⟨(R u84 Z920 84),Z4211,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5018 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2502 49),(R Z6004 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6923,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R Z7275 u108 108),(R u65 Z64 65)⟩,⟨(R Z1198 u88 88),Z4490,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u102 Z1963 102),Z5301,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2668,Z6386,Z2668,Z2668⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3767,(R Z7705 u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1394,Z4675,Z1394,Z1394⟩,⟨Z2187,Z5580,Z2187,Z2187⟩,⟨Z2852,(R Z6604 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4080 u12 12) u76 76),(R (R (R Z7822 u64 64) u108 108) u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R Z5766 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3018,(R (R Z6817 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u84 Z969 84),Z4314,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1782,(R (R Z5042 u12 12) u76 76),Z1782,Z1782⟩,⟨(R u113 Z2520 113),Z6060,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3207 u128 128),Z6993,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3596,Z7371,(R u1 Z102 1)⟩,⟨(R u29 Z1266 29),Z4535,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1996,(R Z5456 u103 103),Z1996,Z1996⟩,⟨Z2745,Z6440,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z434 65),Z3850,(R Z7741 u108 108),(R u65 Z434 65)⟩,⟨Z1420,Z4723,Z1420,Z1420⟩,⟨Z2234,(R Z5627 u103 103),Z2234,Z2234⟩,⟨(R u113 Z2927 113),(R (R (R Z6651 u64 64) u108 108) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z750,(R (R Z4104 u12 12) u76 76),Z750,Z750⟩,⟨(R u29 Z1556 29),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),(R Z5826 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3041,Z6853,Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1031 84),Z4350,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1819,Z5068,Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6102,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3323,(R (R Z7035 u64 64) u128 128),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R Z7138 u108 108),(R u65 Z19 65)⟩,⟨(R u24 Z1111 24),Z4406,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1845,Z5186,Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z6154,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3689,(R (R (R Z7551 u64 64) u108 108) u128 128),(R u65 Z221 65)⟩,⟨Z1345,Z4588,Z1345,Z1345⟩,⟨(R u102 Z2070 102),Z5504,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2787,Z6546,Z2787,Z2787⟩⟩,⟨⟨(R Z506 u76 76),Z3882,Z7774,(R Z506 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z4919 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2268 u12 12),Z5693,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2978,(R (R Z6712 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4176,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5005 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5867,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3072,Z6892,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R (R Z7162 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u24 Z1155 24),Z4444,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1871,Z5263,Z1871,Z1871⟩,⟨(R Z2652 u20 20),Z6264,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u102 Z293 102),Z3738,(R (R Z7629 u64 64) u128 128),(R u102 Z293 102)⟩,⟨Z1369,Z4651,Z1369,Z1369⟩,⟨Z2157,Z5550,Z2157,Z2157⟩,⟨Z2831,Z6578,Z2831,Z2831⟩⟩,⟨⟨Z554,(R (R Z4066 u12 12) u76 76),(R Z7799 u108 108),Z554⟩,⟨(R u93 Z1495 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z5735,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2996,Z6759,Z2996,Z2996⟩⟩,⟨⟨(R u84 Z924 84),(R Z4224 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1736,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2508 113),(R (R Z6025 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6930,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R (R Z7291 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4504,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u102 Z1967 102),Z5426,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u84 Z2672 84),Z6410,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u8 Z354 8),Z3794,(R (R (R Z7717 u64 64) u108 108) u128 128),(R u8 Z354 8)⟩,⟨Z1402,Z4686,Z1402,Z1402⟩,⟨Z2198,Z5593,Z2198,Z2198⟩,⟨Z2867,Z6616,Z2867,Z2867⟩⟩,⟨⟨Z671,(R (R (R Z4089 u12 12) u76 76) u103 103),(R (R (R Z7832 u64 64) u108 108) u128 128),Z671⟩,⟨(R u93 Z1528 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z5772,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3025,Z6839,Z3025,Z3025⟩⟩,⟨⟨Z979,Z4322,Z979,Z979⟩,⟨Z1788,(R (R Z5046 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z6068,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),Z7006,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R Z7378 u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z4543,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2001,Z5462,Z2001,Z2001⟩,⟨(R u102 Z2763 102),Z6500,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3856,(R Z7748 u108 108),(R u65 Z447 65)⟩,⟨(R (R Z1438 u12 12) u20 20),Z4730,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2238 u108 108),Z5636,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2939 113),Z6660,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4108 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1566 29),(R (R Z4987 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),(R Z5833 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3046,Z6858,Z3046,Z3046⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4364,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1823,Z5115,Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6114,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3328,(R Z7061 u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R (R Z7144 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1128,Z4415,Z1128,Z1128⟩,⟨Z1851,Z5216,Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,Z3715,(R (R Z7565 u64 64) u128 128),Z244⟩,⟨Z1349,(R Z4626 u103 103),Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z5516,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2797,Z6556,Z2797,Z2797⟩⟩,⟨⟨(R Z511 u76 76),Z3886,(R Z7778 u108 108),(R Z511 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2300 45),Z5698,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2984,(R Z6724 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4187,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,(R (R Z5009 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u80 Z2476 80),Z5958,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3080,Z6901,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,Z7180,(R u1 Z40 1)⟩,⟨Z1186,Z4458,Z1186,Z1186⟩,⟨(R u102 Z1951 102),Z5276,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2660,Z6280,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z308 8),Z3758,(R Z7690 u108 108),(R u8 Z308 8)⟩,⟨Z1381,Z4660,Z1381,Z1381⟩,⟨Z2171,(R Z5563 u103 103),Z2171,Z2171⟩,⟨(R Z2837 u103 103),Z6586,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4071 u12 12) u76 76),Z7803,(R Z559 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z5746,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3000,Z6795,Z3000,Z3000⟩⟩,⟨⟨Z934,Z4232,Z934,Z934⟩,⟨(R u102 Z1751 102),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2512 113),Z6030,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3158,Z6954,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z87,Z3578,(R Z7346 u108 108),Z87⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4512,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u102 Z1972 102),Z5433,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2682 49),Z6418,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3813,(R (R Z7732 u64 64) u128 128),(R u8 Z360 8)⟩,⟨Z1408,Z4703,Z1408,Z1408⟩,⟨Z2211,Z5605,Z2211,Z2211⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6628 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z696,(R (R Z4094 u12 12) u76 76),(R (R Z7841 u64 64) u128 128),Z696⟩,⟨(R u93 Z1532 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5778,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3030,Z6843,Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1017 84),Z4332,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1801,(R (R Z5050 u12 12) u76 76),Z1801,Z1801⟩,⟨(R u49 Z2528 49),Z6078,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3237,Z7010,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R (R Z7391 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1307,Z4552,Z1307,Z1307⟩,⟨Z2035,(R Z5483 u103 103),Z2035,Z2035⟩,⟨(R u102 Z2770 102),Z6516,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z465,Z3861,(R (R (R Z7753 u64 64) u108 108) u128 128),Z465⟩,⟨Z1443,(R (R Z4906 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2243,Z5646,Z2243,Z2243⟩,⟨Z2953,Z6676,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4112 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1580 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),Z5845,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3050,(R Z6865 u108 108),Z3050,Z3050⟩⟩,⟨⟨(R u29 Z1044 29),Z4370,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z5133,Z1827,Z1827⟩,⟨Z2575,Z6128,Z2575,Z2575⟩,⟨Z3337,(R (R Z7094 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z7128,(R u1 Z5 1)⟩,⟨(R u93 Z1082 93),Z4382,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,(R Z5168 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6136,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z139,Z3642,(R (R Z7521 u64 64) u128 128),Z139⟩,⟨Z1329,Z4575,Z1329,Z1329⟩,⟨Z2047,Z5493,Z2047,Z2047⟩,⟨Z2775,(R (R Z6532 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z491,Z3875,(R (R Z7765 u64 64) u128 128),Z491⟩,⟨Z1452,(R (R Z4911 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2250,Z5668,Z2250,Z2250⟩,⟨Z2965,(R (R Z6698 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4119 u12 12) u76 76),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z5853,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3056,(R (R Z6877 u64 64) u128 128),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,(R (R Z7151 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),Z4424,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1863,Z5231,Z1863,Z1863⟩,⟨Z2626,Z6200,Z2626,Z2626⟩⟩,⟨⟨(R Z272 u38 38),Z3724,(R Z7605 u108 108),(R Z272 u38 38)⟩,⟨Z1355,(R Z4639 u103 103),Z1355,Z1355⟩,⟨Z2133,Z5529,Z2133,Z2133⟩,⟨Z2810,(R (R Z6567 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨Z532,(R (R Z4052 u12 12) u76 76),Z7788,Z532⟩,⟨(R u93 Z1487 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),Z5714,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2989,Z6739,Z2989,Z2989⟩⟩,⟨⟨(R Z906 u20 20),Z4199,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5015 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z5996,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3100 u128 128),(R Z6910 u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,Z7267,(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),(R Z4483 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z1960 102),Z5298,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2665,Z6362,Z2665,Z2665⟩⟩,⟨⟨Z343,Z3763,Z7700,Z343⟩,⟨Z1386,Z4667,Z1386,Z1386⟩,⟨(R Z2184 u108 108),Z5577,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u24 Z2844 24),(R (R Z6599 u64 64) u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z564,(R (R Z4077 u12 12) u76 76),(R (R Z7816 u64 64) u128 128),Z564⟩,⟨(R u29 Z1505 29),(R (R Z4962 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,(R Z5761 u103 103),Z2329,Z2329⟩,⟨Z3012,Z6810,Z3012,Z3012⟩⟩,⟨⟨(R Z960 u20 20),Z4248,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1770,(R (R Z5039 u12 12) u76 76),Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z6046,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3183,(R Z6985 u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z7362,(R u1 Z92 1)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4528,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z1983,Z5448,Z1983,Z1983⟩,⟨Z2734,Z6432,Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3843,Z7737,(R u24 (R u8 Z372 8) 24)⟩,⟨Z1413,Z4716,Z1413,Z1413⟩,⟨Z2231,Z5614,Z2231,Z2231⟩,⟨Z2893,(R Z6648 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4100 u12 12) u76 76),(R (R Z7852 u64 64) u128 128),(R Z746 u16 16)⟩,⟨Z1553,(R (R Z4979 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2365 109),(R Z5822 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3035,Z6850,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1025 84),Z4344,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1815,(R (R Z5055 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z6096,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3261 u128 128),(R (R (R Z7021 u64 64) u108 108) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3395,Z7133,(R u1 Z12 1)⟩,⟨(R u24 Z1096 24),Z4399,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1836,Z5177,Z1836,Z1836⟩,⟨(R u49 Z2590 49),Z6146,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3680,(R (R Z7538 u64 64) u128 128),(R u84 Z183 84)⟩,⟨Z1342,Z4583,Z1342,Z1342⟩,⟨(R Z2051 u38 38),Z5499,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u102 Z2779 102),(R Z6541 u108 108),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z503,Z3879,Z7770,Z503⟩,⟨(R u29 Z1468 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2259,(R Z5680 u103 103),Z2259,Z2259⟩,⟨Z2973,(R (R Z6708 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z830,Z4152,Z830,Z830⟩,⟨(R u93 Z1595 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2456 u64 64),Z5858,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3066,Z6884,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R Z7155 u108 108),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),(R Z4440 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1868 u108 108),Z5252,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2649,Z6252,Z2649,Z2649⟩⟩,⟨⟨Z290,Z3733,(R (R (R Z7617 u64 64) u108 108) u128 128),Z290⟩,⟨Z1359,(R Z4647 u103 103),Z1359,Z1359⟩,⟨Z2151,Z5539,Z2151,Z2151⟩,⟨Z2820,(R Z6573 u108 108),Z2820,Z2820⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4062 u12 12) u76 76),(R (R Z7796 u64 64) u128 128),(R Z537 u12 12)⟩,⟨(R u93 Z1491 93),(R (R Z4934 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),(R Z5729 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,Z6744,Z2993,Z2993⟩⟩,⟨⟨(R u84 Z921 84),Z4215,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1712,(R (R Z5019 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6006,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6924,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R (R (R Z7277 u64 64) u108 108) u128 128),(R u65 Z65 65)⟩,⟨(R Z1199 u88 88),Z4491,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u102 Z1964 102),Z5302,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u84 Z2669 84),(R (R Z6398 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3769,Z7708,(R (R Z350 u72 72) u103 103)⟩,⟨Z1395,Z4679,Z1395,Z1395⟩,⟨(R Z2188 u108 108),Z5581,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u24 Z2853 24),Z6606,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4082 u12 12) u76 76),(R (R (R Z7826 u64 64) u108 108) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),(R Z5767 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3019,Z6831,Z3019,Z3019⟩⟩,⟨⟨(R u84 Z970 84),Z4316,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1783,(R (R Z5043 u12 12) u76 76),Z1783,Z1783⟩,⟨(R u113 Z2521 113),Z6062,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3208 u128 128),Z6996,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,Z7374,(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z4536,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1998,Z5457,Z1998,Z1998⟩,⟨Z2749,Z6444,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),Z3852,Z7742,(R u65 Z440 65)⟩,⟨Z1426,Z4724,Z1426,Z1426⟩,⟨Z2235,(R Z5628 u103 103),Z2235,Z2235⟩,⟨(R u113 Z2928 113),(R (R (R Z6652 u64 64) u108 108) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4105 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1557 29),(R (R Z4984 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),(R Z5827 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3042,(R (R Z6855 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1035 84),Z4354,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1820,Z5110,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6104,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3325,(R (R Z7036 u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,Z7139,(R u65 Z20 65)⟩,⟨Z1114,Z4408,Z1114,Z1114⟩,⟨Z1847,Z5189,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6156,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3707,(R (R Z7556 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1346,(R Z4622 u103 103),Z1346,Z1346⟩,⟨Z2073,Z5505,Z2073,Z2073⟩,⟨Z2793,Z6550,Z2793,Z2793⟩⟩,⟨⟨(R Z507 u76 76),Z3883,(R (R Z7775 u64 64) u128 128),(R Z507 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z4920 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z5694,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,Z6713,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4178,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1638 80),(R (R Z5006 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5868,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3074 u64 64),Z6893,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R (R Z7169 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u24 Z1158 24),Z4446,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1885 45),(R Z5269 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2653 u20 20),(R Z6268 u108 108),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z294 u72 72),Z3739,(R (R Z7631 u64 64) u128 128),(R Z294 u72 72)⟩,⟨Z1370,Z4656,Z1370,Z1370⟩,⟨Z2158,(R Z5560 u103 103),Z2158,Z2158⟩,⟨(R Z2834 u103 103),Z6580,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z555,(R (R Z4067 u12 12) u76 76),(R Z7800 u108 108),Z555⟩,⟨(R u93 Z1496 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z5736,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2997,(R (R Z6763 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u84 Z925 84),Z4227,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1737 u38 38),(R (R (R Z5031 u12 12) u76 76) u103 103),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2509 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6931 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R (R Z7319 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u24 Z1205 24),Z4506,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u102 Z1968 102),Z5427,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u84 Z2673 84),Z6412,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3797,(R (R Z7726 u64 64) u128 128),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1404,Z4687,Z1404,Z1404⟩,⟨Z2199,Z5598,Z2199,Z2199⟩,⟨Z2869,Z6620,Z2869,Z2869⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4090 u12 12) u76 76) u103 103),Z7834,(R Z692 u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5774,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3026,Z6840,Z3026,Z3026⟩⟩,⟨⟨Z980,Z4326,Z980,Z980⟩,⟨Z1789,(R (R Z5047 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6072,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3233 u64 64),Z7007,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R (R (R Z7382 u64 64) u108 108) u128 128),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),Z4547,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2002,(R Z5465 u103 103),Z2002,Z2002⟩,⟨Z2764,Z6504,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z452 65),Z3857,(R Z7749 u108 108),(R u65 Z452 65)⟩,⟨(R (R Z1439 u12 12) u20 20),Z4731,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2239 u108 108),Z5638,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4109 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1567 29),(R (R Z4988 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R Z5834 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3047,(R (R Z6862 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z4366,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1824,Z5122,Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6118,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3331,Z7063,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R Z7145 u108 108),(R u65 Z24 65)⟩,⟨Z1131,Z4416,Z1131,Z1131⟩,⟨Z1854,Z5217,Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3716,(R (R Z7587 u64 64) u128 128),Z247⟩,⟨Z1350,(R Z4627 u103 103),Z1350,Z1350⟩,⟨(R u109 Z2115 109),Z5522,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2801,Z6560,Z2801,Z2801⟩⟩,⟨⟨Z512,(R (R Z3899 u12 12) u76 76),(R Z7779 u108 108),Z512⟩,⟨(R u29 Z1483 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),Z5699,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2985,(R (R Z6730 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4188,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5010 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5966,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3082,Z6903,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R (R Z7256 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1187,Z4466,Z1187,Z1187⟩,⟨(R u102 Z1953 102),(R Z5286 u103 103),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u84 Z2661 84),Z6284,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z309 8),Z3759,Z7692,(R u8 Z309 8)⟩,⟨Z1382,Z4662,Z1382,Z1382⟩,⟨Z2172,Z5568,Z2172,Z2172⟩,⟨(R Z2838 u103 103),Z6588,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4072 u12 12) u76 76),(R (R Z7807 u64 64) u128 128),(R Z560 u76 76)⟩,⟨Z1500,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z5747,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3005,Z6797,Z3005,Z3005⟩⟩,⟨⟨Z936,Z4240,Z936,Z936⟩,⟨(R u102 Z1755 102),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2513 113),Z6032,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3179 u64 64),(R (R Z6958 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3579,Z7351,Z88⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4516,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u102 Z1973 102),(R Z5435 u103 103),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2708 113),Z6420,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3820,Z7733,(R u24 (R u8 Z363 8) 24)⟩,⟨Z1409,Z4704,Z1409,Z1409⟩,⟨Z2212,Z5606,Z2212,Z2212⟩,⟨(R Z2889 u88 88),(R Z6630 u108 108),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4095 u12 12) u76 76),(R (R Z7842 u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R u93 Z1533 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z5780,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3031,Z6844,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4338 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1811,(R (R Z5051 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u49 Z2529 49),Z6080,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3254,(R (R Z7015 u64 64) u128 128),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R (R Z7394 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1321,(R Z4559 u103 103),Z1321,Z1321⟩,⟨(R u8 Z2037 8),(R Z5484 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2771,Z6520,Z2771,Z2771⟩⟩,⟨⟨Z466,Z3866,Z7754,Z466⟩,⟨(R u84 Z1444 84),(R (R Z4907 u12 12) u76 76),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2244,Z5653,Z2244,Z2244⟩,⟨Z2958,Z6680,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4114 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1581 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z5847,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3051,(R (R (R Z6868 u64 64) u108 108) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z1065,Z4372,Z1065,Z1065⟩,⟨Z1828,Z5135,Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z6130,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3339,(R (R Z7106 u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,Z7129,(R u1 Z7 1)⟩,⟨(R u93 Z1083 93),Z4384,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1833,(R Z5169 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6138,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z141,Z3644,Z7526,Z141⟩,⟨Z1330,Z4576,Z1330,Z1330⟩,⟨(R u8 Z2048 8),Z5494,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u102 Z2776 102),Z6534,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z492,Z3876,(R (R Z7767 u64 64) u128 128),Z492⟩,⟨(R u84 Z1454 84),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2253,Z5669,Z2253,Z2253⟩,⟨Z2967,(R (R Z6700 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4120 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z4998 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z5854,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3060,(R (R Z6880 u64 64) u128 128),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,(R Z7152 u108 108),(R u65 Z29 65)⟩,⟨(R Z1144 u88 88),Z4427,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1865 u108 108),Z5232,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2628,Z6228,Z2628,Z2628⟩⟩,⟨⟨Z281,Z3725,Z7608,Z281⟩,⟨Z1356,(R Z4640 u103 103),Z1356,Z1356⟩,⟨Z2136,Z5531,Z2136,Z2136⟩,⟨Z2815,(R (R Z6568 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4054 u12 12) u76 76),(R (R Z7790 u64 64) u128 128),(R Z533 u12 12)⟩,⟨(R u93 Z1488 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R Z5725 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,Z6740,Z2990,Z2990⟩⟩,⟨⟨(R Z907 u20 20),Z4200,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5016 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),Z5998,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6912,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,(R (R Z7271 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R Z1196 u88 88),(R Z4484 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u102 Z1961 102),Z5299,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2666,Z6382,Z2666,Z2666⟩⟩,⟨⟨(R Z347 u72 72),Z3764,Z7703,(R Z347 u72 72)⟩,⟨Z1390,Z4668,Z1390,Z1390⟩,⟨(R Z2185 u108 108),Z5578,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2846,(R (R Z6600 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4078 u12 12) u76 76),(R (R Z7817 u64 64) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z4963 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),(R Z5764 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3016,(R Z6811 u108 108),Z3016,Z3016⟩⟩,⟨⟨(R u84 Z967 84),Z4251,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1773,(R (R Z5040 u12 12) u76 76),Z1773,Z1773⟩,⟨(R u113 Z2518 113),Z6050,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3205 u128 128),Z6987,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R (R Z7369 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1254,Z4531,Z1254,Z1254⟩,⟨Z1984,Z5449,Z1984,Z1984⟩,⟨Z2736,Z6434,Z2736,Z2736⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3847,Z7738,(R (R u8 Z375 8) u16 16)⟩,⟨Z1414,Z4719,Z1414,Z1414⟩,⟨Z2232,Z5615,Z2232,Z2232⟩,⟨(R u49 Z2895 49),(R (R (R Z6649 u64 64) u108 108) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4101 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z4980 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R Z5823 u103 103),Z2382,Z2382⟩,⟨Z3037,Z6851,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1029 84),Z4346,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1817 u103 103),(R (R Z5056 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3263,(R (R Z7026 u64 64) u128 128),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3399,(R (R Z7136 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u24 Z1107 24),Z4402,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1837,Z5180,Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6148,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3682,(R (R Z7545 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1343,Z4584,Z1343,Z1343⟩,⟨(R u102 Z2067 102),Z5500,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u102 Z2780 102),(R Z6542 u108 108),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z504,Z3880,Z7772,Z504⟩,⟨(R u29 Z1471 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2265 u12 12),(R Z5682 u103 103),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2975,(R (R Z6709 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4160 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R Z5002 u12 12) u76 76),Z1606,Z1606⟩,⟨(R Z2457 u16 16),Z5859,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3067,Z6885,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R Z7156 u108 108),(R u65 Z34 65)⟩,⟨Z1148,Z4442,Z1148,Z1148⟩,⟨(R Z1869 u108 108),Z5253,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2650 u20 20),Z6256,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u102 Z291 102),Z3735,Z7618,(R u102 Z291 102)⟩,⟨Z1360,(R Z4648 u103 103),Z1360,Z1360⟩,⟨Z2152,Z5540,Z2152,Z2152⟩,⟨Z2822,(R Z6574 u108 108),Z2822,Z2822⟩⟩,⟨⟨Z550,(R (R Z4063 u12 12) u76 76),(R Z7797 u108 108),Z550⟩,⟨(R u93 Z1492 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),(R Z5730 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,Z6745,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z922 84),Z4216,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1733 u38 38),(R (R Z5020 u12 12) u76 76),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2506 113),Z6010,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6925 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,Z7278,(R u65 Z66 65)⟩,⟨Z1200,Z4498,Z1200,Z1200⟩,⟨(R u102 Z1965 102),Z5420,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u84 Z2670 84),(R (R Z6400 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3773,(R (R Z7711 u64 64) u128 128),(R (R Z351 u72 72) u103 103)⟩,⟨Z1396,Z4682,Z1396,Z1396⟩,⟨Z2189,Z5586,Z2189,Z2189⟩,⟨(R u24 Z2856 24),Z6612,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4083 u12 12) u76 76),(R (R (R Z7829 u64 64) u108 108) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z4967 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z5768,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3021,(R Z6832 u108 108),Z3021,Z3021⟩⟩,⟨⟨(R u84 Z971 84),Z4318,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1784,(R (R Z5044 u12 12) u76 76),Z1784,Z1784⟩,⟨Z2522,Z6064,Z2522,Z2522⟩,⟨Z3209,Z7001,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z7375,(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z4538,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1999,Z5460,Z1999,Z1999⟩,⟨(R Z2757 u38 38),(R (R Z6448 u64 64) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,Z7745,(R u65 Z441 65)⟩,⟨(R Z1435 u20 20),Z4726,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R Z2236 u108 108),Z5633,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2933 113),Z6654,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4106 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1564 29),(R (R Z4985 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R Z5831 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3043,(R Z6856 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4358,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1821,Z5113,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6106,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3326,Z7059,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,Z7140,(R u65 Z21 65)⟩,⟨Z1120,Z4410,Z1120,Z1120⟩,⟨Z1848,Z5190,Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z6160,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R (R Z7560 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1347,(R Z4623 u103 103),Z1347,Z1347⟩,⟨(R (R Z2081 u72 72) u103 103),Z5506,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2795,Z6552,Z2795,Z2795⟩⟩,⟨⟨(R Z508 u76 76),Z3884,(R Z7776 u108 108),(R Z508 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),Z5695,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2982,Z6714,Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4180,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1644 80),(R (R Z5007 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5869,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3075 u64 64),(R Z6894 u108 108),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R (R Z7171 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1161,Z4447,Z1161,Z1161⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5273,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R Z2654 u20 20),Z6272,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z300,Z3741,Z7688,Z300⟩,⟨Z1376,Z4658,Z1376,Z1376⟩,⟨Z2159,(R Z5561 u103 103),Z2159,Z2159⟩,⟨Z2835,Z6582,Z2835,Z2835⟩⟩,⟨⟨Z556,(R (R Z4068 u12 12) u76 76),(R Z7801 u108 108),Z556⟩,⟨(R u93 Z1497 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z5743,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2998,Z6774,Z2998,Z2998⟩⟩,⟨⟨Z926,Z4228,Z926,Z926⟩,⟨(R u102 Z1749 102),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2510 113),(R (R Z6027 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6950,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R (R Z7331 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4507,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u102 Z1969 102),Z5428,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u84 Z2674 84),Z6414,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u8 Z357 8),Z3799,(R (R Z7729 u64 64) u128 128),(R u8 Z357 8)⟩,⟨Z1406,Z4688,Z1406,Z1406⟩,⟨Z2209,Z5601,Z2209,Z2209⟩,⟨Z2872,Z6624,Z2872,Z2872⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4091 u12 12) u76 76) u103 103),(R (R Z7836 u64 64) u128 128),(R Z694 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z5776,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3028,(R Z6841 u108 108),Z3028,Z3028⟩⟩,⟨⟨Z981,Z4328,Z981,Z981⟩,⟨Z1799,(R (R Z5048 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u49 Z2526 49),(R Z6074 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3234 u64 64),(R (R Z7008 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z7383,(R u65 Z118 65)⟩,⟨(R u93 Z1299 93),Z4548,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2003,Z5472,Z2003,Z2003⟩,⟨(R u102 Z2768 102),(R Z6508 u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z455,Z3858,(R Z7750 u108 108),Z455⟩,⟨Z1440,Z4732,Z1440,Z1440⟩,⟨(R Z2240 u108 108),Z5644,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2946,(R (R Z6670 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z768,(R (R Z4110 u12 12) u76 76),Z768,Z768⟩,⟨(R u29 Z1568 29),(R (R Z4989 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2396 45),(R Z5835 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3048,(R Z6863 u108 108),Z3048,Z3048⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z4367,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1825,Z5125,Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6120,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3333,Z7066,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,Z7146,(R u65 Z25 65)⟩,⟨Z1139,Z4420,Z1139,Z1139⟩,⟨Z1856,Z5223,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6172,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3718,(R (R Z7596 u64 64) u128 128),(R u8 Z249 8)⟩,⟨Z1351,(R Z4628 u103 103),Z1351,Z1351⟩,⟨(R u109 Z2116 109),Z5526,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2802,Z6564,Z2802,Z2802⟩⟩,⟨⟨Z525,Z3946,(R Z7780 u108 108),Z525⟩,⟨(R u93 Z1484 93),(R (R Z4926 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z5701,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2986,Z6734,Z2986,Z2986⟩⟩,⟨⟨Z883,Z4194,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5011 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z5978,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3087,Z6904,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,Z7257,(R u1 Z42 1)⟩,⟨Z1190,Z4470,Z1190,Z1190⟩,⟨(R u102 Z1954 102),(R Z5287 u103 103),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2662,Z6288,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z310 8),Z3760,(R (R Z7696 u64 64) u128 128),(R u8 Z310 8)⟩,⟨Z1383,Z4663,Z1383,Z1383⟩,⟨Z2180,Z5570,Z2180,Z2180⟩,⟨(R Z2839 u103 103),Z6592,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4074 u12 12) u76 76),(R (R Z7811 u64 64) u128 128),(R Z561 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z5748,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3006,(R Z6799 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R Z957 u20 20),Z4243,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u102 Z1756 102),(R (R Z5036 u12 12) u76 76),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2514 113),Z6034,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3180 u64 64),(R Z6964 u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3581,(R (R Z7352 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u24 Z1216 24),(R Z4523 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u102 Z1974 102),Z5436,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u113 Z2719 113),(R Z6424 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3821,(R Z7734 u108 108),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1410,Z4707,Z1410,Z1410⟩,⟨Z2215,Z5610,Z2215,Z2215⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z6636 u108 108),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z722,(R (R Z4096 u12 12) u76 76),(R (R Z7845 u64 64) u128 128),Z722⟩,⟨(R u93 Z1534 93),(R (R Z4976 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z5782,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3032,(R (R Z6847 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4340 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1812 u103 103),(R (R Z5052 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z6082,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3258 u128 128),(R Z7016 u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R (R Z7396 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1322,(R Z4560 u103 103),Z1322,Z1322⟩,⟨Z2038,(R Z5485 u103 103),Z2038,Z2038⟩,⟨(R u102 Z2772 102),Z6524,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z476,Z3868,(R (R Z7758 u64 64) u128 128),Z476⟩,⟨Z1446,(R (R Z4908 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2245,Z5658,Z2245,Z2245⟩,⟨Z2959,(R (R Z6686 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4115 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2411 109),Z5848,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3052,Z6869,Z3052,Z3052⟩⟩,⟨⟨(R u93 Z1070 93),Z4374,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z5143,Z1829,Z1829⟩,⟨(R u49 Z2577 49),Z6132,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3341,Z7120,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R Z7130 u108 108),(R u1 Z9 1)⟩,⟨Z1091,(R Z4392 u103 103),Z1091,Z1091⟩,⟨Z1834,(R Z5170 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R Z6142 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3649,(R (R Z7530 u64 64) u128 128),(R (R Z165 u12 12) u20 20)⟩,⟨Z1335,Z4578,Z1335,Z1335⟩,⟨(R u8 Z2049 8),Z5496,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u102 Z2777 102),Z6536,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z495,Z3877,(R (R Z7768 u64 64) u128 128),Z495⟩,⟨(R u84 Z1457 84),(R (R Z4914 u12 12) u76 76),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2254,Z5670,Z2254,Z2254⟩,⟨Z2968,Z6704,Z2968,Z2968⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4130,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z4999 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2433 u103 103),Z5856,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3061,(R (R Z6882 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R Z7153 u108 108),(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),Z4430,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1866 u108 108),Z5241,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2634,(R (R Z6232 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u102 Z282 102),Z3726,(R (R Z7611 u64 64) u128 128),(R u102 Z282 102)⟩,⟨Z1357,(R Z4643 u103 103),Z1357,Z1357⟩,⟨Z2147,Z5535,Z2147,Z2147⟩,⟨Z2817,Z6570,Z2817,Z2817⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4055 u12 12) u76 76),(R (R Z7793 u64 64) u128 128),(R Z535 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R Z5727 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,(R Z6741 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z908,Z4206,Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5017 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2499 49),(R Z6002 u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3102 u108 108),Z6918,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R Z7273 u108 108),(R u65 Z63 65)⟩,⟨(R Z1197 u88 88),Z4487,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u102 Z1962 102),Z5300,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u84 Z2667 84),Z6384,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3765,(R (R Z7704 u64 64) u128 128),(R (R Z348 u72 72) u103 103)⟩,⟨Z1393,Z4671,Z1393,Z1393⟩,⟨(R Z2186 u108 108),Z5579,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u24 Z2847 24),(R Z6602 u108 108),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4079 u12 12) u76 76),(R Z7818 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),(R Z5765 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3017,Z6813,Z3017,Z3017⟩⟩,⟨⟨(R u84 Z968 84),Z4252,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1774,(R (R Z5041 u12 12) u76 76),Z1774,Z1774⟩,⟨(R u113 Z2519 113),Z6058,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3206 u128 128),(R (R Z6991 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3595,(R Z7370 u108 108),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),Z4534,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1987,Z5454,Z1987,Z1987⟩,⟨Z2743,Z6436,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z408 1),Z3848,(R (R Z7740 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1417,Z4722,Z1417,Z1417⟩,⟨Z2233,(R Z5625 u103 103),Z2233,Z2233⟩,⟨(R u113 Z2921 113),(R (R (R Z6650 u64 64) u108 108) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4103 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z4981 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R Z5824 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3038,Z6852,Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1030 84),Z4347,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,Z5060,Z1818,Z1818⟩,⟨(R u113 Z2551 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3318,(R (R Z7030 u64 64) u128 128),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,Z7137,(R u1 Z18 1)⟩,⟨(R u24 Z1108 24),Z4403,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1838,Z5184,Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z6150,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3684,(R Z7547 u108 108),(R u1 Z195 1)⟩,⟨Z1344,Z4586,Z1344,Z1344⟩,⟨(R u102 Z2068 102),Z5503,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2782,(R Z6544 u108 108),Z2782,Z2782⟩⟩,⟨⟨Z505,Z3881,Z7773,Z505⟩,⟨(R u29 Z1472 29),(R (R Z4918 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2266 u12 12),(R Z5683 u103 103),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2976,(R (R Z6710 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4164,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u24 Z1617 24),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5866,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3068,Z6890,Z3068,Z3068⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R (R (R Z7157 u64 64) u108 108) u128 128),Z35⟩,⟨(R u24 Z1154 24),Z4443,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1870 u108 108),Z5255,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2651 u20 20),Z6260,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u102 Z292 102),Z3737,(R (R Z7622 u64 64) u128 128),(R u102 Z292 102)⟩,⟨Z1368,Z4650,Z1368,Z1368⟩,⟨Z2156,Z5547,Z2156,Z2156⟩,⟨Z2828,(R Z6576 u108 108),Z2828,Z2828⟩⟩,⟨⟨Z551,(R (R Z4064 u12 12) u76 76),(R Z7798 u108 108),Z551⟩,⟨(R u93 Z1493 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z5734,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2995,(R (R Z6747 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u84 Z923 84),(R Z4223 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1735 u38 38),(R (R (R Z5029 u12 12) u76 76) u103 103),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2507 113),Z6012,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6929,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R (R Z7282 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u24 Z1203 24),Z4502,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u102 Z1966 102),(R Z5423 u103 103),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2671,Z6408,Z2671,Z2671⟩⟩,⟨⟨(R Z352 u103 103),Z3793,(R Z7716 u108 108),(R Z352 u103 103)⟩,⟨Z1401,Z4683,Z1401,Z1401⟩,⟨Z2197,Z5588,Z2197,Z2197⟩,⟨(R u24 Z2859 24),Z6614,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4084 u12 12) u76 76),(R (R (R Z7831 u64 64) u108 108) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z5770,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3023,(R (R Z6838 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u84 Z972 84),Z4320,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1786,(R (R Z5045 u12 12) u76 76),Z1786,Z1786⟩,⟨(R u49 Z2523 49),Z6066,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R Z7002 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R (R Z7376 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),Z4539,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2000,Z5461,Z2000,Z2000⟩,⟨Z2762,Z6496,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z446 65),Z3855,(R (R Z7747 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R (R Z1437 u12 12) u20 20),Z4728,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2237 u108 108),Z5634,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2934 113),Z6656,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4107 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1565 29),(R (R Z4986 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),(R Z5832 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3044,Z6857,Z3044,Z3044⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4362,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1822,Z5114,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6108,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3327,Z7060,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3428,Z7143,(R u65 Z22 65)⟩,⟨Z1127,Z4414,Z1127,Z1127⟩,⟨Z1850,Z5208,Z1850,Z1850⟩,⟨(R u113 Z2612 113),Z6164,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R (R Z7563 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1348,(R Z4624 u103 103),Z1348,Z1348⟩,⟨(R u45 Z2084 45),Z5507,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2796,Z6554,Z2796,Z2796⟩⟩,⟨⟨(R Z509 u76 76),Z3885,(R Z7777 u108 108),(R Z509 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2299 45),Z5697,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,Z6723,Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4184,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5008 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u80 Z2470 80),Z5954,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3078 u64 64),(R (R Z6900 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R (R Z7172 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1167,Z4452,Z1167,Z1167⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5275,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2659,Z6276,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z307 8),Z3756,Z7689,(R u8 Z307 8)⟩,⟨Z1380,Z4659,Z1380,Z1380⟩,⟨Z2161,(R Z5562 u103 103),Z2161,Z2161⟩,⟨(R Z2836 u103 103),Z6584,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z557,(R (R Z4070 u12 12) u76 76),(R (R (R Z7802 u64 64) u108 108) u128 128),Z557⟩,⟨(R u93 Z1498 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z5744,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,(R (R Z6778 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z927,Z4231,Z927,Z927⟩,⟨(R u102 Z1750 102),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2511 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6952 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,Z7344,(R u65 Z71 65)⟩,⟨(R u24 Z1210 24),Z4510,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u102 Z1971 102),Z5432,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2675,Z6416,Z2675,Z2675⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3800,(R (R Z7731 u64 64) u128 128),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1407,Z4691,Z1407,Z1407⟩,⟨Z2210,Z5603,Z2210,Z2210⟩,⟨(R Z2887 u128 128),(R (R Z6626 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4092 u12 12) u76 76) u103 103),(R (R Z7839 u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z5777,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3029,Z6842,Z3029,Z3029⟩⟩,⟨⟨Z988,Z4330,Z988,Z988⟩,⟨Z1800,(R (R Z5049 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u49 Z2527 49),(R Z6076 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3235 u64 64),(R Z7009 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R (R Z7387 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1304,Z4551,Z1304,Z1304⟩,⟨Z2030,(R Z5481 u103 103),Z2030,Z2030⟩,⟨Z2769,Z6512,Z2769,Z2769⟩⟩,⟨⟨Z459,Z3860,(R Z7751 u108 108),Z459⟩,⟨(R u84 Z1441 84),(R (R Z4904 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2241,Z5645,Z2241,Z2241⟩,⟨Z2952,(R (R Z6672 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z776,(R (R Z4111 u12 12) u76 76),Z776,Z776⟩,⟨(R u29 Z1569 29),(R (R Z4990 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2397 45),Z5844,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3049,(R Z6864 u108 108),Z3049,Z3049⟩⟩,⟨⟨Z1042,Z4368,Z1042,Z1042⟩,⟨Z1826,(R Z5130 u103 103),Z1826,Z1826⟩,⟨Z2574,Z6126,Z2574,Z2574⟩,⟨Z3335,(R (R Z7067 u64 64) u128 128),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z7148,(R u65 Z26 65)⟩,⟨Z1140,Z4422,Z1140,Z1140⟩,⟨Z1857,Z5229,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6184,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3719,Z7597,(R u8 Z258 8)⟩,⟨Z1353,(R Z4635 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z5527,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2805,(R (R Z6565 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z530,(R (R Z4050 u12 12) u76 76),(R (R (R Z7781 u64 64) u108 108) u128 128),Z530⟩,⟨(R u93 Z1485 93),(R (R Z4927 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z5702,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2987,Z6737,Z2987,Z2987⟩⟩,⟨⟨(R Z904 u20 20),Z4195,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2493 49),Z5990,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3093,Z6907,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R (R Z7264 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1193,Z4474,Z1193,Z1193⟩,⟨(R u102 Z1956 102),(R Z5288 u103 103),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u84 Z2663 84),(R (R Z6290 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z320,Z3761,Z7697,Z320⟩,⟨Z1384,Z4664,Z1384,Z1384⟩,⟨Z2182,Z5572,Z2182,Z2182⟩,⟨Z2840,Z6596,Z2840,Z2840⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4075 u12 12) u76 76),Z7813,(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),Z5750,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3009,Z6803,Z3009,Z3009⟩⟩,⟨⟨(R Z958 u20 20),Z4244,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1762,(R (R Z5037 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z6038,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3181 u64 64),(R (R Z6970 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3582,Z7354,(R u1 Z90 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z4524 u103 103),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u102 Z1975 102),Z5438,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2720 113),Z6428,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3823,Z7735,(R u8 Z366 8)⟩,⟨Z1411,Z4712,Z1411,Z1411⟩,⟨Z2229,Z5611,Z2229,Z2229⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6640 u108 108),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z724,(R (R Z4098 u12 12) u76 76),(R (R Z7847 u64 64) u128 128),Z724⟩,⟨(R u93 Z1535 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z5819 u103 103),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3033,Z6848,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1023 84),Z4342,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1813 u103 103),(R (R Z5053 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z6088,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3259 u128 128),(R Z7017 u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R (R Z7397 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1323,Z4563,Z1323,Z1323⟩,⟨(R u8 Z2039 8),(R Z5486 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2773,Z6528,Z2773,Z2773⟩⟩,⟨⟨Z478,Z3873,Z7760,Z478⟩,⟨(R u84 Z1448 84),(R (R Z4909 u12 12) u76 76),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2247,Z5666,Z2247,Z2247⟩,⟨Z2962,(R (R Z6688 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4116 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1583 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2412 109),Z5849,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3054,(R (R Z6873 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u93 Z1076 93),Z4378,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5146,Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z6133,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3351,(R Z7121 u108 108),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36403 ok36403)
