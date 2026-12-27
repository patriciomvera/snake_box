import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 117659421818926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 1130537660042870852) (lf 119310502109321) (lf 119310502109321)) (lf 16040943787)) (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664227982) (lf 783720904437121068) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762089264516544363790356) (lf 1153049057083326472) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9224480056519836713138)) (node (node (lf 11745222795) (lf 105564391891008) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 9298077843139431333934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 1153052358839484472) (lf 2056395) (lf 2056395)) (lf 1153056760108089528)) (node (node (lf 1548429) (lf 1144006673993547792) (lf 1548429) (lf 1548429)) (node (lf 17114325175) (lf 1130533258372415502) (lf 17114325175) (lf 17114325175)) (lf 1990891) (lf 3293449))) (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 1044936279962452104) (lf 116560447045686) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162629) (lf 140751984590875) (lf 59928820162629) (lf 59928820162629)) (lf 16980484325)) (node (node (lf 1138699) (lf 92369916657680) (lf 1138699) (lf 1138699)) (node (lf 31339638579237) (lf 1008901985317683246) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 882783597659455502) (lf 1761367) (lf 1761367)) (lf 16443416757)) (node (node (lf 79724190736521) (lf 900819991971561526) (lf 79724190736521) (lf 79724190736521)) (node (lf 864792845495992488) (lf 9371909865326282195008) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16980353229) (lf 140753461166160) (lf 16980353229) (lf 16980353229)) (lf 114852565098911132447113276)) (node (node (lf 15100797073) (lf 9371810759746200797200) (lf 15100797073) (lf 15100797073)) (node (lf 680003) (lf 1130493676490096662) (lf 680003) (lf 680003)) (lf 15638241477) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 3020201997) (lf 138551887888456) (lf 3020201997) (lf 3020201997)) (node (lf 990904631520952460) (lf 140754334679156) (lf 990904631520952460) (lf 990904631520952460)) (lf 1958123)) (node (node (lf 13758472331) (lf 12080021539) (lf 13758472331) (lf 13758472331)) (node (lf 134702859460773) (lf 963875884648546368) (lf 134702859460773) (lf 134702859460773)) (node (lf 16577650839) (lf 882787995705966614) (lf 16577650839) (lf 16577650839)) (lf 17114783975)) (node (node (lf 1243039678052057092) (lf 963886874261880899) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362575917) (lf 1130494775062216712) (lf 4362575917) (lf 4362575917)) (lf 17114587295) (lf 9445881521099197104318)) (node (node (lf 10773348927598900822020) (lf 123155906297886) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026932878649892996) (lf 137999715794980) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040927463) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3244399) (lf 2617368583) (lf 2617368583)) (node (lf 3154468879) (lf 139654889193596) (lf 3154468879) (lf 3154468879)) (node (lf 1728595) (lf 738665111048454152) (lf 1728595) (lf 1728595)) (lf 17248936169)) (node (node (lf 81604190059559036492267526) (lf 14362001475) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93694038668630720082395158) (lf 7084360466799689891884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368585) (lf 1098968476817162276) (lf 14564368585) (lf 14564368585)) (lf 16577798329)) (node (node (lf 100615985488019) (lf 105562780467216) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592311) (lf 137998105182220) (lf 4362592311) (lf 4362592311)) (lf 942181) (lf 3162371)) (node (node (lf 30239724199943) (lf 98967589650476) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745221) (lf 1130538757541249062) (lf 57730333745221) (lf 57730333745221)) (lf 197919140249672) (lf 3506491)))) (node (node (node (node (lf 90119) (lf 3457357) (lf 90119) (lf 90119)) (node (lf 101716168335497) (lf 100067638165556) (lf 101716168335497) (lf 101716168335497)) (node (lf 7181279307) (lf 140754334285892) (lf 7181279307) (lf 7181279307)) (lf 68726792478765)) (node (node (lf 92918464454791) (lf 3441021) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362444817) (lf 900814494748966956) (lf 4362444817) (lf 4362444817)) (node (lf 134704738771141) (lf 1153055654153191432) (lf 134704738771141) (lf 134704738771141)) (lf 68727329300533)) (node (node (lf 11745353871) (lf 138549740724348) (lf 11745353871) (lf 11745353871)) (node (lf 171527639580724) (lf 9371954891426951331886) (lf 171527639580724) (lf 171527639580724)) (node (lf 6510321741) (lf 1107993268392165444) (lf 6510321741) (lf 6510321741)) (lf 1040507)) (node (node (lf 1302559) (lf 9371720687753653223440) (lf 1302559) (lf 1302559)) (node (lf 9371810785588483047582) (lf 140754333843470) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7315726437) (lf 3162383))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 139650191573046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 1130537662458789992) (lf 59928551661581) (lf 59928551661581)) (lf 16980484269)) (node (node (lf 9597722763) (lf 963849490866397200) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 864790095776448564) (lf 64325255864357) (lf 64325255864357)) (node (lf 12617996333166656897046) (lf 9076861011850404134926) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 69826975260759)) (node (node (lf 79724123619464) (lf 963875879145463872) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564861) (lf 9371900862525073948744) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 1153055659521900632) (lf 8523620447) (lf 8523620447)) (lf 9445872513899808129212)) (node (node (lf 123158188507280) (lf 9371864802941729341456) (lf 123158188507280) (lf 123158188507280)) (node (lf 46734412128261) (lf 137998776270870) (lf 46734412128261) (lf 46734412128261)) (lf 15906676901) (lf 3490079))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 123158993305676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097415308) (lf 7969624018563054534664) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16040911023)) (node (node (lf 11611021453) (lf 12215148598) (lf 11611021453) (lf 11611021453)) (node (lf 9002857885867424759956) (lf 954873083440300104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 1153040261929697302) (lf 48934106603593) (lf 48934106603593)) (lf 16577781943)) (node (node (lf 117110136283283) (lf 1008923970718318659) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107757) (lf 1130522262853320712) (lf 8389107757) (lf 8389107757)) (lf 12986944728738600517712) (lf 2105599)) (node (node (lf 99517145063557) (lf 11678318638) (lf 99517145063557) (lf 99517145063557)) (node (lf 1892553) (lf 1130534359360454692) (lf 1892553) (lf 1892553)) (lf 16577847527) (lf 3178801))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 7449468943) (lf 864783498035593246) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 1153012773199069192) (lf 14295916691) (lf 14295916691)) (lf 15973843176)) (node (node (lf 9961448981879765196806) (lf 16912769148) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 101717107957927) (lf 9297969755648862617644) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 9076861023945032040484) (lf 761931) (lf 761931)) (lf 17248985273)) (node (node (lf 118208171532423) (lf 117657408552976) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309039) (lf 1130534357749841932) (lf 4228309039) (lf 4228309039)) (lf 843843) (lf 3285391)) (node (node (lf 10847144912192639614982) (lf 112161729380396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852041) (lf 1130522266074546232) (lf 48933703852041) (lf 48933703852041)) (lf 1908965) (lf 3408193)))) (node (node (node (node (lf 286731) (lf 3342673) (lf 286731) (lf 286731)) (node (lf 128105521160357) (lf 116560312827956) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 138004682096720) (lf 15772262603) (lf 15772262603)) (lf 13429788191944845590604)) (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (node (lf 92487031301390908245950482) (lf 1008900885806055468) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330671253) (lf 972854491232206860) (lf 121510330671253) (lf 121510330671253)) (lf 16980549875)) (node (node (lf 1140973577) (lf 918828892922937388) (lf 1140973577) (lf 1140973577)) (node (lf 12416639157) (lf 7527172400960118521908) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 1153049061109858372) (lf 8389369933) (lf 8389369933)) (lf 2056427)) (node (node (lf 86441664369572064459407374) (lf 9371729694952907980816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702584) (lf 1130511268542185492) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852630117) (lf 3457297))) (node (node (node (lf 1409359877) (lf 3539291) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 117660629778496) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1130537662727225452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298226494919463764140)) (node (node (lf 1155085) (lf 10603749406) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 1135006073419169844) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967054551) (lf 8560172037099036901396) (lf 14967054551) (lf 14967054551)) (lf 69826975031351)) (node (node (lf 5570224147) (lf 954873077803057219) (lf 5570224147) (lf 5570224147)) (node (lf 1564851) (lf 16844980251) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 1153056760375722092) (lf 8523603999) (lf 8523603999)) (lf 69826975227967)) (node (node (lf 417827) (lf 95668115193886) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 1130534358420930582) (lf 117111747322053) (lf 117111747322053)) (lf 9003074085041038983332) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3228009) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 123159530176596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1826959) (lf 1152999579059339272) (lf 1826959) (lf 1826959)) (lf 17114718443)) (node (node (lf 13758472325) (lf 12885450816) (lf 13758472325) (lf 13758472325)) (node (lf 1499191) (lf 954875282463555660) (lf 1499191) (lf 1499191)) (node (lf 1549287205854937160) (lf 828752496758816804) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 17249001717)) (node (node (lf 954862087049461892) (lf 1144037459110920259) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980123837) (lf 1130537656016338952) (lf 16980123837) (lf 16980123837)) (lf 1585320401457315920) (lf 17249067201)) (node (node (lf 125906229502117) (lf 13423149128) (lf 125906229502117) (lf 125906229502117)) (node (lf 1892567) (lf 1130504672680280102) (lf 1892567) (lf 1892567)) (lf 16577781927) (lf 3391797))) (node (node (node (lf 1171591) (lf 3211639) (lf 1171591) (lf 1171591)) (node (lf 131403384971431) (lf 8264925058224903012382) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771796639890) (lf 1153029265873731592) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7986913395)) (node (node (lf 9731956875) (lf 92369916772382) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 9372080991117006307372) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 8781623047872106397734) (lf 1810643) (lf 1810643)) (lf 17248887001)) (node (node (lf 963857191810515078) (lf 6641539514444890226704) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341871) (lf 1130485979371716622) (lf 8523341871) (lf 8523341871)) (lf 942115) (lf 3416479)) (node (node (lf 127005338443943) (lf 138550008840236) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101460473106039078920) (lf 1130537659237564472) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1908905) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468516) (lf 139650057355316) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 1130531064315183192) (lf 1679437) (lf 1679437)) (lf 15906726093)) (node (node (lf 7379454313395251101828) (lf 3506559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12282388627) (lf 864786797241565230) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1153003977508569102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980549845)) (node (node (lf 44531361882121) (lf 1135002774548742190) (lf 44531361882121) (lf 44531361882121)) (node (lf 106115288703145) (lf 7896107283534492270646) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843421) (lf 140751984590928) (lf 1843421) (lf 1843421)) (lf 14020088513050675347548)) (node (node (lf 999903581552427150) (lf 7379562399781945344016) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17248559289) (lf 1130534358286712852) (lf 17248559289) (lf 17248559289)) (lf 7852564517) (lf 3211543))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 3020251173) (lf 112163608428616) (lf 3020251173) (lf 3020251173)) (node (lf 130306960629957) (lf 140754334613612) (lf 130306960629957) (lf 130306960629957)) (lf 1648378493627318318)) (node (node (lf 9731940491) (lf 11543273516) (lf 9731940491) (lf 9731940491)) (node (lf 101716973625493) (lf 963870387090407478) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650899) (lf 9076861015148939018260) (lf 16577650899) (lf 16577650899)) (lf 13798732086115580952630)) (node (node (lf 14161207443) (lf 1008918473160097859) (lf 14161207443) (lf 14161207443)) (node (lf 2056371) (lf 1130480481410842632) (lf 2056371) (lf 2056371)) (lf 17114587351) (lf 141304358953199)) (node (node (lf 1466531) (lf 109961766567966) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 1130494776941264932) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 138552827412566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 7231799291609604079624) (lf 44535388905489) (lf 44535388905489)) (lf 16040911023)) (node (node (lf 17043571204107) (lf 13690830915) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424767508519) (lf 1144030864859971668) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384981) (lf 972867685371740196) (lf 14564384981) (lf 14564384981)) (lf 17249001705)) (node (node (lf 47832446984199) (lf 94567664025616) (lf 47832446984199) (lf 47832446984199)) (node (lf 1548461) (lf 1130493675819008012) (lf 1548461) (lf 1548461)) (lf 17248821465) (lf 17249050849)) (node (node (lf 8412490009117514285188) (lf 15033761888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 1130531060959739942) (lf 1646665) (lf 1646665)) (lf 197919140266084) (lf 3277113))) (node (node (node (lf 1122313) (lf 3309943) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 9298113863140357341214) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 140746615816200) (lf 48933972254741) (lf 48933972254741)) (lf 16443662547)) (node (node (lf 10671497359) (lf 94569275613228) (lf 10671497359) (lf 10671497359)) (node (lf 7010591510958326464662) (lf 7527091332868290822190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 140749837041720) (lf 1827019) (lf 1827019)) (lf 1153056760913527000)) (node (node (lf 253979) (lf 774711504548495376) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 1130511268139532302) (lf 12953575583) (lf 12953575583)) (lf 1876131) (lf 3178761)) (node (node (lf 127005875364007) (lf 105564793733166) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143177) (lf 1130522266879852612) (lf 15638143177) (lf 15638143177)) (lf 7315742795) (lf 3260741))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 90117) (lf 90117)) (node (lf 101716168335525) (lf 123156980039726) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 1130538759554515012) (lf 128107668906121) (lf 128107668906121)) (lf 9224444023324234301610)) (node (node (lf 1188989884648439812) (lf 3375485) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362461229) (lf 810742502201393196) (lf 4362461229) (lf 4362461229)) (node (lf 134704470319301) (lf 9076861008551869251592) (lf 134704470319301) (lf 134704470319301)) (lf 2007157)) (node (node (lf 96217938911367) (lf 112161460944931) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653868811560468630) (lf 9371864819434403758126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967398977738) (lf 1153055657374416952) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 1153055660596461752)) (node (node (lf 1810573) (lf 6420241635954756255760) (lf 1810573) (lf 1810573)) (node (lf 12819226783) (lf 1130534357884059662) (lf 12819226783) (lf 12819226783)) (lf 1925283) (lf 3326217))) (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 117659958689846) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 140754334449752) (lf 44535388872717) (lf 44535388872717)) (lf 15906676941)) (node (node (lf 1006739467) (lf 819744752043212816) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 1135002774884286510) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254295) (lf 972855590743834638) (lf 65426915254295) (lf 65426915254295)) (lf 139104664330421)) (node (node (lf 9731956877) (lf 918834390481076278) (lf 9731956877) (lf 9731956877)) (node (lf 516123) (lf 7822338331533634011208) (lf 516123) (lf 516123)) (node (lf 1810637) (lf 140753863868496) (lf 1810637) (lf 1810637)) (lf 141304224719085)) (node (node (lf 1581201) (lf 9298059812248247402512) (lf 1581201) (lf 1581201)) (node (lf 1613893) (lf 1130494776001740822) (lf 1613893) (lf 1613893)) (lf 15638241445) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 7315234853) (lf 139651399532616) (lf 7315234853) (lf 7315234853)) (node (lf 1062962225558880396) (lf 140754334695542) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16040943791)) (node (node (lf 9731940485) (lf 12080930868) (lf 9731940485) (lf 9731940485)) (node (lf 134702322458773) (lf 1008911880922333248) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 8560172038198548529174) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783959)) (node (node (lf 10182981059645083369476) (lf 1008922871206674499) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389140541) (lf 1130504670667014152) (lf 8389140541) (lf 8389140541)) (lf 1843297) (lf 9408965512754617893054)) (node (node (lf 99517413531813) (lf 138549069316126) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276696404100) (lf 1130522264732368932) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16577798375) (lf 3326247))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 7449468971) (lf 774711505488019486) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1153011673687425032) (lf 5839167571) (lf 5839167571)) (lf 17248919785)) (node (node (lf 9961376916589078724614) (lf 15033172003) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93696104730989123407855654) (lf 7379508371979579588652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 1107975676206120996) (lf 15101272265) (lf 15101272265)) (lf 16577667257)) (node (node (lf 118208171532435) (lf 109960827043856) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592303) (lf 1130522263121756172) (lf 4362592303) (lf 4362592303)) (lf 827427) (lf 3187075)) (node (node (lf 10846928735012479320070) (lf 100067101294636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 140754334040102) (lf 48933166948361) (lf 48933166948361)) (lf 1908967) (lf 3522875)))) (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (node (lf 128105521160359) (lf 105565196386356) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996939) (lf 138003205521488) (lf 5167996939) (lf 5167996939)) (lf 68726792429645)) (node (node (lf 110510650499207) (lf 3473789) (lf 110510650499207) (lf 110510650499207)) (node (lf 167128854790160) (lf 918828893258481708) (lf 167128854790160) (lf 167128854790160)) (node (lf 119311307415701) (lf 639588118269378572) (lf 119311307415701) (lf 119311307415701)) (lf 68727329169461)) (node (node (lf 6420178585566483398790) (lf 139649252352126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 171528109367350) (lf 9372080992216517935150) (lf 171528109367350) (lf 171528109367350)) (node (lf 8389402717) (lf 140750642348100) (lf 8389402717) (lf 8389402717)) (lf 2072827)) (node (node (lf 52228882882575) (lf 6715398548333900709904) (lf 52228882882575) (lf 52228882882575)) (node (lf 1581121) (lf 1130493676355878932) (lf 1581121) (lf 1581121)) (lf 7852597349) (lf 3211535))) (node (node (node (lf 729663413244969092) (lf 3359067) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11745468587) (lf 109964048269376) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 1130538761970434152) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906480301)) (node (node (lf 11476770955) (lf 1134996725959720976) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 900818892795478068) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 738671708118220820) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69826975260727)) (node (node (lf 1204243) (lf 1008911876090257472) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 9372081006510169096264) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 9076861061328427384936) (lf 6510338079) (lf 6510338079)) (lf 9335178535360133824700)) (node (node (lf 303139) (lf 9298113855443775946768) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 1130522263792844822) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16443547845) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 138552156323916) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958091) (lf 1152998479547695112) (lf 1958091) (lf 1958091)) (lf 2089199)) (node (node (lf 13758505101) (lf 12214362166) (lf 13758505101) (lf 13758505101)) (node (lf 9002839869819446395028) (lf 963880282695057480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 9076861016248450646038) (lf 53332287348809) (lf 53332287348809)) (lf 16577650871)) (node (node (lf 12147925125) (lf 1135024762163740739) (lf 12147925125) (lf 12147925125)) (node (lf 12953559221) (lf 1130531058946473992) (lf 12953559221) (lf 12953559221)) (lf 12986944728738600517712) (lf 17249067233)) (node (node (lf 125906229469349) (lf 12080971828) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646727) (lf 1130537657895387172) (lf 1646727) (lf 1646727)) (lf 1958119) (lf 3211569))) (node (node (node (lf 1122439) (lf 3195253) (lf 1122439) (lf 1122439)) (node (lf 61026049810471) (lf 900812295054622750) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 1153022668803866632) (lf 16309215443) (lf 16309215443)) (lf 17181819116)) (node (node (lf 9961448981879698046982) (lf 16912449603) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015777091751) (lf 9371756731943835041836) (lf 105015777091751) (lf 105015777091751)) (node (lf 778315) (lf 1153022670817132582) (lf 778315) (lf 778315)) (lf 16443580633)) (node (node (lf 118209782210711) (lf 123154966773776) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 1130537656284774412) (lf 4228309023) (lf 4228309023)) (lf 942187) (lf 3293443)) (node (node (lf 88859811120685952352403462) (lf 116559775957036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 1130531062167699512) (lf 57729796874249) (lf 57729796874249)) (lf 15638241449) (lf 3440961)))) (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 117659824472116) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 138005084799056) (lf 13758980235) (lf 13758980235)) (lf 13429788191944845590572)) (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 12282405043) (lf 1144008874627416108) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 140746884251660) (lf 134704470204565) (lf 134704470204565)) (lf 16443662549)) (node (node (lf 44531361898505) (lf 900815593925050414) (lf 44531361898505) (lf 44531361898505)) (node (lf 106115288719529) (lf 9298059832039456702516) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101305045) (lf 9076861041537218084932) (lf 15101305045) (lf 15101305045)) (lf 2072701)) (node (node (lf 10671546511) (lf 6715425569931664982032) (lf 10671546511) (lf 10671546511)) (node (lf 12953575609) (lf 137998642053140) (lf 12953575609) (lf 12953575609)) (lf 7315693637) (lf 3195157))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 123158187999296) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 1108015258624950299) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1957999)) (node (node (lf 42334217707533) (lf 1376419) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517816152213) (lf 1144013272673927220) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577667287) (lf 1153029266679037972) (lf 16577667287) (lf 16577667287)) (lf 13798732086116386390070)) (node (node (lf 10134659219) (lf 1144024264971190339) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 138003205521435) (lf 1564843) (lf 1564843)) (lf 1843423) (lf 14093884496544902398014)) (node (node (lf 1351843) (lf 98966650126366) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 1130537656955863062) (lf 125908377215173) (lf 125908377215173)) (lf 1892455) (lf 3260709))) (node (node (node (lf 13221798021) (lf 3260777) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 138552693194836) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1958031) (lf 7231790284410349322248) (lf 1958031) (lf 1958031)) (lf 16040943791)) (node (node (lf 13758734477) (lf 13423108168) (lf 13758734477) (lf 13758734477)) (node (lf 31339772796951) (lf 1135019267558703180) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549291054346977352) (lf 1153022670682914852) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 16577896681)) (node (node (lf 1237015) (lf 1144052854756982908) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 1130538755527983112) (lf 12685058221) (lf 12685058221)) (lf 1585320401323098192) (lf 2105597)) (node (node (lf 125905692565637) (lf 13691584588) (lf 125905692565637) (lf 125905692565637)) (node (lf 1761415) (lf 1130511269750145062) (lf 1761415) (lf 1761415)) (lf 1892519) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3228023) (lf 11208417415) (lf 11208417415)) (node (lf 105015105872015) (lf 9371729702649489375262) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 972852292208951304) (lf 1744981) (lf 1744981)) (lf 7852679219)) (node (node (lf 96216999387271) (lf 819744752982736926) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015642742935) (lf 8264952088618760306734) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 1153040263003439142) (lf 1810635) (lf 1810635)) (lf 17248886969)) (node (node (lf 963870386419851410) (lf 7822131135164449013776) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341855) (lf 1130493675953225742) (lf 8523341855) (lf 8523341855)) (lf 106994141370981130044981282) (lf 3449251)) (node (node (lf 100616656707719) (lf 139649520484396) (lf 100616656707719) (lf 100616656707719)) (node (lf 14564270277) (lf 1130538758749208632) (lf 14564270277) (lf 14564270277)) (lf 15638012073) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 1044928033423917192) (lf 105565330604086) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162635) (lf 1130533263338471512) (lf 59928820162635) (lf 59928820162635)) (lf 15906726061)) (node (node (lf 900812293645844612) (lf 3539327) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308953267) (lf 900815594260594734) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 738668409583337486) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980549813)) (node (node (lf 5435957261) (lf 1144009973803499566) (lf 5435957261) (lf 5435957261)) (node (lf 12953526453) (lf 7822320312737077985344) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 1108013059601662032) (lf 14832804045) (lf 14832804045)) (lf 14020088513050675347516)) (node (node (lf 1302673) (lf 7527136352371890192400) (lf 1302673) (lf 1302673)) (node (lf 1153027620231151800) (lf 1130537656821645332) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 6778560549) (lf 3277079))) (node (node (node (lf 2483200005) (lf 3473761) (lf 2483200005) (lf 2483200005)) (node (lf 7315234859) (lf 116561655005256) (lf 7315234859) (lf 7315234859)) (node (lf 121509793800333) (lf 1130537662861443182) (lf 121509793800333) (lf 121509793800333)) (lf 1648386740300103726)) (node (node (lf 95117487743115) (lf 11677319203) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 1135007172930797622) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134423) (lf 738672807629848598) (lf 14430134423) (lf 14430134423)) (lf 17114783987)) (node (node (lf 945853788350218387) (lf 1135019267223158860) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056363) (lf 1130481580922486792) (lf 2056363) (lf 2056363)) (lf 14967038111) (lf 9445881521099734106334)) (node (node (lf 1351717) (lf 112160789856286) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1130504672546062372) (lf 125908377182341) (lf 125908377182341)) (lf 7986864231) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763625100) (lf 139652339056726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395921) (lf 675614716265152520) (lf 53331750395921) (lf 53331750395921)) (lf 17114718383)) (node (node (lf 25840603766799) (lf 14228414548) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508503) (lf 1144031964371599446) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272279) (lf 1044925280483409956) (lf 15101272279) (lf 15101272279)) (lf 17249001689)) (node (node (lf 10256632915856606773254) (lf 95667175669776) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980091053) (lf 1130494775330652172) (lf 16980091053) (lf 16980091053)) (lf 1153045214564942040) (lf 17249050817)) (node (node (lf 8412526037914533249156) (lf 16912810108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852101) (lf 1130533259983028262) (lf 48933703852101) (lf 48933703852101)) (lf 1621353597059760200) (lf 3309881))) (node (node (node (lf 40133315338247) (lf 3342711) (lf 40133315338247) (lf 40133315338247)) (node (lf 1071961176664260774) (lf 9298122870339612098590) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610133) (lf 1153040260990173192) (lf 64327403610133) (lf 64327403610133)) (lf 16443662515)) (node (node (lf 11745239183) (lf 95668787241006) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 8264961095818015064110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 1153040264211398712) (lf 2056415) (lf 2056415)) (lf 1153056760913526968)) (node (node (lf 1220749) (lf 864783497096069136) (lf 1220749) (lf 1220749)) (node (lf 17114341567) (lf 137998239399950) (lf 17114341567) (lf 17114341567)) (lf 1925351) (lf 3211529)) (node (node (lf 8486322024707362447522) (lf 109962840309806) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14564270217) (lf 1130531062973005892) (lf 14564270217) (lf 14564270217)) (lf 7449960523) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 92919941079177) (lf 138550143057966) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296242312) (lf 140750642249755) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1941613)) (node (node (lf 1188989885118226438) (lf 3391869) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3154485265) (lf 819749701456150572) (lf 3154485265) (lf 3154485265)) (node (lf 117112149942421) (lf 1153051256106614792) (lf 117112149942421) (lf 117112149942421)) (lf 68727329415253)) (node (node (lf 10671480967) (lf 117659019796566) (lf 10671480967) (lf 10671480967)) (node (lf 1515577) (lf 8265105211006091182126) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 972885277557784644) (lf 1810525) (lf 1810525)) (lf 2056315)) (node (node (lf 12684796045) (lf 7379472327789397770256) (lf 12684796045) (lf 12684796045)) (node (lf 17114325167) (lf 1130537656418992142) (lf 17114325167) (lf 17114325167)) (lf 1089999768121016482) (lf 3195149))) (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 3154468875) (lf 123157516910646) (lf 3154468875) (lf 3154468875)) (node (lf 59928820162573) (lf 1130533264412213352) (lf 59928820162573) (lf 59928820162573)) (lf 15906676909)) (node (node (lf 2885804043) (lf 918823943845543952) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 1144009974139043886) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 140747018469390) (lf 65426781003799) (lf 65426781003799)) (lf 9298262528114529304756)) (node (node (lf 9731956873) (lf 1008906383028650038) (lf 9731956873) (lf 9731956873)) (node (lf 1007679) (lf 9371864833728054919240) (lf 1007679) (lf 1007679)) (node (lf 2072797) (lf 9076861052532334362712) (lf 2072797) (lf 2072797)) (lf 9445872513900345131196)) (node (node (lf 1843345) (lf 9371846788543219826704) (lf 1843345) (lf 1843345)) (node (lf 46734412161093) (lf 1130504671606538262) (lf 46734412161093) (lf 46734412161093)) (lf 16443613413) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 7315234829) (lf 116561923440716) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472097464460) (lf 5239505895649074839560) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17114718439)) (node (node (lf 95117487743109) (lf 12080144436) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936804533563976614036) (lf 1144019869743693888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1044917583902015510) (lf 1777753) (lf 1777753)) (lf 17114783927)) (node (node (lf 12147925139) (lf 1135023662652096579) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 1130511267736879112) (lf 4094074925) (lf 4094074925)) (lf 53332690018385) (lf 17249067261)) (node (node (lf 95119098552453) (lf 139648580960286) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276964839556) (lf 1130531060825522212) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1908967) (lf 3326251))) (node (node (node (lf 9597689991) (lf 3309935) (lf 9597689991) (lf 9597689991)) (node (lf 3154436111) (lf 783718704742776862) (lf 3154436111) (lf 3154436111)) (node (lf 14430150867) (lf 7231871349203642138632) (lf 14430150867) (lf 14430150867)) (lf 140753462198504)) (node (node (lf 9961448974183116652550) (lf 15033720928) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855638) (lf 7527082324569524437036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905638600) (lf 140748494864420) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 17248985321)) (node (node (lf 118209782145171) (lf 112159850332176) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 1130531059214909452) (lf 4362592287) (lf 4362592287)) (lf 876647) (lf 3195139)) (node (node (lf 10847144912193109418018) (lf 105564659515436) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259970569) (lf 1130511270958104632) (lf 57729259970569) (lf 57729259970569)) (lf 15638257865) (lf 3350935)))) (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328511995280900106) (lf 138004279394384) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 68726792429613)) (node (node (lf 92918464454789) (lf 3506557) (lf 92918464454789) (lf 92918464454789)) (node (lf 167130062766096) (lf 954857690277511212) (lf 167130062766096) (lf 167130062766096)) (node (lf 134704738771093) (lf 738667310071709708) (lf 134704738771093) (lf 134704738771093)) (lf 13724936101522781798484)) (node (node (lf 1187857) (lf 810742501865848876) (lf 1187857) (lf 1187857)) (node (lf 106115288719541) (lf 7379517383576880857140) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 1153040265016705092) (lf 6241820749) (lf 6241820749)) (lf 2089211)) (node (node (lf 10551960982613777399830) (lf 7527055287578597376016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592313) (lf 1130494775867523092) (lf 4362592313) (lf 4362592313)) (lf 7047258181) (lf 3244303))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 112163071557696) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 140754334580840) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127590573)) (node (node (lf 11476787339) (lf 10603487262) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 954862088324022324) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384979) (lf 1153022669609173012) (lf 14564384979) (lf 14564384979)) (lf 69826975162455)) (node (node (lf 1543675923) (lf 1135012667535679552) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 9298113888429124780108) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 9076870070726705397868) (lf 8523604055) (lf 8523604055)) (lf 2089087)) (node (node (lf 319523) (lf 11275583518) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 1130531059885998102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547813) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 139651667968076) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663119) (lf 639585919246123016) (lf 1663119) (lf 1663119)) (lf 17114718383)) (node (node (lf 112711552868493) (lf 12885426211) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857884217955877012) (lf 1135017068535447624) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 1153055655092715542) (lf 53332287332425) (lf 53332287332425)) (lf 140204310192311)) (node (node (lf 14295408773) (lf 1144031961552699459) (lf 14295408773) (lf 14295408773)) (node (lf 12953559213) (lf 1130533257969762312) (lf 12953559213) (lf 12953559213)) (lf 1585320401457348696) (lf 17249067201)) (node (node (lf 125905424130181) (lf 12215189558) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503909065) (lf 1130538757407031332) (lf 15503909065) (lf 15503909065)) (lf 16040911015) (lf 3244337))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 1134999475678314526) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 9002893888271801679880) (lf 14430134419) (lf 14430134419)) (lf 17181819112)) (node (node (lf 87420906365067) (lf 17046986878) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107859607) (lf 7896071249239915102252) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 882796791798988838) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16443580601)) (node (node (lf 118209782145159) (lf 138548129792016) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341879) (lf 1130538755796418572) (lf 8523341879) (lf 8523341879)) (lf 876611) (lf 3326211)) (node (node (lf 100617059377319) (lf 117659287601196) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 1130533261190987832) (lf 57730333745161) (lf 57730333745161)) (lf 15638241449) (lf 3506497)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 128105521160329) (lf 123157382692916) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925323) (lf 138005219033168) (lf 1925323) (lf 1925323)) (lf 13429720636300764741676)) (node (node (lf 756683911430455428) (lf 3408255) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12148170899) (lf 810743601713020974) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 1153040261258608652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443662517)) (node (node (lf 5435957263) (lf 918829992434565166) (lf 5435957263) (lf 5435957263)) (node (lf 12953526455) (lf 9371846808334429126708) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 1153055658179723332) (lf 15101305037) (lf 15101305037)) (lf 68727329366109)) (node (node (lf 12819095703) (lf 7084360451406527102992) (lf 12819095703) (lf 12819095703)) (node (lf 12953559225) (lf 1130531059751780372) (lf 12953559225) (lf 12953559225)) (lf 7315693605) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 138551351017536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 1108015258960576620) (lf 130305886871749) (lf 130305886871749)) (lf 69826438324271)) (node (node (lf 81000834017446539126980612) (lf 1376323) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322573477) (lf 864791195288076342) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384919) (lf 1044916484390387732) (lf 14564384919) (lf 14564384919)) (lf 13798732086116386258998)) (node (node (lf 14161191059) (lf 954875276826345539) (lf 14161191059) (lf 14161191059)) (node (lf 2056383) (lf 138004279394331) (lf 2056383) (lf 2056383)) (lf 17114603743) (lf 14093884496544365527102)) (node (node (lf 1368227) (lf 100066161770526) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 1130538756467507222) (lf 117111478853765) (lf 117111478853765)) (lf 7449944167) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 139652204838996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783528078) (lf 666607517010395144) (lf 130856783528078) (lf 130856783528078)) (lf 17114718439)) (node (node (lf 7527046280383705464964) (lf 13422362691) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638441930775) (lf 963886879764824148) (lf 34638441930775) (lf 34638441930775)) (node (lf 1549291054346960968) (lf 882795692287361060) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 16577896665)) (node (node (lf 47830836371475) (lf 86871082516496) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548469) (lf 140754333794312) (lf 1548469) (lf 1548469)) (lf 15101305049) (lf 17249050849)) (node (node (lf 125906229436549) (lf 14228455508) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503908999) (lf 137999850012710) (lf 15503908999) (lf 15503908999)) (lf 1908841) (lf 3178809))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 131404458746023) (lf 7379508364282998194206) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610195) (lf 1098953083654373384) (lf 64327403610195) (lf 64327403610195)) (lf 7986896979)) (node (node (lf 9731956871) (lf 963857187447791646) (lf 9731956871) (lf 9731956871)) (node (lf 135802505322663) (lf 7084369475098456277038) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 9076861025044543668262) (lf 2056413) (lf 2056413)) (lf 17248755897)) (node (node (lf 963870385950048390) (lf 9297870661063897497616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575607) (lf 1130494775464869902) (lf 12953575607) (lf 12953575607)) (lf 1892581) (lf 3547567)) (node (node (lf 127005875314855) (lf 98967723868206) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012101) (lf 140754334187576) (lf 15638012101) (lf 15638012101)) (lf 15638012073) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 109963377180726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551710789) (lf 1130534362850115672) (lf 59928551710789) (lf 59928551710789)) (lf 139104127639725)) (node (node (lf 900812294115631238) (lf 10939924496) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16308920467) (lf 918829992770109486) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 747675608838094862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443547861)) (node (node (lf 5435957257) (lf 819754099167117364) (lf 5435957257) (lf 5435957257)) (node (lf 12416622761) (lf 7896125303430559924288) (lf 12416622761) (lf 12416622761)) (node (lf 16980353237) (lf 140753058463824) (lf 16980353237) (lf 16980353237)) (lf 14020088513050675216444)) (node (node (lf 1581215) (lf 7822284257551779889168) (lf 1581215) (lf 1581215)) (node (lf 565315) (lf 1130538756333289492) (lf 565315) (lf 565315)) (lf 15906709733) (lf 3293463))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 117661166649416) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 140754334629998) (lf 130305886822541) (lf 130305886822541)) (lf 1648386740300070958)) (node (node (lf 112709673787531) (lf 11678277678) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025301) (lf 1144014372185554998) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577716439) (lf 1153011674626949142) (lf 16577716439) (lf 16577716439)) (lf 16577880279)) (node (node (lf 1220629) (lf 1144026466477916236) (lf 1220629) (lf 1220629)) (node (lf 1126004373065187498) (lf 1130485978969063432) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 2089183) (lf 9445881521099734106302)) (node (node (lf 10773132750418740527108) (lf 116558836432926) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964864197) (lf 1130511269615927332) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7449927719) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 8559964864919107715080) (lf 53331750363153) (lf 53331750363153)) (lf 16040960233)) (node (node (lf 25840603750411) (lf 14227767363) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633258007) (lf 7379481350381815316524) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384969) (lf 1062939679261327396) (lf 14564384969) (lf 14564384969)) (lf 17249001657)) (node (node (lf 10256777044238822162438) (lf 98965710602256) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2072765) (lf 1130504670935449612) (lf 2072765) (lf 2072765)) (lf 843877) (lf 2105569)) (node (node (lf 8412526040113556504708) (lf 17047027838) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 1130534359494672422) (lf 57729796874309) (lf 57729796874309)) (lf 1621353597059760200) (lf 3359035))) (node (node (node (lf 1188959098322862084) (lf 3449251) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1071952929991475342) (lf 9371909846634584522782) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 9003056017858387312648) (lf 64327135043605) (lf 64327135043605)) (lf 16577880275)) (node (node (lf 96217938911371) (lf 98967322124340) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925142) (lf 9371765740242601426990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 9076861034940148318264) (lf 1728715) (lf 1728715)) (lf 1153056760913395896)) (node (node (lf 1548437) (lf 900812294115098640) (lf 1548437) (lf 1548437)) (node (lf 12819292335) (lf 1130522263255973902) (lf 12819292335) (lf 12819292335)) (lf 1990887) (lf 3227913)) (node (node (lf 8486285992611741450374) (lf 112161863598126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012041) (lf 1130533261996294212) (lf 15638012041) (lf 15638012041)) (lf 16040960235) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 286725) (lf 286725)) (node (lf 128104447402149) (lf 139649654702126) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 140750642700356) (lf 1663051) (lf 1663051)) (lf 68726792478797)) (node (node (lf 1188989885118226436) (lf 3416479) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 4362461201) (lf 864785697729937452) (lf 4362461201) (lf 4362461201)) (node (lf 121510599237829) (lf 1153052355618258952) (lf 121510599237829) (lf 121510599237829)) (lf 68727329415221)) (node (node (lf 11745222791) (lf 123156577935456) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 9298122879135705120814) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 1098986069003206724) (lf 6510321749) (lf 6510321749)) (lf 1024123)) (node (node (lf 120958896734348) (lf 7527046280379342618640) (lf 120958896734348) (lf 120958896734348)) (node (lf 17114325151) (lf 1130538755930636302) (lf 17114325151) (lf 17114325151)) (lf 1876069) (lf 3244301))) (node (node (node (lf 1335435) (lf 3293529) (lf 1335435) (lf 1335435)) (node (lf 7181033515) (lf 138550679928886) (lf 7181033515) (lf 7181033515)) (node (lf 59929625468997) (lf 1130534363923857512) (lf 59929625468997) (lf 59929625468997)) (lf 16980484301)) (node (node (lf 5033287691) (lf 954842291477438480) (lf 5033287691) (lf 5033287691)) (node (lf 31339638464533) (lf 819754099502661684) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856315822162) (lf 1153040261392826382) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2023543)) (node (node (lf 9731940489) (lf 1144014371850010678) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558540946620442) (lf 9298113886230101524552) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 1153052360986968152) (lf 6510338135) (lf 6510338135)) (lf 9445872513900345000124)) (node (node (lf 1843393) (lf 9298077826646756917264) (lf 1843393) (lf 1843393)) (node (lf 55531042086981) (lf 1130511268676403222) (lf 55531042086981) (lf 55531042086981)) (lf 15906676933) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 117661435084876) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 630578719991365640) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1958119)) (node (node (lf 112709673787525) (lf 12214255651) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424759972) (lf 918844286421270600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 140747555340310) (lf 53332287348821) (lf 53332287348821)) (lf 16577781975)) (node (node (lf 14295408787) (lf 1144030862041055299) (lf 14295408787) (lf 14295408787)) (node (lf 8389107765) (lf 137997836746760) (lf 8389107765) (lf 8389107765)) (lf 53332555800657) (lf 17249067261)) (node (node (lf 125905692598437) (lf 11544100908) (lf 125905692598437) (lf 125905692598437)) (node (lf 1761481) (lf 1130533259848810532) (lf 1761481) (lf 1761481)) (lf 15638257831) (lf 3391789))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (node (lf 7449468967) (lf 819747501761806366) (lf 7449468967) (lf 7449468967)) (node (lf 16309199059) (lf 747672310303211528) (lf 16309199059) (lf 16309199059)) (lf 140753462198504)) (node (node (lf 9961448981879765196810) (lf 15033172035) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93696104730988573316399126) (lf 8264952087519248678956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778333) (lf 1153040262869221412) (lf 778333) (lf 778333)) (lf 17248985305)) (node (node (lf 100615985488007) (lf 116557896908816) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523358271) (lf 1130533258238197772) (lf 8523358271) (lf 8523358271)) (lf 942183) (lf 3219847)) (node (node (lf 10847144907794593103878) (lf 109962706092076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 138001057972280) (lf 57730333810761) (lf 57730333810761)) (lf 15638257833) (lf 3375425)))) (node (node (node (node (lf 155659) (lf 3293521) (lf 155659) (lf 155659)) (node (lf 101716168319113) (lf 112162266251316) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679563) (lf 138004547862608) (lf 1679563) (lf 1679563)) (lf 68726792233005)) (node (node (lf 110510650499205) (lf 3539325) (lf 110510650499205) (lf 110510650499205)) (node (lf 3691421747) (lf 963864889532268588) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 1153022669072302092) (lf 134705007206597) (lf 134705007206597)) (lf 13724904574675183108148)) (node (node (lf 1140973581) (lf 900814494413422636) (lf 1140973581) (lf 1140973581)) (node (lf 101717107974313) (lf 7822239241346715402292) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369941) (lf 9076843027138708570180) (lf 8389369941) (lf 8389369941)) (lf 2056435)) (node (node (lf 10551960982613777399822) (lf 9297942718657935556624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575929) (lf 1130504671472320532) (lf 4362575929) (lf 4362575929)) (lf 7047258149) (lf 3326223))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 116561118134336) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 1130534364192292972) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104127393965)) (node (node (lf 909820592747806859) (lf 10940039198) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93091568025196665124454420) (lf 1008905283852566580) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 882786896194338836) (lf 119311441748119) (lf 119311441748119)) (lf 69826975162423)) (node (node (lf 3422740499) (lf 918844286085726280) (lf 3422740499) (lf 3422740499)) (node (lf 2056381) (lf 9298122895628379537484) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 9076897092324469669996) (lf 6376054815) (lf 6376054815)) (lf 69826975227999)) (node (node (lf 352291) (lf 94568603549726) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 1130533258909286422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15369543845) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 117661971955796) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958111) (lf 7969633025762309292040) (lf 1958111) (lf 1958111)) (lf 1958063)) (node (node (lf 11610988677) (lf 12886237248) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424645268) (lf 1144024267790205000) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549291054346977364) (lf 747687703466000420) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 9372058511608756486326)) (node (node (lf 14295670933) (lf 1135030262339436640) (lf 14295670933) (lf 14295670933)) (node (lf 1581245) (lf 1130534357481406472) (lf 1581245) (lf 1581245)) (lf 1585320401457348688) (lf 17249067233)) (node (node (lf 99517413499013) (lf 12886278208) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052487) (lf 140754334023716) (lf 14430052487) (lf 14430052487)) (lf 2023655) (lf 3195187))) (node (node (node (lf 11208351879) (lf 3162487) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 1144006674933071902) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309182611) (lf 9076680864566774104072) (lf 16309182611) (lf 16309182611)) (lf 17181802728)) (node (node (lf 96216999387275) (lf 17046683715) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802102669479) (lf 7527172396562072010796) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 140748629082150) (lf 1827037) (lf 1827037)) (lf 16443449529)) (node (node (lf 819742003734659206) (lf 139647641436176) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228243487) (lf 140754333827084) (lf 4228243487) (lf 4228243487)) (lf 942147) (lf 3350935)) (node (node (lf 96218610196615) (lf 123156845821996) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101532535098593321028) (lf 1130534360702631992) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1908937) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828755251310133384) (lf 138550545711156) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663115) (lf 17181925456) (lf 1663115) (lf 1663115)) (lf 16980484331)) (node (node (lf 900799099506311300) (lf 3441023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16308936883) (lf 819750800967778350) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 9076861010750892507148) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980549861)) (node (node (lf 1140957193) (lf 963865983540813870) (lf 1140957193) (lf 1140957193)) (node (lf 12416639145) (lf 7822320307239519846454) (lf 12416639145) (lf 12416639145)) (node (lf 16980386013) (lf 1044953867785797712) (lf 16980386013) (lf 16980386013)) (lf 68727329366077)) (node (node (lf 12819095695) (lf 7822239221555506102288) (lf 12819095695) (lf 12819095695)) (node (lf 17248559293) (lf 1130533258775068692) (lf 17248559293) (lf 17248559293)) (lf 7852564549) (lf 3162391))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 139650862661696) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1130538762238869612) (lf 112713566560397) (lf 112713566560397)) (lf 69826438291503)) (node (node (lf 9887797121270128132100) (lf 11544059948) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 900819992307105846) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 1153040261795479572) (lf 135804250415255) (lf 135804250415255)) (lf 13798700558169410289718)) (node (node (lf 12013723795) (lf 963882476215304259) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 17181925403) (lf 1466539) (lf 1466539)) (lf 1827031) (lf 115457101795695841518534718)) (node (node (lf 1400995) (lf 105563719991326) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 140754333909014) (lf 125908377247941) (lf 125908377247941)) (lf 7986815079) (lf 3326245))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674252) (lf 123159664394326) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 8559955857719852957704) (lf 53331750395977) (lf 53331750395977)) (lf 140203773452463)) (node (node (lf 1171471) (lf 13691543628) (lf 1171471) (lf 1171471)) (node (lf 31339772698647) (lf 1135023665605214292) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441764553) (lf 1153029267752779812) (lf 119311441764553) (lf 119311441764553)) (lf 16577896633)) (node (node (lf 47832447049751) (lf 11275468816) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 1130484879725854732) (lf 16980091061) (lf 16980091061)) (lf 17248821469) (lf 17249050817)) (node (node (lf 6641602578041397330052) (lf 14362673238) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126458200129670) (lf 1130522264866586662) (lf 126458200129670) (lf 126458200129670)) (lf 1621353597059760200) (lf 3211577))) (node (node (node (lf 1368199) (lf 3277175) (lf 1368199) (lf 1368199)) (node (lf 131403384938639) (lf 9371810767442782191646) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 1107960283043332104) (lf 64327403610181) (lf 64327403610181)) (lf 16577896691)) (node (node (lf 96217938927759) (lf 94569274638371) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968320663) (lf 7379517380278345973806) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 1153029269094957112) (lf 1827027) (lf 1827027)) (lf 15638143161)) (node (node (lf 963870386419851398) (lf 9371657637358869921808) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575599) (lf 1130504671069667342) (lf 12953575599) (lf 12953575599)) (lf 1990885) (lf 3383707)) (node (node (lf 100617059360903) (lf 100067235512366) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490495625) (lf 138001863278660) (lf 13490495625) (lf 13490495625)) (lf 7449976939) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468488) (lf 112162400469046) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 42336231399437) (lf 1130537661385048152) (lf 42336231399437) (lf 42336231399437)) (lf 130307900154029)) (node (node (lf 900812294115631236) (lf 9664225296) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1482805) (lf 963865989043896366) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 1153022669206519822) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16443547829)) (node (node (lf 10035389073414974177288) (lf 900818892459933748) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953526441) (lf 9298122889031309770816) (lf 12953526441) (lf 12953526441)) (node (lf 1810645) (lf 1108015258624950352) (lf 1810645) (lf 1810645)) (lf 14020088513050138345532)) (node (node (lf 1843359) (lf 9298023783451228373008) (lf 1843359) (lf 1843359)) (node (lf 614467) (lf 140754333892628) (lf 614467) (lf 614467)) (lf 16443580645) (lf 3326231))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 4094009381) (lf 123158724870216) (lf 4094009381) (lf 4094009381)) (node (lf 1062970472097464516) (lf 1130538762775740532) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17114718443)) (node (node (lf 11610988683) (lf 11677491246) (lf 11610988683) (lf 11610988683)) (node (lf 103915996881045) (lf 900825489865244736) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038103) (lf 1153022669743390742) (lf 14967038103) (lf 14967038103)) (lf 16577880247)) (node (node (lf 46732801122323) (lf 1144026463994478659) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362575925) (lf 1130493675550572552) (lf 4362575925) (lf 4362575925)) (lf 1826975) (lf 9445881521099733975230)) (node (node (lf 10773348923200854310916) (lf 117658348077086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 954875284611965060) (lf 90168208523300) (lf 954875284611965060) (lf 954875284611965060)) (lf 7986798631) (lf 3260711))) (node (node (node (lf 1543626759) (lf 3211631) (lf 1543626759) (lf 1543626759)) (node (lf 3154468903) (lf 139653010145376) (lf 3154468903) (lf 3154468903)) (node (lf 1513254010118275088) (lf 1153003977105915912) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 17248936173)) (node (node (lf 25840603750407) (lf 14362632278) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424633159703) (lf 9371729710346070769708) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272277) (lf 1071946878650286116) (lf 15101272277) (lf 15101272277)) (lf 16577798361)) (node (node (lf 10256777044239291965446) (lf 100065222246416) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 1130511268005314572) (lf 1564735) (lf 1564735)) (lf 876645) (lf 2105537)) (node (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 1130537658029604902) (lf 44535120437257) (lf 44535120437257)) (lf 197919140266056) (lf 3391803))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664260750) (lf 9372080983420424912926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632900) (lf 9076842994153359736840) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577880243)) (node (node (lf 10671480971) (lf 100066833752118) (lf 10671480971) (lf 10671480971)) (node (lf 9076626847213796245654) (lf 9371810776238875213870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 1153051259327840312) (lf 2056403) (lf 2056403)) (lf 1108019664322756792)) (node (node (lf 1810581) (lf 918826692624613392) (lf 1810581) (lf 1810581)) (node (lf 12819292319) (lf 1130531059349127182) (lf 12819292319) (lf 12819292319)) (lf 1892515) (lf 3260681)) (node (node (lf 8486322021408760414342) (lf 116559910174766) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906181) (lf 1130534361507938372) (lf 128107668906181) (lf 128107668906181)) (lf 15906726059) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p28112 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b46558e9f0d6e16ec66f844b1d4305fc2814e9f8ce21bac6704e9d80a23a726e6c5c71b993a761ff83c29c2306b416b8e1101093a6e13281e69d33338c74bc6d919c93a5614f83089d27079c735ce6b0f85395e16b82ab1bce395a73ac0191ce93a4643f877901053a3e10e89d09d1b1b746724e8b8dea3392744c5890bb93a1e13381e69d0b0e742cb8477075d37ee1fb8dfa9d0714a41b38dd49d0311942614e7f8cee16ac2c24e7d88a6337a73dc479075d39e60968e7782fe32aa6fec5ab091237f2731c86f1ce2338473183d907da0f9466c8cd51ceb12246a04e6390de1e5c2db8e630d6e15842ee885510661e0402d815d000a020a739c0350105398e02d85b70942128c66c80770ba60f5c1f98e6719aa215401a8e629ce316dc338858b0d6e12842518cd900ee174c1eb83d907e6399c1fd8cd5109e2154630839d110220cc02d80350fea1e041d7808108fa045c6558e6f82f63232736c2df1cad39a65e08e691bfa0f0c1de8c61005a0134207805b191a140c08b843900fa33743c185891cd71f9442b85d89cd3161c2d58ce10bb219c4426887f10de1adc16d8ce50dea3342733c3d907e617742c68cd49ccb00cc0178c8c9cc7020c730c8330f01397e033809a8603173c03583d685ff0bfc19883009cbb010409080d49cb7017c05180169bd706ac6f54e5980d6172c25883d69caf06b47204e55808a394e035809a9ca305d40b9801d01f2025a727c1ad05b207a470185de9c9b1ef4725c8750f1939262be8e47896a0f5a722c01902e1390e0d681e71c1e020a720c5b900c607a271fc1ad025a0b5c0f4815d059f1efc431879a85970b3c19582ca9ad301dc6b44e3d8a7a192c39d4d73870a35ca0bbc343067e0d04574417382ee00840b94dc58d8a371271dc5b70b1619c42eb884d10fe21bc3594e398da2339271bc5af03b938d624285029c670dfc1c182009c630df417c4e2f826605c2716c7e510ad06fe0d58037048e06fa715c13302a138a60a782c89c4f02a408540d581520352712c133015200aa711c1b5112f1744100487d91361f8e19387f10fc50b9617288970fa721f43e94e2188ce1a0270fc84f1c3b22044354e1b836e08b40154e1985b207a270bc0230b093856028849890db218c4364e13836a17342c24e1183d2383e3f78778895f04e425784709c1b02043d7c7af1c1722043bd4e0990a21f3643a87cc9c0f176c702c1e71c071fbc426480f9066203a700c87f0f9137fe43f8778973708ac13c488997e20a9c5cd481788fe222443e88169bfb10046fdc047078537e62c2870f0cfa140a442c05107851dc64428771106e153238cc50b0e3137de1ce83ac9beb0b6455b4df3835606fa6f8c067012d1c6638387188e371c1c1a3871a8cf31c3c33c4def873a16341ee83ac9bdb1e1c3d846798cf2140a6f5c2a70b1e00ec0e04de98b1a0f842ee4de786121ee443f87d49bcb08ac056810a8d471a8c3934de38a820e1c3a04de18a360ec422046cd8e1a14e4366873e9bbf17bc33744e98692183c38f4433907a20fc3f6442f885e13a421944ab89561dcc3d247298a421ca26eec70b0e4e1ca433b85a50b09027e04f80190139376e033809c9bb301441df47678ece1d926ebc70d0d761cfc27b86809bab153c39a8dd3912220d26adc00d0002356a6e8c3850e85373e2d083bc9b9b06d4176820b03fd372e04384d11b121dfa6e4c5b50bbd371e2c781be9b8b0e0439e4dc389660f5a6e0c48f0a051da62e381fe8ec71f543ec87630ed221bc4298dbf8d6e15842ee4dbd8a0636ee28c81a89b1f00340008d8e9b730a6c19e4db78a3611126dac6a10dfd36ae0c98dab021536ce02881509b63014424981509b5f364c3eb4dad855633826d5c02502e136a63af81a89b4f04cc0ba47438e1a1d0a6d2c8630fb1368e0d980530055368623285029b3f169c21c83c49b3b146c2814d9b845609423c9c8810f25217643f885c9b332e0c2814d979b26213a6cac5af00a60f023fdc8330ff5362e0c9816f004a042a005c479001600046c54d9391021eba3dbc4a109a11dbe3b787b69b2311e46c6c00d000216342da8d8c9b1f16346c6c5dd1aaa0eba6c5c4d1104622043c981409ab713446ad83ae9b13218c412481f8a060cbc0c347a1903e1e8233dc5151ae90ad615a85ad0cf61a926bfcd7f0f41361e319827e8eef1e843bb88350a9d36160da82009b0704cc0b74d81821209fa6bfc893106935f60a68d7b828e00aa6bcc22b04fd35de28d84969aeb103c2204d738e1a14f432d87409ae306d42e982009adf1fdc3c3c8750f0d216e43a885a9adb1c2c3944d6b91021fd26b4c5d303fd359e41a881b9126206a3e3c8870f8d359669c8836903f224c44147738ee6207a6b1c9c51ac3067451b4d5f8ff620cc3da4d5d8bea10126adc7f51102208a39ec70d0e79356600680010b1a0eb46abc5dd1aab1fd4440884e9aa708ac13d4d519122220a6a7c1b703720cf26a6c22b04ad35166a283909a97070c1a982508fa3221c3e84d498526351e11583530679351669c87e89a8711c42814d418b560f0a69fc7ad0fdf21fc3dc47758eea1fba421c763108615ca69ec133005534ee23284989a73221c4424d378fce34d644987a09a6722643d4c83f0f51224644988908aa7224444987e68aa305e429583650319139e2a984e70aa1) (q (ReplayFast.packedGroup 6 0x168429b8e1519b601dc00583d90b8a0f5c29b8bc1089a140c18482ab1ced3abe7578cda9dab3b546464e1588aa13cc20783c11c2a373a009c5bb00253c0e143830a9e030aac6f348599102216274bce9719b53bfe20785029dfb3acc66d4de785b2379c70c4efb808e026a77cc0e51def21fc3c4486190ea218277ace0105153bce021809a8f3716843cd4eeb832605c23c6c26503ce1ef443a878d1dde03940518eea9de3049404b4eef821e3bae7618c8c9d3b011c04b487183fa1f7607d809e8f37122c74e477f91261f7419340138bee1adc438887b11021f94422879f0ae6004c0ae41eb8f36218c3bf415f87b2026a005ccdb0016015c03b807500d601c46678cbb18c2326c0d68eeb0dee1b843768cd919c6338416f85bf094619c435b887710f6218c3f287bf0efe1e7c0f5815d02be001406d807e9dd701dc0388c9b00d6318403a80571dd53bb62f685849dd7333c6688cbb05ae06b40888265010a383c0f14e9b88f613426e0c1ad1d351da6299855a830b32ac6688ce105960aac04ec47d1559002e66d818518c2370408683fd0016085404f400b8b8a0ff41eb84a1021a33440058e4709823364671809d012e08340238043199e335465587b70b7e0e74770400b99a217141fe83d70942043465d8eeb19b2002c1068ccf012e23543db8063008e010c66a8cab0ac6157471f400b99a2043404c8769008e010c66a8cab00163b5a775ccd10b8a0ff41eb84a11b86338c7748cab013e083466780630b7e38fa774c043012d3b462fa80968ed30b4416b87689b8306146308cdb1b960ff46e0809b00863abc7684ee7836a35a26e0ccd10b8a0ff41eb85ed041a333c3db8ee71c8e130466c8ce30b7e37040218097035a049c0928c8d1936028c132806103d639340724dc18982338c25d853709422f04655896311a623547688a1d011a3b840b28cd5005637ec20b8dc09dcf08347728a1c9d7b386433886b71d7a1f0a772c6cb05fd1da666781b50ed13b8e0218094893f284424dc49b09e2127a770c479007a13444118827110220cc3fa8879075e158435b4ed7825a11e40ae84d10f3e1f944144ed19956334467082cb05562832765c041024e0252700ce010f713b0e0208ec1824e025a2b1c03d08f204b41d7815d0fe607fe43f8796830b336c0c281ff0ac61bb467085910b2e337466a8ecd1dc1158e7708cd11c8617140ff85630aba3b04667805d01061e0441987c11c3207a467187b70da60f5c67083f50b2e3352760c1ff036a3b445e080a908a2113476a8ec09d630b6c35b4eab85ae07a274fc04d1d95399620784549c3306b470c4e439dae39923dbc2d905ae3aac67141ff9b96045c6468e9719c63b0c12e8ed70f6e07fc66747b780ba16fc72141ff8b8a3b0c3db8e970222326c0da81ff04e609bc16881b5022e323476b811119363b8c65d805b01061dec3c1877911021f9443f87f510f61e5c74f8eb09dc7045c6468bc105e2060419e4ec38f6e3a5c6718cd1022e32340888c9b021a389c0c98cbb00b60b6c76b80830f0220cc3ed830b050e17bc54d47b79b96339403c8217036a179c2fa85ed022e32340888c9b01522f0437886e519b233843db844d08a2208c76a88811d863352770c11719193b7e2fb86149dbb32ac76dc12d02b93b660248d3c9c8f17147234ed78b8a2f0401680350062335465585a107ea0f041e1843b086e0f5c2428ec49c8f0fe47234ed58b4201341fa83c1078610ec0158ed388d2140a768c11119353ac605485c519b23ac466a804d07ea00ac1eb84511d9f11b42614ecd8b3a01341fa8ecb887a0f02705c117191a00c47054ec98972140a763c19302e53b1629b85029d871fd4758c035073a045c64683af08f2382e0bd8caa9b87170c1fc8dc2830b336c0c28eb11c163372760cce519aa1b942cb8ce09d7f1aec2c24eb18b223ac275ec7e510f53aee44088450ae53ae60da81fe9d6f21fc4374eb580060392759c6f119c9061666d8e0b03091ede1eb88850f6d3ac66708eaf8dca3392442c47311093ab666f845319353aa60d6805d1c3316fc70c4085810a00040434ea385de07fa74cc39d006a0eba705c66319c9061666d8185199e382c02e8ea319b21714042877b0f02220441987f50f823a6416b82d91976338c2608ea89d3306b40f485bf1d313aae2608cba830b0614705ccd11b971bcc6724185836a33747518cd90b8a06146b485ed0bea0f5c2508dcb000200b401a808519aa1e0c1e187e508e620a42684dcb9b9611cc67286e519c2221623b847b19aa221465546b984660cf20c2cea319b206d435c8cbb05e20bcc0c28cd507ea17c44e84185806a061404383ad9c161fd20c2cbc1073a00d41d783ad08f210a46558c8d0266012401580ab030a0cf235cc2d11d46336402d80850ef61e0c3c0877911021f94419887f0fea20a443d87db0f2e0c2c7558ce309461344269815f0a0e14ac1b28ead19c91ad635c85670d693ab65df86e519c219c435b86b50b763752755c5c50d963aa636983d719c20fd466a8ea7806a3a12751c5c507f20f5c25a84b31976338c02d80850f061e043bc87e5106621fc43d87c10f2e3a8c6678ea5835a16fc16f81e89d4717141fc83d70966338c25a8cbb036a3a7c16882db1ad2082c6684e9f8b8a0fe41eb84b51976016c2598ce3095a12c42508bc102ba) (ReplayFast.packedGroup 6 0x6046308185010e37fc65d84bb098212fc0058ce30b6e0fb45e081830fca1e0c042810d0222326c0c98ce5089a0e646de41838016215c329418198c2061404384a100160fb42ea8bbf19a208840c08cbb0982338c0f58ee7199e01743db8e190f861f940c141eb8016128466881811976130467185b707da13142ea8bbf05a205ac3b1830b0e020e2c0c187e50f060214086875d0351060e2db87631052215c43d84d109a6372428386b48303002c1f6805b0302333c0d685b90f6e38440f487b91c163a420c0c4a100160fb40da8d6905a206046558dad05a2002c25083ed177e1e0c3c087e5106620a442b887b0fb613442698dc90a0e1ad43658ce28303016c73481eb1db5021e0058c61030a0fb40c080871e0e060c65d8cdb199e16e443587c30f721f9443f88570ef239a465581331bd2177466a858b19c20af46d84cdb836a3c120c1cf0700160fb40c18cda90d7002c2dc81ad03ce3bf44354183836a35a41778ce30946275a043c181001631840c283ed0baa086c03b8dff19760bb473387e50f06369c65580310306021a734c0310105399e733800a9bff002c1f68dff195636b43c187e51ccf215c7468ce30b6e194e2ee858b0ca537fe02d800b07da00c404187830fca20a47468ce309463a6c329cce10dd233920c0c00b18c206141f684c50baa33441108e69080a06040288653197601d40998dff00ba01646678c9b036a174c0fe8e63820200aa6ffc13300ea002c6ff8ce30b6e398c7278cce9cc701440da85d303fa00ac12e80a1020236b464d877902223be26ffcf0919b7333c66d800b0f061e043f2883310ae1f046e48efd1d59194e028800b07da399c66781b51ad2194c1688ce31b5a37fc7314e6780b6002c1f685b91cce3842329c5cf001606d403b81fd1b5a1e0c3f288570ca615742f04dad9cce0212329c00b1b92177466f858b0ca639fc6704181801617540c28c6104420fb45e08cab1b5a01d473a805d00b2333c64d81b51ad2174c0fe827704de0bcc1788cdf067a372442a88330f02021408b8181191939d603a80310016020c3c187810fca20cc42b87c11b92337c2e5845319363bf466781b51cdf193c0fe4dad98c232ac018800b0baa06142628e69080a334411083ed1976016c45989d70106128c3c1878119c61f9441988570f821f6c6e48f0b19be114c64d81111b5a333c2dc8e109b5b173c6b481fd05a2194c1848e7f1b5939a60c28c610016175411083ed13a138e671c8ce0830b336474581849caf174c2e58ccf19be38b60d68e86830b33647378c610016061425084dd096212cc25a84ad09b2338c65d85b713a20f947348cd4830b33647378c611c5a32ac72b84e107e6335476481849caf334473a8e571e0301d41eb4e75801617542e785d30b96338c667805d1e023c3a72bc03119a2002c2ea8cbb00b63c341f28cd51cea0f5c2e985cb199e395c787cce10dce19b2786c00b01061e0c3c087e51066215c3e08dc91e16337c759c5cb07ad38b666c8e6f18c222cc7868e2d00ae017402d8059199e32ec64d85d303fa04247174e2d87e6335401a83d9010638b47594f0d80162f044e883e519aa122c0288dd9078613942bb85750a2a0f5c010840f0a66350a785c00b00ee01c46678efd193539d600580771cea333c72b8ce09e0f017478381b5199d060e03a8bc10222045c64d8c8d032605c409c844d08a2060c2814e2d8f061f9442b8e2c9e1306d417b8d689e0f017402d8ccf19763c161768d689dfb16e46e04edd8b1a3b562da85da9d931b9c6724ebd822e0202759cce30db63392751c5d11d4539be00585d51d160882733c1171cdd38b600585b71ccd374671687829b97196c6e84cdb8106382c042400b99b6372c0054eaf897a3b2274bc7c30ae61f944254e4780ea391a741c7b910fe390e3bc807c910b1144281484580ea13041eb449f822201f2100c6390ae6217c4408844801708046678e9719c616fc6688cdb0b8a002c1ec849f00d60f5c3db84a1035a33943728ce10ce21adc43b88630f7e221271fc51b093138566708cd119560b2c24d82ab161d22160f481e500c221ae1338eac893f08046678cd100160f6466d8c6100ba21ac00c807519760b5c74b8ce30b7e3acc66c84a307c6127c71f8cd519c232ac2d08493078521ae6308201199e334466d85c500160f645e083d709421edc29b8eaf19c2127c6718dc309721b2c66c83e319aa16843468cab05960aac504468d80a20f0c1e084911dfd127e02e85bf1d7908066688cdb00160f6403b8efd040208347578ce1099e32ac16582ab1df6338466c8cd508ee127a267c0771de5080677e8cd919b6171400583d900ee0f5c25081b519a22efc6308e4307c633542d08eaf19c2221474b8ce30ce2385431984530896326c02c811100fa1dec3c187810ef222043f2883310fe21ac414887b0fb61e242678e8301ca097410082d10d6e1ad42ae850b0d193a0e00583d919b6171403b83d70a6e06d45e080a101463b5235ac6b51d060c2a73bc5291ba9385666d8cd11dfa31847578e971c2a0b442f88ee69c2b338c66f85bb19c219c466d8cd900160f8c66a85a100ee17141ec83d709421adc43d87e50f3e385423284bb078632ec028805b1db938566718cdf0b76336c2e2800b07b201dc1eb84a119c219c435b886f10fe1f5466c83e319aa))) (q (q (ReplayFast.packedGroup 6 0x1418585d3010e01a40ac83d7001605f4668805f19360b4416d8d7119c603ec2598cd9012e023c02383e119a905660ac800b02fa33440438cbb000a0fec66c83f719aa0f6402f8c9b17821144226845319be36446c68dc9195611cc429804310c61f64184829f02a205fc3294159801632ec002808707ee33542c6817d19a20fec66c83d905b605646718d5b08ee38e2002c17d19a2021c18580691976002c00285d307b20f5c250827519b2399c7488ce30b6e0b6c1378cd51bfa338433885050d6d09be005817d19a2021c13a8cd91d22338c65d82db0b6e399c18585d300d200141ec83d709420e7425c804304de326c7618c8d0072141435b85710abe0bd40ae455f8616174c043806907ae12b429b81b519762f040958e790056105c281450590ee218c42985d884df0c2c043817d000a0f64034827519b2002c6688e9119c632ec16d85b70ba60f5c2568e670a6e12845e0844d0a0639e413744b9801605f4668808704ea33647488ce319760b6c2db830b0ba601a400283d907ae1284655812d02ba1e7c3f2887b0d6e19c474d42758616174c043806902fa00141ec83d70a6e002c2ea8bc1098a0f8466a80470316025c13a8483024e1bfc12dcc8d0a6e2f0425c868d0b4e337412282550d96278a12ac255065a096a241cce119a2002c2ea8cab05960aac50486cb0dfd09d613a830b010e01a40be800507b2002c1f08cd51782174c1eb8537031633846688cbb0baa0b4416d8d7119c612e42418cab0d1a169c0c04483898a04f423d82ab0596284424c864f05d313cc22a42758616021c034817d000a0f6400583e119aa011c5e085d307ae14dc0c58ce10b16025c25081b51976114c07d80f119be35c401585b505a204ac137c5050bb1062e02385ab1bf60f0424784831dfd0606327866882fb021c1858069036a32ec00588150412338c2db817d19b206042e98d6907f607f41688ef30136027c1eb825d0fba32ac0168047008204342508c9b025a335464680a3073a03943c5878f11021f943b2887b0316396a0c0c08702fa3364185820900d206d465d805f1936174c1fd887082fb32ec0c0805f19360c2c0438209036a01a42e981fd178235a417482eb04de0cf4168800d102a338c25187dd04ea05f46554275801616dc04383d907ee3b8466a41818616021c10481b500d2174c0fe8d6905d60ba4168881519c632ec251800b0b6e2f040c083d907ee33541ce858d1dae32ac02180950abe326c765817d191a0cf40518039046200ac2eb812b04e9157e043830b00d206d465d800b01de00ac09585d70a0b225c0ae430b9976333c2828c9b0016018c043830b07ee33542c683d90aaf16e40d682651c0d1416031808706160fdc66a800b07b216342dc8dff1cf9135627683271cf620ba167c063035a3b6c1678e408617018c00585b9035a0c2c64d845319be099c0f383978f861f9442b88670c72157c2ec430b8016021c031806b0b7206b43c641818302021c035800b1de6026c655804719aa0e742c683e10ac50bd672d87670f3106060c0808685ab086404d4275909e2134440887f0eca21bc00b818b8ae21ada002ce8b19b232ec043800b19a2001466781ad0b720b5c72087c30fca20a442b8de90bba33542c383f71bf611cc26881818942128c1808ce2800b002c6688e8b19b232ec04380050b6e128c16d876303020c243f2829f0f3e3b6c0ae8cab0256010c0a8847309a2209441388631066214c43c8dbe800b002c66885d31d16336465d808700d6338c00283d70d8612f425c86cb148635c450e825d05aa023c08680fb193633940c58cdf1b92213443f81270f1221aa138c0a301c9062e64d8cbb17822efc31982750896066428189b90a0a062c6ea8557147d023e043800b12c6025c77780470086326c66a8cab04ee36c42da8cde800b3a2c66c8ce30ba606d4043806b07ee33540028093011e35a40fe82f501f633943688ce11b7a11dc4ea827104fe08c46bd4271836a174c043806b1cdd0246327866c800b002c04383f719aa33442e9806b178233943688ce106163b9c6b88091000a16d466f873904ea09dc13883c7089e112c36781990cfe19f419e8503072e36ea002c25d1d16336423b800b036a32ec043806b1b6237a4655884f109a214c002888110fe218c3fa8789104a3a14268800302ae03ac64d8109020235ec4de430b8016163416885e1000b3a2c66c84771976213c4268853110221fc43187f50f2e1f644128e8506161354002838b0a863a340ad4781807a1e02745ce8b0016021c7488ce30b6e399c65d8cd11b5a333c0438e9119c60b6c00585b71cce1774738c84d10fe21bc7388e9b9d923382748c3fb09660c02746c18903513a1e2d38e9e9a930df46a44e7b907e1f8271ac1331c6939d614f81509ccf021c005858b0b1a33846fe8cd4902b01a410488149c6b0bdc0ba4e05835a37241338e049c230e640d44e0b881e11126ffc1ad04ce381a200c0470802397a6deccd11956338416582ab139536c601e8de91aaa1e026d6ce1918c3380c2ee489783fe2132435c0e50146323240ac1b51d451f6e23f88370f6f221c40a4781873a163473d46b58cf2140c09c84708ca704d428144d3892238d20c0c5b703010ebe1ce83ae83d706b40f44185835a16e4755418380e606d417b88968303215c43d8dbe810f) (ReplayFast.packedGroup 6 0xe6a44bc54d0ca620da449c2330b09221e13f8337046200ac09d84bb89ee13f422a40e9897621d2073c0e90012039a440c42312c921fe430887b84d218e243bc493078921d629f81988c031804055c0ab046921c63ec84230fc921be2c980a300720914435c0b51ade37da434c49502a1218e2108dee90af103c21f484b80ce0252424c0630309211e26389d6908b16342ed884d0fde1f7a41fc17b015d20f616d84a3144520ce6b58831909e177a417c58d02b120b62078de09057193c33548298b1617723ecc0390fb1209e2cb83ae904b122c1e148238a7e0dfc0cc480d808e16841e0479f84ca1e7a404c7ef03c5201e14a813a8bc311f459145df8bc215742ef480589263502401c06b0f2920062a081988fff104c05747f58abe1f023f8c4231bed1f963fb86cd08bd1f866aa87dc8fbf018477e47dd8b1a176a3ecc4231bdd19de38186770e011f3e2c585e08f8b169c1e047c38bda1b7c37583010b091ee620b802a8f5719c42ec8e1f0d1d1e7e0728e4d03cd1e762e681fc8f2f174c1eb47958b8a0f5a3c8c06d1ca11e3e2dc8e4e8f1b16e46ff478b8b7238123c4c5b91b590ffe1ff8efa8f0b01746f3478380da362a3c0c06d1b551db602e8dc08ed706ac6e344e98e0e13a2351c70b0d45063e0bc818e8e431c1c39041bd835606f20e0c1ab03810eae1ce83aa832305e40c8418d82f206320f1c1ad03c5079e0d681e683cb06b40f247378e121cda399c7090e651c76383871c8e3f1c1c38f47358e121cd23b3c3e10f011d963f887aa8ec720fc41e42298fca08a2282c7e50a091d863f2878e8e831f943c14571906615c22afc8330abd1cfe41988268e7720cc3ce473990d22022395c8690ffd1ca643487908ca7221c3294563910e158a393c887100d19f6449867c8e4b218c43b440d90ea1032366c87510190a4644082908d6b22043c2460390fe180a00bc87f002d15ce42585728d0321242b9467f908e15ca276c83109d919f641584ec8ca720b4276440d90061032301c801081915c6402840c864f1f8419345638fbe0c9a148c7cf052108a63e28228802f1d8400b455f8ed6005a282c76d002d12fe03a8e48897706d471944b9836638da241c70f1c4106fe2ca81be872f1c3471e430b8e161ca2180c70f0d0108d60db823485eb1c3439d42d58e1a1cfa13ac70d0e8107f60da81fc83f706d40fd41dd836607720edc1b303b507660d981d884df1c44301425b8e161c9a0f4c70b0e49075e0d981d683171c2c39541838a7a372a0a0c5cf108904e60398dcc81c70e04366408f8e1a378a043c0771ae1002e19b833305f50016005808f000a038c2e9884519c616dc043806707ae12d466c84bf097606d45e0813919aa0f846d88cab008604cc01584171d4104e604780050ba62114043806707ae12fc25a80eb001617545e0818b0dfd038e0058ccf0b72023c0028087178204e425a84bb097e33640c18cd101c6326c226850303d233541f089d11b620c746558043026605020f4c453178211342818087011e002c2ea80470cd2169c21c83c081c7023c03080e3001616e40d682651d25060e00284b519b2002c66785b9010e019c2ea830505aa011c0218cd5195605f61f08db08273002c66785b9035a023c043800500ce0f5c2e58cdf02723364733817d1ca20b441338e6b03c905f6043800500ce0f5c00585b9193601847358e568273023c043800500ce0f5c2e58cdf0aea0c04671800b199e16e40be83e119aa011c1e0840f0272326c22a806104da14fc0c18cd1072e38620c1c06702e60c5c04d4139810e001403383d70aea011c1e0840f1bf6146c2bf8bc108a2140c09c826e82fb023c043800500ce0f5c2e58cdf001616e40be8c9b00c238120bec08f010e001403383d70b96337c1808ce3001616e40d6845101c605f466882d90bba213443f87b904ce07920bec0671ca20c5c4e840e3810e002c5e0858b0b1a33840c58cd4811f021c002806700162f041ec83fb07ee336466a808f199e06d40be8043026600ac1e3841701c638bc71a853f19c616dc6c7847308ee33840bf86b48283147c0a840eb8412336a071c087000a019c0be8043011e333c0da8133005602840a0800b07ee33542c683d9078e38bc71a8175031203fc67182ed193616dc66885dd109a214c43f88630f121f640758f0301c505f604383fb19b2023c66785d30282002c1fb8cd507b232ac23c87810fea220441184d1094205f466c8cd5195611e40028087001616dc2da8ce319be20540c182f70cb6385433b86ce82fb36c4005408f87b2021c1fb8cd5001616e40a0858d000a019c5e083c7011e010c0998e2f02ea0dfc0ac80611b1e326c23980ff02a200ac1aa8d4e82b316e40d68c6103d1023e1ec800b010e0fdc66a85b907f6023c66c4141800a021c16883fb07b2019c1fb8cd519b2002c1e38175025604cc655803d08f21e043fc88630f2a0502047cdb119550016043830b1976002c002805f1936114c66f85b5011e056466c8e671d22338c73885d882b3023c65d800500be326c18585d3010e01a40ac83d70a6e05f40da8bc1098a09d466a80470316025c24180f1024200ac12d8ece84eb32ec00280870616017c64d85d302b201a41eb853708a6337c047800b098a16d40da83e1143a36c43658cab0986010c236826f812e03c4015408f9976)) (q (ReplayFast.packedGroup 6 0x174c0fe415f80d23b2a09ac15f026a01ac1fd8ec2826b21ac09a8cfd041233d42008ccb00c6085469585b9041e33a464b803704821dac3d687ef1b82075a435cd1f02be01ac435887187f6026a435cc97008e01146898ce904aa09044404403824a027a200cc9702be21ac2008d13199e0f642018d1f1a56046c4384ccf992e057c43584011a26397c0228ce904aa090468f88818846110c545486b826a33f41078215041233a46958cf50b1e090413b87ad0f621fbc3e687df1952347c08d8cd905151ece6ab8df68acf0194090809684ef00dc1208df2826b04d413b8d2a896300f415381c0871f018c16b81ea826b04d467a815f0b720fec25885d9109a1fbc3ef838f1952018c2298ccb1a5a12d413381e505a21e42258c15f0b1a162c6898dfd1a5d0e3e2dc87df03af079c66c8ca8826b057c1fd8ce5040a33a409a82a71972057c1548d2f1bfa344c0348ee904ee34ac68f83dd0bbe213c6b587d9110104d613b8d2b19ca081467481d700d2057c61b886b1a260e3c65c848b1b66376409a87970a46103c2588502871f057c672820519d209dc695886b1a2637f46978ccf0b1e06ac0348c37007637ac3d687b31b2621b442785d90ace15a42da868f1a5a11cc72c8eb308a60efc25684b51952112c665805f0a0604b400b843b071d33960eb80691de632e467282ab054e34bc67480451b6316b40ed4ce580d209dc695809b199f011c0228d1310d633a213bc15f0de234c20ebc15f04ee075c3758d2a83af057c13b8dfd1a260a7c182886b03ae33a2435c58d007e07046c9884f0bbe0f7468f4277853e01a4182815f1a5e09dc67482cb0b3221ac1068d2b199e1e5c25684b11a3e3394689803f07ba362e0e08d6f9b2e177a672c15f059630dc2458dd9081e148c2814ccf87f6057a435c15f07f63bca13bc30502be075e102804500d20fec2e98ee71cbe07f40c2c29306fa0bf20afcc3710d633a4022806b199e339413b8cf51dce057c2e981fd1a9207642d686ff199e057c13b8cf506223b9a0afc27719ea3394695815f199e01ac4358ce9008a061408681d703b608dc2ba81fd04ba33461458e090bbd09de6b783f719ca34ac0af8ccf04ee33426b7c06b199e21ac6748045013534f61a98d4c99cb333c035886b19d201141fe809a82bf333c035886b19d201140af4ccf90d633a469282131a56333c1f38d1e999f06144358ce9042634ac1028cf50bbe21343f787df199d337e034809a99ab168c0ec4ccf824a32a25e0c8550bbd21ae43581bb030a34940938c9704aa09045e08093138d2f0664b8241037609545e04c8d88ca3b125e0cd1f13ce0f9c69585a1101a37ec28d8e0a90d7344c01f859b030a04346928125024e32a468f8c9707b6090421180a310d522060938c968a8f00fc2cd8479054e15163fe876f038111e623c83ae830b34940c2802d008e011402180411a2633a465c8c9708f209046c58dac830b061469285451952019c2a38cf51be20f641fb83fd1a2634ac68f858d0b72176c3f0884f192e35ac0548cdd0ece33a465c81b31a79151e0338097036a019c1ec83f707fa344c6958d1f0bbe213c6b587670fb232e47128c968a8b06140338d2501ae37c41ec83f707fa344c695858d191a33d42ef884f1ad6364c3b38cb9026602541028cce871f028c64b41859102325c020806b030a34ac1fe8096830b34944408c97008206140358bc10b7233d42da8cd519fa17546548d1f022a19bc37f875f0eba1d4c3a4868312c225ac4b6896f071a0e3c2a285470e42354439a4cd5841202525e0c881192e34945e083d907ee344c2c685d7109e35ac3b3817b197132361ec8ce4978301ac4408cdf192d06164408c97008201940c2809484ef0f6403283f707fa344c6958cd51a3d06164408c97199634940c28ce91ade36c467a8209041a34ac0da83d90152019402083f71a2633742da8d2d191a09dc5e04db187b2061467483f707fa344c69585b919b9368e2c785da9adf220464b806519bf010404b4cd984ce33620c2c0a900ca30dc1078205042633f467a8d2b00c616e40c287ef109a37a468985af1b460fdc6fd844d08a2365428d8ed29103332c6928881195235bc0328cdf1d3a344a66fc09f00ca02c46c58db1048233a410782050426337c67e4db1812e279c022825499bf33d466f8d2a9b5b166c6f98d5f075d362e1ed8d1e9adf02c46b78d8b07ee344c68f8443084625fa6b7cd6f1b17046c68f4d6f87b2332c6b78cf51b1633f4107821519d234ac6d5c0370482163c2dc8d918ed636366c9884f0bb5362e18282d705fe257a6b7c0b1040a35ba6b8c5c70b463ae40fe81db1a920762440cd71021e22026bdc5af03b5220605883f71a26347c22188809ae3043c058806b012e01146b7cce904aa09044ac4d6992c2356e14189589a8316bc0ec4ce587ee3342671c5371cc933863cd8d1295730c1417f82d71571337e03182d7105d337601f858f0bb6213c6b58d931bee37cc20c82371cb933662298d2c99ab16e466c8cd50242025266cc04119ab1f8464b4cd19a2621146544ccf99d232ee01f83af038211cc73a48458b722112655c3d907d61e54695444980ba39a2221c44309e6112264dc62b0cd1323613b8c618b9a36123cec2770f391f863f087d8978300ac0858299049b0dfc17e40ab849a17fc0554bbf86ea) (ReplayFast.packedGroup 6 0x12c2d4824f03b1016613282d700b2383c0f14e0d8b3600fc7068df29d8b14c40c74d379a6e0e420ebc07703ad396e2588e5b05153ab607a81289d5709945404ea384ce3bd40734277807e166c75182768f3f028c030879e9d47357c6fb4ea19b26213c2ec4e9f8e8a096a74ec64f04f53a6e229827a8d6b0aa454140b58d6a02d2749c0fb02513a2e2f78794986714c46194e8380ba3a0c0734e7d86220b22161c04f05850bae24782ea9cf717f47094e798b6e177273ac1cf04a1247616c891c9ce315ec3184e6f85b22a9a734c0a3021e02d2733c453025121be214886e9cb7364c3e54e598a5638ca700c2670b7a01741458e0103cd395e25982fc9b33099c6cc4e5186ca0e42727c09304351a8e28e83570d45393630c86230b0939262d385a50929391e2858d450e3d35c63a98d709c8714ec365816b098539063a9835d0a4a38546b686911c711fae3e987ea9c0f058c0b4802a85870b0c7034e3d846209fa71cc6210c2e1612590c5270a522c8271bc5ab01520f0c71ac0d1030d13e627e84f9098538ce0c78e2d9afe153253bc5290a5629da712c3df07ba3202710cd0b18e20fac6884e1f83da09f270ac35d04b538262928d709c0f16b40ee42818d8614e416a427d85020ccc13e4e0581f6193c13f4dff8e921b0c1cb41838d86060a6f3c07107ad13a6284854909d137563a7864d1ba9378e0f6800b801609ea6eac38504e9373e1a88d6c832314c41b986b1032137360a0879705f5372e1b985310e69371e20b80ae9b7b16a40ec419182ae1cdc69981909b0f035c6c34d8d8d8a0b52595c7090e0e2caa6b8c35d1ad934c628884e89a5f1d243268dc49a5b193c07d84549a5717c41104d25827a120268fc69b04b5344e20b80f1015d33f6312861b0b0933d61b3873299d30d1c345871c986f0d6c61b40c5818a02ec0154ce58386085a670c2930591336e2d383c2999f1a9c0a982fe999707cc17c4cbb8fa61e9261bc517186d07ee2e681fa997319341c2827b00de09fa655c8910e6932a614c8469027530de3ac8c36992f070c1634c8387a2161261bc6291ad9152644687630a9130d631580cd04ad30ce1b987331a66063a443c2cd110b0cdc129486b86ee09fa42ec6b10e65209e44587390861209602887c4900b054c35382fc8f4f07b413c47298e521e9a13bc59b04ed200e2d1804503b11fc61fe8802893f00441548ce480b3016424f47c7807e00446af8e8489ab0474042413588c61352001c13508a6000a3cec8550bb51e6e23e88268efb01bc3ce463d80960762150c5af054118ee2cd8cba8ac301cc1768eb88923013c2d682c303b50a361f98824826b04d46418ca902221244146848f026a021464144b18b1e09da256c5af00a60f12248c0031a561984698448f9cc22f02243c58f0b6a363413b44798406336a175c11701090a8602983c2851b04d41508c828007000c695813519060a34150c3eb1a3d0a3669680031a56347c09a8c83023a09260428e6110aa37220ffc8551cc20212001c1351906000c08e8d1e815301444024003800604d46418c3700e2347c0ff800100b601746658cf51c8e34941f480850ef61df41508d6b1b261b3468980a919d20a340258ccf192d02a668f81351906391c69283e9036a01c43f882eb192e32e40548ed883ff34b40018d1f00e2171409a8c83186e092465c803100fa1de43be87ef03fe1f340738cf508f20f6465583e907be12846928d131c8e12b42d08ccb027204b40ae848705a20f0c6c2804d00a6097464b8ce904820a2a23ccd2d026a320c1248cb9006201f43bc87ef01ce33d43be86cd0ef6364c0018d1f00e230dc1508d13199e325c1758ce900960a32175c135190600c42cd81c109620ab467e86ed1a5d0a863be86cd0ef6364c68f8071186e16841fa8795089a117c20c8dcf1b2a10046468ce9009a123c64b8d2f0b3209da124c0031a3e01c409a8c83186e0a84124802d006600d40178ce91a26325c2d183f5078636543ca8491086e3232150c13519060fa41ef8ce11a49092668f8135190602043bd877d1ad61b34124817b192d0926124804f00a233a43f88d128493092422f428d840e35c2124c4190846344c105c5a1080104e6226888481cf16f471640039a5a04d46418ca900b209a4088828d1dee03940518c9702f632a40018cfd026a320c696828d0fde039c67a820b1dee0164088826901ca028c64b8ee705d60b442e3807703fa04e466581b503fe092465c812d00fa1dec6b5815d09421e541ec83f507f2221c6898d25009611e42cd8ce8851b000c67e8249026a320c08880591c85092609a8c83005a00cc0188ce9197208442d1800f8572076a001c13519060444696800f000600d40188d1319721e6c69282490ef202141f48d1e849304d4641811104d2016477c40e78b7a1db2008c2a91b79003e6968c35186609a409a8c83022221ac02c8dc70ef61de442e877d0f9a3bdc07380e50022003c0528d9305160a3431d8341071a14c4399889511321f1c2b187a904920a840c681c105a61584148463b8c76159431e486b826a320c0888d2d04d2016401780a310d6371e09a807d190536fe2cd8df69b7b16640e047f18b361fc26d7c29305f933966d7830899b3020470781e6999f04d464181170846117a440c0a304da0392435cef90ef110061fa83c083af)))) (q (q (q (ReplayFast.packedGroup 6 0x1a547a94ffd8a7e3992790c5f10cdd09d61bd82748ea313fc27a849684eb1d4413a44ab8a5e12aa6eec16702c2386a2e4cf21011e17246ee4fdb849e061a425ce171b090ac64258fdb0129092e1a982b104953fee1e284ad009a09427f6c353039e3f827ddc6a702a63eea7f4c0bf015d3f763198dca87273fb47ee83931fba0ccc19883531fd227627fcc46b0d7a1a547c34ff799fa09be13785849fd3070c7f44d3386e634ca7f9c29305f13f767ee8a331fe60c6618c89d88497092c19e4ff59106224442e4ff39fba28cc1a98e278ebe0e6a6f2cde51c4e095a7b0c51f1ec13ee6297837310ba055c7dc4ff185660cf27f7c353039e052c1624fed9fba28ca699c22b04f2354c06b86331a663b127f5c1f904f532ee65d82e69fd30b140bd8d4a9c47088410c80691c4531860348c609a6734cc6e54ccb82ce332a7eec38b1fb93f9e23b8cf69fcb04340d44fe3845636027eec10d1fba08ac0d48d81870636027f0c0cf04a13f7e365816b05f93f761438a029edb147c7b64fdb80ca21d27ecc64b1b893f5e2328f2c9fab034c7c74fd3870e3e863a482749a930a4c7d58d490e1e3e827e8c29502660b127e7c3430e393f3634d8fcb8ea638526c0c64f1b013f2631487531e3d3efe3198fbe9f430a4c6a4837d0e223d62789cfa11e260b2a7e3c62b04a93f1634a86fe9f87072416242758c9609d27e0c53d1cc90c2e313830a9f7f035c7324fbd9ed6226a7ddcf391f7334cc0c648059e7220140c64fb58a7e193c7da4fb78be2199a7dac1091cc93ece0dc8f829f6308ac1c2864d1e2a3de42e88d529f5f19340474fa586ce3e926c3cdcb1b0e3b127d6c711045e0cf27d5c35303a21a7c1634fa98c66035c6714f758a623dd27d3c6330cd13e96441888f1f473ccc7b54f7f81a63dfa7d0c1d10d3e0b2a13ac53d04e937163a48dc49f2304147c84f9f8be2070c10c4f9d86de063a7cdcd390e3d398e0838e629a8f0a546a34f8982063e227ccccef198e0b5c67c4e35829638d27cbc07303f93e560a2814b00553e061c082930bde1d246eb8dc50d8a3e0431f8e1305f53e4e1d884429c530d547144f9181fe00aa7c7c5231c153e3629e82d49f17295c0ab89c09f1303f40154f87852e0c027c2c2c70592013c0ec4dd7852e1a546eb426f882a09ba7c1c29500553e0634f86fa9ec7146c1d88f6309293dfe29181869efb383c1664f7b83de040c13e4f7984f63de413f48939a9e224c19e4cd5809633527bcc06f1d713dde14b833c901f203c4324f7581b6063a7b9c29705993d5e7ab82cc9ee30cf46a7822f0b0934fe02683c4846b34fc0e040ad815a08d27b7c2b106793db60a781869ae71d246b94d4586c235127b5c77507213da61ac80d304ad3d9e32686669ecb055c297818c9ec713f421f4f6186a6053c06981869eb713840a78f5a9ebf072c1104f5d9a82076402284049eb70ec424d4f598b0a1b240fc82fa9eaf0cdc12c4f558d0a3aea2ffc5ff06791b2635f86c90b093d4e3208f518c8e1612126c29304993d3e0e182209e9b14dc22a4f4b8456094a321c6430c92161273bc7091ced21de01d887680b3017402c4f498b723a22723c3431c8d1f861ee87e0908b0f74422482f87c220ba73ec6a11cf938de2d58e369e5b147c7964f478b6a3a22786c58b1cf116662cc8f0c90df043c437444987da1122775c06d1dd536b601f8dac9b8301846e0429183620a42114c1af045110361cf840c8ae30e7c2b84603873e180a79cc5311e7121761b6885c9e8b14cc7324f438a663c9278fc3571e3d1b0629e86c09d4f14547054dbf807e36fa6b8c5251ae133a62878ce88f370f8c753403d807a1e6a146c05105193cc629f8f30887316a421c480d8b5620326a0c0531a8138562928e149007084c401479780ee1e5a25cc05309713d061b98d35112214c479c818d0d4e054c2614657870a195c0f88d529e7f05340c34e7d8526053c73e4f3d8a62220c69a8891031e3cee1348dca9e730dcc3994f3783da38c242ec52d10b93cd629a838105a938de1de85231c6d3cce2988d351122063416d87329e630e0c08481989e5f14a42a64f2d829e1a8424c4f2b83e219246a94f2986a603246a484f5030d3c462f88f109e4f19343a4808e96c72d8c281482382d6208a792c5150ab512ae255818c9e4715346e9cdd30e651e9e1be87a69e4315041c382d49e3f1a6c0f4488586a622141634c9786a60c740e18885192d1b0632a86c105e93c5e78b84549e3b01442698cda8c5f18bc18546518ca2161278dc54303513c663bb818e9e2f01c47134f15870a193439e4f138d2a161275fc6c11d7d3c46064835903860c746a58221066e022404682c51dff051470d4801870e200221cc04b049e077221ac4350872140a43bc47b055a050a31dcd6b1b2618ea406c05110ed0ff63f8853707fa16846fd880d0a36119477f44018b420fd4200807707861e54787c51b081e32326d3c0671b4d3c3615681c09e1711f41568aac9e0f0ec4202415985ae0562782c69904b53c0e1e5802a9dfb16341f0878c9abf166c6af4efb80d6025a2a2c59b007e15126afc03f1abd15163cd82ad0a893be601f859b1be5357e6fb8d5f1be53bd63a080849ddf048c22a4ee18366012c0154edb8222020276cc05d0f193b5e08e8ed383fe177a767c1ff1db93b2618881729c1f) (ReplayFast.packedGroup 6 0x131c52c4a938a16141c52949a18352065c18e829305fa3f0c36890b488a3427c2f9831d0442072c0e4821f00de299c3af86690a86113422883c9216e10146cf84ad0c3239346fc8fc4931326244c8828313412a3e0298f56950b2a948468a6e94c72a145498a8f1f72298a482c5291e4523c6485890511e23ee447f4d43852a350a85cc6e9059942c631086270789350e19c82971a85427e0388543213e42c43af86f5216f1b9c85ad0b301fe06a2859c3551f660b2416381b31f2942c684f85430bde19a420285a7078a326c3af90af835204244bc50ab8a4610fa84fc3550a86052c84f875f0dea1b9c16582c9039e0cdc0d48d8112f1427e3af814b06aa38d42f78669080a12b400f83c90a8606a408489791fda33f419b8695059942760d981b50439299e0d990aa818f031c015458395ea38cc533909f14d915e62bc85830c6139c62ba8e70901f203c22f49a785724272085c50b0a12269a00dc01b0032042a55fc97d15360a1c55f4f7186a63dc2856c8fb050623e2855c1b5042d424e2f99093080a021c256830f0441221e1a98886a153169c1de4d3f8b4e34fa853c043059942961828390a12b2bd484a4a6594ca29a2851c42915dd3dbe6bf818c9c5b14ac716818c856f0adc7b750a18a4e15324bfc45d08ae25fa7abc353009a01447ab509f86c2391a4bdc50b1f9d25e64bc897aa13b365415d849aa1370d547c1cd4f1f060cf284cc7630a9d2a1e088811518e525ee54c897b150d33c6134826519e1425e3158fd495eb396483f836f06d62bd284ad08114d1424e2f9821b095a1012848cd391a61423e29583651e3116061aa8581015a3a7a846c36f1cb1422e22d8ac692f70a144bd4b2d8a1614242838b2c9c672ad45608a690a5e0dac7195089819206a2843c187005613c409d508585062722841c36f1c65420683f8a6594ca0a0c531507f8a560d947194b1f850e27224bccb1d12f2256a58ec2870512277a576cb1f15da34c458e44a78a4e129a4bcc28312f1361e4f289f9050a258234ec8911a6a08ac1be8d868d271a4c34e4db7881e03346db507d834625aa32cc1f90cb209f27f0cd510e3d3e2e7c58a248f5f020c3d78df28d2f16b4352406d8b520772012c02500d90e1e0e28fe0811f0e1c386835d1a9e023a012c0250042042a316c62d0d2e07a283dc5a50d490b960ab82e49eff0d647bf4f3f8a3e0d640678f3e8a5b0db42964f7586e23dd281fc37d207d41e636581709e0b0dd47824fbb86a23eea83bc3510a3941d629b8f40a0e704341c581a89e6f0a6479b507182d63cc274bc1ad1d2e0792837c3430e3d0b8635e82e0a0db11ac28150578d7a1b1c67e42e18d8e393212fc25f05c137e62e78df89ed318ac7b44c61843231843364721868e1c8279bc3171e6d3eee1ba90568fd70df40f683730a623cdc7dd82fa8c5f0d6c31742e3851e0d8481c87eb05c541ae1ad869104b541a60e38218804f009c011810a90fb1b0c43e5067860e40e2832c1ed06fa34ca831c1ed06fa354a7dec3671f7911be2378300a0c31b6c3738300a0bf417c08d811d18953b467688216a0bf324c08b8c78853b1c3c14e833ca03734d44488d869e0f17d42708f068a5b14b480d505d8c5619ba82dc6871d7541660d981b50431415e3ab8f05862a0e6a28ec51d1e0941463ab9050a0ab1d7c828487d89b23a0211ec23d10f9414e1bb9051863e0e6a189c37506260e6a827c5c50b09413629086271c15412e2fa821e80170df40f6831320961ea444c8f391b961a9c319800aa0970c4c1b985311d8a063406b815320931e9c19b8f369c3f193c70f504789c21c0a172c36d0d620b9442e42f185e209e2822c5a303b5410e14d90418d26120a81fcd351122201419b8d86a07b35dc27e8de0a077059c6e6503986c20e426c3c3731b0d3d961b58f6490030e0c4004d7b80a635ea81bc37707351a7634e85849b63095c129804b1b613df60bd8f7ca06b0b2402782c6a06705ec70782ca8c7b05ec31e50318a620dcc0c64f3386e63cca762c3731d8940be3278e648727103c32d845486330c641c95029821240a2816c1092057193c8134f778c66035c13e431986323dda814c64f04f9409e773827c9aef0ec46bb41d5829607541654f779eee0e4e1c989ef051228ca7decfbd0e6940962f1866ca00706dc0da827a85d313bc1744e639cc6400a811c415191940861aa8f6d029e18f280fc2c5201a076280ec1f104f9406e3588736a0330a4c34f86951eb11ae638886b889af119426b851b076212527eec8911fba1c241b581791a6a224476282dd01ae1dfc111827ea02f059c0b0802a90030424798880100e609e2801c27d1c7a07dc01542dd86da14c479c82dd03193dde1a5900306ee389a74fc70f1eed3686024804b0595200613f82790b9a3ae23a1c3570d363a7a2e4c51b1b4115061c385410e861304400408f8a4a38242e485fd011d38d629183551c69405623685029f870d540a58fc2a02706cc0dc82c69907115420a8c829fbf0dfc7ef50118d4238a2803c6a10a3e401a31ed00d0c7a0b12807c8830e3d201629883731a6a22444024d8d87023632806c2c50b5a0b22805c6830e05402603a817499970dfc6655007829e34ea193c7a9064d401616385a91f0901b6036816e9a77136469d50038726280c14289eea003146c21f4fff8d3e)) (q (ReplayFast.packedGroup 6 0x14242838ad0815b02b4074835308a2193c0a482b307661bd437384d910350ece159814908a203a42a186f506a6197c4d48fff110a07447a98ff909c90ace0a484510cbe03a437a86e70db622140e781d106a626a41e583b31ea60acc237802b1c3602fc12b43b386a626a444282c903a2431a0a4c45101d20d4c32f89a90c82198405683b302921a8421d8db5110a074429f844b0a3e37e221dc6a10cbe3f544d38ff6829311443308149015a03a41d983530cbe26a4320853f08963ffc37f88850282074443a8df9066205fc164414981d2114432f8fd5015a1144327831d0dba0c4437480e907661d4c3af83530cbe26a433086330e923f6c59689811ea60a5c7fc846f201221d41af814912fe39da1d9c3530cbe26a432086610a7e10141e5844b1ffe2a3c1d986ff110a07447a98df90e1e0a5c16484d3110e10ec12b83331c3604cc43a43b386a6197c4d48fff0dba3f5444383b309063d4a443ca8f06a612b41298eff110d13f65438ca3023a313a228c0e906a6114437386f5202614fc05685431fc613f45908625203e139440dd0c5029e206c1648331052a3dca590c45112f31bc433444fd86a61b9c37a90130de20f2422a866919fa13f414b906088a302b45908c7301d202b429f8f871e9e25e43af8e651922114256acad51592131c5654ad5899a132c56a4ad9959e133456c501f9ff20f4411749818d3e2602228cfe30a7e39942284f8786a6178c2f486d90dca198c22a89a909fa3e1c1174c73815a2c846394ff7829e221a7edca8f077d26060e885b0845f16141178ff6829305244c04c738de60c740748fe3015a25e43af853f1cca19a4854845188a231ca7aec35305723f6a4bcc53f1cca0f242f78455080a13f420a89790cd23d74789c62506a634fc25683c51a2e01447894ff39e5a34fc1e28051030d3d7631283530dd21b747c38cfd036606e40db82cd029e3fea651ca871945206e149837f20763fca0a4caa5050e2b12074cf5d0dea1bc407484d9015a206c3cb821f06aa408473e814906623dce80488749ebb206c07480ad1eba19843278f731b6a05048628875043e0cc48104f739eba193c3af901e9ebb03a40568b209ba715d41eb4b218a7e11544bcc4fd1e59206e074853f015a1a842f784e1080a0ecc0a7872308aa197c4bc82cb0366350440d821e92f314fc35084e10bde053c3918455080a0ecc18e8f5d0d420d5479682cd08ce06e47a9472389fa13cc24c40e98a7e02b4074865f08aa399420a84170e461d4c37a86e70c6215e42d482cb219621d403a8f948e4702b407487230cbe14fc22a84151cca198c4bc87530c621a7c2d486ff2196050443a4979815a03a432f8399063a0c4481389788e47197c29f8455082e1054732866307920f2c6e98723080a1b9c3a986310af216a47ca82ca8e47169c31887231641374e32f853f08aa105473286630ea61bd431885a708092c861ab90b1095a007c0288f731c712bb61ab818a9313426444c484b9ba6153a40dc66903023ffc3208e132172021a074d0b7213617c47af821f015a150c86480e909ca3fe441186690302191c320884a81d3432437386db098a42dc84d85f11ebe087c53387530ebe1374334818101d2103c1f990aa81d3191c31980ad0e922cb41e58f5301d23e1c0a9846113122c842a68835106e206c69c84a915d926264c485291e5e0d9c655ccab1069359e2a68d670951432684d90b70be208845338f5f2192087c05690d10c9e4312868d0b7219f17c433450cd8a5233d24c4c989050e0a2456f50c98a7e101433484ad089619047ff85231bf21bfa85bc75f21360d5486485e90dca19847c28297216d432e1988329058d43260c08978a18f0a5c7a950c5810e208c3cb50c380ba1e3a84dc31d0ebe426c3798668a18314242838a4489070a5c24149a9836626a285fc525031542e635f86fe815b114c056509b8c9e25e280fc31d12f13db61b38e769eaf142c2848ad2815b1d7c0568f1a876b021c10f4149803a0a540a4901e815b041407f83b5015a065c35083552022384419b83391b423e0a708c3551ed9345e0d981b704a1341613389f6876b150c1da8e10957f0fac24343b5815a065c08280ff0dea0d547b6814f1e5a1a8437984ff08d2126c3348d4f00560ed47434451957e13344ea40ad8ebe150c0d480ad212e064c08280ff015a11442a18f570cd242a468b8f4f2152064c08280ff06a6426c6828fb3058a22cc7ca4d1786a60c74374909b1a0a3ecc7be8251036e421a682c14b019e0152639c97f18e6341468b83e5157d426e0d98e0f039e421a7abc75f0de61b943318885039e3d5a7e2c04d078526a60db8252934316a431840ad88a2150c05689a08c3313344b340ad881e1d7c0d48e350a463f1433481051c6a03fc7d98193032e042429183550c32336c0568d75213605ec27f813b1f2206cc85c82c4934b26a422b89a4a17b368406a50af899625a2843c3551f2a3ecc84349a1a15e0c742f8875f0a8606a40c9810502121d4c4d090bb843e19a47388d84a15f1d7c2a190aea16f178c2f486e50cc63e140dc833704dd422e2e98e4c92ff25fc845897c992336541de8dd90b560b2a624cc4918e6045c64850b58b3e168c1634c49823a046c624509f8a5213a27e2c663087e16841e14f578352041485a4f23945e131c5184d9f94a6) (ReplayFast.packedGroup 6 0xff4635407f8db21b840af8bf50bd21b4c2e183f50af20f0c105807f19f2044c64f80711e1e0f5a03fc6d90dc22fd40af86d307ea15e42008ceb19f21b6436f85c30da61b842f4815f08760fd42bc820b025a10641e18bf500fe10f421b8cff09a612f41eb8071089e327c68085bd0bee09b4407863880ff057c2f483f50db21b7c36986e1087632fc2bc83c30b86082c09684850a36016c5fa8c8f1c1600bc21a807f097a1de41eb8ef700e2113c64f88811a0104b667d8cbf0af20f0c28d8d030ad6016c6568e3f0e4634ec4698963006204b427b83d700fe37e4038877b09761e4c2fe814310ee36dc14f84b919a515e6681805100a60b2c6568cd3055a28322b5c47308f60f0c0288cac8877057c1fa8140852b00bc75e415f8dc21b640af8c6b052a047467c42958db21b8467b86df19f61b4c681815f18d61e6c3fe8741006a0a541798ceb00fe016c65f81410bea3c22179c05d0101057e14a86e10da61b646818cf70b2e1b7c67d82f319f2057c647842302361f941d5415f8db21b8414a86d319ee1b7c67d80410ad633fc2f88d030af2334c01f8e850ffa1dbc3f987ef02be33ac32e8d0101ce018c3f884c1087515e61098e0e8ad71b643708cf9052a1b4c6818cf70b2e1b7c67d82f308420eac3fb87f910b621b42bc86150ad61a3c14f858119a6084c82245818db21b4c37086df19f60bcc67b82951b5a15e611b82431006334a14ac6e10db233dc36f82948877333465f8cbd007e00421c4c1411dce332416b8cf285e73f9c68142b78a52262467a429599f60f6c67c426f8a52212a125c0051a460aa467c41fb8f2e1b2c77341c98eaa385207cc52906860d9c2a78835106e21044488d390eea33d438e83910d4e1a0c18286fe81d31a6c57640c386a21d6c18540b98eae41da056c0ad03921d2413787530dd21bcc37a80e90cbe03e432780c90c02032c05c80c3063a0c440fd830506aa05ec0cd83891d3e092c16681b9052a3c0c3278633056e401c1df85b11ea50ade4bb89cf13a6298c0fe834107221f9c3f48d35112234e439a8a871a6229fa125cd41056e101424d8b2d15ea42546058bd7183221145fc40f981d2399c05640e983921bd418886f3063a1ba43a9826f015a1d2433480e90192030c05c80cb1c1e15e407c80f50c3103e606480cb0af2030c1aa82f305d212ec813817b03363df424e84051dce0a545968af50c82269a074c1c90de602b433483110dd21d4c13783550e9204a407a80f901e203ec1c480e91a2e092c12883371f2a0b32125c24b09ea3d72074c31107120c7406b8e110cd218141828581151e0f1c1e4843b0b0603a44788e4c88773c8c0fe843a951f384457a90950a0e142c56b4a85893a12641f98e8694df0c447c04a6d863a3e7a534c6a11eb518b61ad862c8b330d5473e403b80761662532c15315711f0e2f387c28c3701d46e6461986aa3e547d982cc88773c8c7238d9e852f28ac2668a2e84df0e640e4c0ad039209bc0648e6684df09bc05681c9019204a407a866304aa073c07886e5216509be05681c9019238441a98d170cd23d3c64d861b04de131414b861915e90a5e33486251e9e384480f83c915a909be0e48629015a03247088b2d0c0a3d3c09480fb01ae066c0d1874914de2a142a6843b106e396469c8a6920de29b20e4c1c908a60724330826f1ebe4274056812906aa05ec7ff8f53052e0b2231ec3631e7910ee1b38371153109be0e484530e921d7c0e4864f015a04a45478355033602e431e82931f660f4c137843b14c525e62948cab0a991ee625a8f0084df2b045628ab51f7229a20fec36706c60d8457e41c98ea602b43a4826f039207f41aa80cb1c6a148c0948e111aea061c07a80f119b605148598f95078e05c436881b514ce0bfc47841fd8a7e03e473241c9815a1d7c3a4826f0cc618144bc857906aa066c0fe81c9078e10144bb82f301ae03ec0788adb1f2a2cb484984ad058a0a4c5318a651e4610ee14187b885e7169c1aa82e909763fca0fec19b06aa03d41e98077097604a413e821f1e5a18f47ab829308750726056826f033615e473883d70a6e3fe40e481230172030c641869f216507263af874912f239c41eb8fd7165a0d542bc8663015a04a406b80fb01e23e540c384f51642087c11090bb03fa07241799086964329bc57a90811532420c5344af593aa13344e8426f8cd217c42f486e50bc609bc1aa8f848bff06d484541fd9ce207f46c28f5f052617fc3184abd86921c724bcc0ad157a03d407889790cc62bd411081c90dce42ca57ac979015a2af407880f501f603e406b84c50ebe1d4c37383552166401471a82931eae425256dc1231c212af637880ad025219a43738da1206602e410f807721652a3e00f8fff1b4129be294852b14dd2a1e6e58abd1eca2b6a53ecfa51a6129962a68af51c6620dc53683431f3510ee7738e0f0796101421d89a7a12a33c43dcc7b914c925fe2d08fc492ef14a4295852714f9221e06d908c910b14a429589769037036c7ce47b9953e2a947dc8a96821f04440878115188d19067a683d30f7118667898404890713ec280845488df047408d8c4488771e5c21d44519ede153a225c5d30b0909be0dc826e815b02b42a18da88877087456a43cb887a34fa137c337052e09ba1d9d0af12c50ace30c89628293133422b8a4481d3))) (q (q (ReplayFast.packedGroup 6 0x162c60940e1842608145ec80a1041e03b4070806b07b201147788bd917d62eb416b8339066a0be419d827909061c4438784f50366172c23d8585181a2fec2d48857184a108457c40ed80d6084c1028bd901420f6402280ed0f7a392c0f081e716fe018404b810d024e09c45b241e7840a083c05083d902820ce419a82fb0676134a0f0c213040a2f64070c26701c103b6109820517b2083c5f580a107b2050461582d90b7e37040f28b7f04ce114c61340a18142084c21d87ef041e2fac1028bd903c22eb4387870d03ce2dfc13280611b82078c70c85b305a203b461541e78426081410780a108761fbc5f58bd90e22140427d84f50366114c61385bd04ce07940f382d91bf230aa0f3c5a90cd1078603182d701ce078c070c47d184d028621d87ef041e177c4278d6b014203842dc87df03c2079c031838f01ce2ddc2298bee83cf2e945b88bab03ce2ed4388850109f613d40d985cf1bf211ec2d485ad174e2ebc5d9843d175107863ef85b903c22e945b88e91176a079e16c81e504ce114c5d841e18b720e3c7368e9117e5038605082051746083c5e88339066a0be421d85df10a6362475b8045067613ec27f80e10b9e172c5f0827b17ba0b6c0f08bd7098620f20f0c06b07f62bdc1348ef116e903860f0806b0e221c3c0d9847b0b0a2f4c2d68bdf01c22f8416d86710d6e128425183d707f62f5a070c70f0e1a1b3c74880e083c31c44387870d036616cc2db847b0b0a2f845e985ad0d9e3a445ef80e189422f5c23b84d08143177c4278d6b014216cc2dc851a814310ec3f7870f0e1a078405087df03ce07ac12e82d101c2173c076c4c10d9d0386168820f01c212f45bb40e188761fbc70c84bd170d0286102820f03c210ec2ef884f1ad63bdc0228335067206cc27b82fb0a36172c0508b8d01c22f4c1fb85cb0a0213ec24d845481c305f45eb8485090502862e58bdd00ce369c6c18e07079a06240508097021a03b45ba826901c1146e19c8335040a083c27b82fb008a1c4438784f509fe06cc23d858517a616b40e58bdf007a2e346d38133096a21a227bc7110a0213ec27a81b30b9e3a446fc847b17ae16a42d68bd317aa2f6c21e8bde83c3081421d85df109e35ac3f787110a021c3c27d84f50e1a06cc00081e10b9e3a4426081411bf211ec36780930b5a0b4427b8bd717a63a145ef44f78fbe079412e878116fa2de47428b8483c30ce419a8205041e0bec19d81e109a7114c13d84bd824a1e0a0f0c4bd040a083c21d87ef06760cd413c81e109a61f7c5c382d916ed134e5ba8bd5022a27ec049895a83c3078427b44bd86720cd4102820f05f610ec3f7871106761c3c0d984bd04f2134c27b87df04ce2e0c2e5847b0b0a2de42d48d59170210845bd44f78e221c3c0d98b7504d22f742e5847b0b0a2f4c2d48d5917b610845ea44d383ca2bdc5ba809317aa04544c544bd86720cd4102820f05f60cec25e8e9b09a62bda25ec25d06720cd4102820f05f6121410987110e1e06cc25e84d381261e0a25ec6ff0b5a161424dc3d10f2112161fd84b50f2110ee42687f30bbe10ea23dc7110e1e06cc2d78584887b164423b8421075510ee1098205041e1c4428084fb09ea06cc21d8bfb087a30ac6fc8e910b0e16a42d68c19184a30a423b83ab089f1084606443d84260814107843b17f60e745ec8beb0e221c3c19a833903661a9c2df82d905f610f42c285870b5216b46128c290ce2113c613847b08fb09942298b7e88f72f6416c833b066a114c13c89f6889f099c2fb8e96887b2f6416c833b066a172c13d8d05184d10ee5ec8beb0e220cec280870f09f60cd427a8339036616bc1fb8df90b0a30ac17d85cb05b209ec613826715ed10d6388870f036610d42c285b30b961f746e48bfe886b16a42d684010b721f3c5ef44019d1220a461843fd97ae1f7c5be43f58b1a162c600409980d2082404c438980c2155a178c75f063640da136c5c10b9a086a125c5b90bb9057e19b82f082873cbc2199038825b103c6ce411984861eba02cc0671de5014e2f886d90dbe01fc02c811900a2011c36986e100a600642e182cb07b20f5c36589cb139a092c1c483e919120aa4631411980b20f6403f86e10da61b7c36c8119008601143f881fb0d960f640a082cb0936050c0af812d19ad057e1ec83db1a5232dc6738389055211f4587414384963e64553412d8936343468a8cb3055211ec55640598dbe1b640af8059023304646388c7b07b631e208cc11907d20f8c68541199a1a0f7c68c40598db21b7c2f4807f02be0f641e0814318f6308c200814119e6332408c82d700ba19ac2298ca704ca01640f180330f7e339c6d28e952089046621e865d1a32325469381190259050e1ec85e907821b640af826d07d2050c21e865d182e417c6498d21080200bc7418cee828717a403f86e10da61b6460b81430cd605042008453198e3e646778309194a016c3ea8265101109b636c8b55080231a40a08c5f00c617a41e183c10a3609b4766865d0c56312c82f8c871b7a3a8c1208c6284db1b64634807f0282317c16b8063190a19ac2298c5118f2382c132811503c61ef43e6828b046e090c66a8c628417032c221415f87b2394a0a1c29f03b6092a096c02f1d0501fe03f815f0dc21b6436f8cfb025a31ac1f48cf8825b2fd41fe407f82be1b8436c8bf500fe) (ReplayFast.packedGroup 6 0x1c2c56941d98e221c2c4d0404b89a63034042804b03b216b46098e0f181e2fdc2c6839d03fe03b4385851b13b6157660b855d0db630522aecf0d0ce216dc426855d151623dc30388428abb182430789031085146e6098bf709ea1c2c27f8c0b092a11dc5688a8d0c1e2b5a27bc6db0cdd12f63738c168913306c7078b6288770214388870f0366383c2d48b650bca16121fac0851862383c5b543d9807210ea15ccecb16cd0a865cb8e0f16ad0a5615d87510d4908465668ac90d162aaa007c04f001d07fe042850109ea1104707843e81db0f6407681ff039b021472a40ed839a134c0768bfb040f134c0d985af08962f64042851b1a8103b60e683eb01da06cc5fb85af08962f5423d85b30bb2017442687ef08f903b60e683d917ee02146bd82a10d4203b20ffc1cd09a60f640428b4b168a35ec15081ff0b161a845a841ff836607345a285af09f613d438885011bf22d4c2698b4b168e0f64150847308f616cc0428d7b053e0f9c5a484890f562d420e5cb4f16820cec19a827b039507760308ea2839b07341ee83e507b2021472a8b46839b0214269858116960f6472a41cb84ce2a5a088c70f0e1a173c0ee40a19dce395c3cb40858142084410380850ba611ec08881cb0b022d2a0e5c3e5052904465a28bfb07d62fda042c1ff010a072c10881b3089616a40e381cd02220ae2107c05b041d0446086850109ea045c088843f16c203545bd42b9842202140e582071da630320ffc21103660fd2042c211036602142d6844a810b072c108820703660ae40ff85d308f6112c2c3811d097a117c04284211cc21e745fd44bd9dea204225bc4f509fe04cc01588690676140425a8e2f01fe20fa200c03510c50fd62d7844a83ff0fd415c81cb096e16a4200811d03fd12de10881b308971c44387844a87eb084410387110e1e06cc61285d3096d0ae60e58211040e1c4438781b30b6611ec15c83f5184a12de2d4858487eb3b5c0e542b985720bde76b8bfa85731574138c035084237dc3fb86cd023a117a0e5c211040e028438885010e1e13d40d98b4b0ba611ec2c28b450b0e16a42d681c703960e745a68b510bbe213c6b58271168e10fc4318421000e0eac17b82b90b6e2d5436d8b5285ef1c2c525868b0c122b9215cc8591eaa1842138cb510bbe213c6b58b45169210f45a340f98a1603e2127c4b70e1e1c342e882f70d9d0846127821101422d041388bd309ee0f9415c8bd70dde2f7c3718be11e1a213c42a8d6b1cc215e423983f485730f94388850109f613d40d982b917c237e42d68bdf10661e6a15cc3e50b1a00d4387870b0b6e39e40be884f171a35ac15c85791d0a11cc34b8bde87eb00d401e8b8d009e0ae40a881331746016c0bd8081022e2d6a138c0a1049e2d041088bd5049304741f5847b0b9609245ee424f84e2028410883f5109a1fbc3ef8b3b08a609c40508b4f16aa028427b827107ea21343f780e70002003413382110b720c742de84bd169221443e6884f1ad606b436e86e916a62d442c586711d0a3aec5a285f709722d3411b824f168e0a2c08d8b38897b09c405084f704220fd442687ef0fbe2cec2dc84bd05a21b8c5a98e6d167a12d476345bd84e2028427b82110b7a2d2437a8b548b7b0f9c5a344bd83ca099c25e43f58422177c13880a109ee08442dc85d90b162d44377838f968e0f9c5a4429587ba2d1a138c2710fde21343e08e610f7635ac10885b909ee1c3c385829507ea0e8c2d7858305761a9424986e90b7a302c1c783eb1b9116f62248b9e8b07176407683eb0bbd0fd62c183f50b7217622c1c70f0e160aec2d686a508e61ba460485798b1a0f9474c429584e21fbc42687c11cc208442dc84f70dde15e42ec805d0b12162c0768c3107d60a541f98e8716d515e627b86ef04e21fbc426821107ea092c1f583e517ed09c602e821104e20fac23ec7df01ce30442298b7a84e3084427b827108fa1ba460480350af111f610882710b0611f402e821104e2039c3ef8bff0b2f114c5bc458387ea092a2bcc58d0e1e1c2c15d85ad0d4a11cc1d78d55049509c602e821101ce09c476b8c108aaf176c6e882f2889f16045fd421189ee08445ec80a116960c7422785570b062fea2abc5791695113e18e821101422d2c02e87110e1e06cc2ab858317f600d4040877b0ef235ac3f780e7184e172c2c285870b5237dc2278c248b07146c25c458187be30322bcc3e3185a15ae37a8c188aaf0474606451b846e11ec02e85cb184e303408e8ea289ef028410f84d38366168c260c7110e1e413a25ec453169d126e017803116ad12167358ea888fb017442a8e61041d10ee2148df6871f2fe460e82718b9611ea107c3e51ce5077625986ce81c31ac45f98be105ae2ed2050c0a101c2077474885cf08f6079a0eec1dd01420f6402284fb09fe01ac10784c31d663bc4241420f83ba0384050820f040a01ac1ec80450676140419c84ff03663b0c04b810d024a02bc015812b027607ac1388c0317a62d7c5bc85b70f3d09c61ce83dd17522f545f38b6116f6018c42481ad0072028c3fa41eb8b5e0a320eec0a107b2083c10283350672019c0a082fb03ba12d42428eb30905077605080e103ba079e0f38bf907ba302a0f3c3e107ce2fda0eec47b0b9602841ec80450b5e0f046fd820f0282084c64d8db503b9078636d8c1681db)) (q (ReplayFast.packedGroup 6 0x3c2e58c10801f021400785d5000235ec6a086330d42326c256400f8006000423d85b301da304c4148003000211ec0428d7b053e304c2c5884f1c3a1a3c33885cf1829001e0038085000235ec23d85af1a8213d427f82bb001e126425684d30b96326a003c003007a001c609403d800612f2003c007000202146bd832f06721a0c0f582c8800f1bd460b8003800600041fb81cc800700040d68207036600042d7844b035a0924000847b010a35ec0d681b30b5e112c08e84fb09ea1c442808df9007a0aec00385b301da017400180811cc221542c141ad810a00040038d41046e11ec0768b4d1c1e134c2e58b3916962d3c08d81d319a100f6000847b0b5e0214388850109f60cd427a8339036600f45a1844b1bf2172c5a082fb012b2d4c16c81ca807b000423d85d30002081c08e8007010a025470785d5000216bc07687110a0213ec27a81b31bf20bac01e4095810a00046a0823708f62f6c2e5805d1d4630ba001c5d5000216bc0768085006202547078003172e1e3c0078bec812b00042d780ed010a00bc24d800f0079001e3028006807b2d945ad8b6d21862d72003c00108f6134c2e58668800306cc04a844b0b0e00f42698001000e03b40d6827117f506b601e8001000e03b40d684010ffa1d0426a41ad800e134c00080ed05ed025601e84d30002001c07680950b1206b45e9838900ba2de43c6845317fd06b6003803d01da00042698095080235ac4278434812b2fec5ec80350b26108408e81ad1bed01e62dc811d0aad00f601e800109a6309400380ed1dad00f601e84d30002001c0ff80ed010a1c3c0d98e0f0b52076467e844b0b9601e42118b6516d22d6c2c68ed880f306cc2d4844b09a600040768bfb05422f4c02e878a807b07fc042833b066a06cc01e8bfd054216a4319844b04f62f4c1338a9c807b0254269800103fe03b438781b3006a00f461285a903b233f421d844b0b66172c5ec8c2704ce04d201ec001006a01e42698007012a1014076858d1bde1ff46b58741109e00f476a82b8807b1634076803d04962f6a01ec00101da06cc22585ad18623c34001824f007902560ff80ed010a2b1a000c4d3000e021404a829500022d345a28e0f05722ce42da87e0800301ac00082a105720bcc5b380851d950bce00082a1057230bc2c680070fb235ac42780ed0bae16e41d58bda8573001c04287110e1e06cc70785a90b0a16cc2e587e116d10a86388870f03662ff45ff85a91ea1000600381ff01da02140d9800117fa383c2d481d916be112c11b8bd30236099c66840018b6a001c07680850b1a0bcc2eb884f1ad61f6415c876700020fd424882a08573021428084fb09ea13fc244400181da16d4003858d0bae213c6b587d900d602140d98e8500020ae470785a908963bf45ad42f380d601140428870852b025400381ff010a1c4419d870f066a06cc6128bfb1c1e16a45b2844b0b0a108c5ec85cb184e09ec13389fc812b03b404281e1052a011403582f317f602540928b7f024e21bc5b242f385e62ffc07683ad17a616241c48596875b001c035808503ae1df412e8b79022a03b40428cd1048a3b2c5af42f385e6181433483ab810a193c0eb42f3800e108430281ff01da0214388870f09ea13fc0d986690b9616142d682f317be0eac5eb849508ee2b421d5cbdf00d613d427f83fb1de62e3424e85e0841f10f46b5820e85e716e42108589158e176c1fd884f109a21446b587ef0d9a114c1fe843d08be04545c2429583c2181400381ff01da02145a58b4f168a108414a8e8910a21b341798b41108a114c59d42f38efa2cec08a845e852b2d2c2db8b53158e13dc202420f909e3a220f0c6051f4d074e12e826703ae2d020d6c3ad05e504d608b805d19b1012e7428d551bd100f61078bae800f03b404287110676140438784fb066a13d438681b317ee134c606804b000e303c2d48cfd089637e42d985cb17aa09ec60a8c1104ce3b745528a9b109a0f343f78a9f0d620792003c4d30c0a19a402581b30e1e1c442e5858503a607442698c0d026a0a54609823717ee03b404285df109e213442a8d6b1cc200f45c980070b7216dc5ea8c1503ae01dc784825d17523344107810d1dc62d1a003cc1317ee35ac01e8b93181a16341ce84f50e1613fc0d681e1181612547428477000e0eac56b8aad0c0e416a0d6cbe7181a304c5fb858d073a1c2c60a867107b23b9c5ea81ad0f120b644218d590c0e2aea1ecc33506720bec17e8077096d04d62698c0d052a304c025823717ee163459880ed010a1c141ec8bd51dce01dc23c82d105de2ea460a86710b6e04d4608877d16f6017c2eb884d10aa3adc73086b70942128c7598c0b07f62d1c01a8eda826b16dc338858d073a17dc7a38e3b109e2134398872f10b235ac75d8eb71dbe184c0d7800703621adc20e84270e2e04d41d743d9852a304c5fb842909a630342c680ed0496213c6b583d902f62d82214c4d3181a16e42c680ed1726355c01e429589a630345fb80ed010a1c44280870f09f613d438581b30b5a12442258df90b0a2e4c2d984290dde0a52214cc1517aa163419a833917ce0bec16c8485156e05f45a383fb1815012e5fb84d3181a16340ff80ed010a06cc0258b6103b2303c1ec8d6b109e10a460985ad08963d245ea442997ee1634214839d0d0615e42ae851a8af3) (ReplayFast.packedGroup 6 0x1274785404980ae310c27d8335067213fc262807f181201245db84c309461e5c5f1830305be2c641f083e3185a1fc45aa404980fe302402483db182d012602b8c4300fe012461685c50e221c3c03e8c09098a13d427f859f1882125423b85ed159101260008bcf1812166c01f80110e1e1c2c2db83e1009605f46f48c41173e213c15e81331ad618ec001804908e641ec123407f80fe171461685cf00ae01fc2e985c5010600045e78c2d0b1e2f8c6218e7901d6213c4268b551b261fbc04e4083988630b45f184c5176e128c16f82cf015101fe2628057188600045e784fb09fe01fc616858f010639e442687ef01da2edc2618e6d0f2e2f8a076c057188601fc6168001179e163c0418e79109a1fbc4278d93013a2d54019876b01d62f8c0da844b0b4e12b2075c001179e310c616858f1cf2215473084c5089202a65cf80a90df1027603a801100022f3c02380eb17c6025c3ef84b1171204845b740838bba01fe388870f0b4216142f888b280af0044182805700fe30b203ec8d30b09015e00886e31846173c008805716aa20545f18001179e01ac2c7824b109e364c36b8c4100762e7c0218097024e12c45b7405780221b8c6118141176e00045e7803307da016c2478082802300045e78bf5013a2d5403e8011185a163c02b81110282308c5db83ed00b605645f1822103f5015e02b801118861bec6168bf500022f3c04e8b5517c6087475484970f760f946c98c091bd602a45cf4057802201f404e800104423b9a008c01100ae1bf42cf84c100ae310c04e8b5517ea0044611807d00022f3c0da8be305b21e1449082a707c62e7c0548c0880af2fd40008bcf0e221c3c19783390b8617a436980530b0a310416382a9123d004600886df1885004603e805717ea00045e7809d16aa00cc388833909fe1bac62080110f5a1fbc7548be3036a171c3e18eb880fb02745aa80ed185a01f40da844b00022f3c5fa803305a2127c62085ab18120f942d28c390ba6044c5db805b0231044e0a087b90e0103b603e81b50896174c02b8bf500022f3c04e8b5500660cd419c859f0b42310460480110f6a1fec3cd8c231b861ee417e407d866a0ce417d814105f1015e19a833900ae01dc03a82f880af01dc02b802317ea1c4428084fb09ea2f8c03e8c4300ea04446fc8bb7184617a438185ab05ae30b44178c0880fb2fd40008bcf013a2d540198be300ae38643e08e6100fa01c45c48113182d0276035800117ea0cbc19a833901da12341ff809d0dbe1bac17d82c7041a272a1ffc001179e0aa43758c40813b1234076800117ea0cbc27a833909fe1bac62082c70b7e3bcc1ff8b9f1812127404e45bf8dbe310c388833909fe08343e1891d17c512360768e91185a03b45fa83350672310c37d85bf091a0bf42e987b8891b37f460485b700022f3c19d870f065e1c2c2f08b9f008612342f2829f0d4a05442d281331872094c5db824305b6278a2f2c001179e00fc2c78ea1038117860008bcf0b1e3a846f545bf988600045e78bf5065e0cd419c8be304320bec16c8ef3173e0b141538aa681db03b42df8be28bbb30b42e7c3e7182d16fe0da844b0bd21c0c2d2866e81db03b45db806317ea0b5c19a833903be0be4388870f0b7e173c2ee80530bd224842c245dd83be308c0008711185a0864381882f11fe39fc60445bf976e077c611800117ea13ec27f8c430986128c3ca821914c903b60ef8bf5066a0ce407687bf0e4a050462182fb0b7e0b6438087110e1e1e542e284a10d6e19c4620859f0b0a17c447f40ed8282310c2df80ed1b8230f42298b888bb7010c6f84497866a0ce435382fb1be9091e6048c3900022f3c19d8501065e13d45b78259088e091c8514437830e125c24c804d0b5610dc1e045d7866e0cb416245d18482396a063c0bd018d17364ea884713b117067918a328b7b007472245af85221dfa2d6c3111009165e83f826912f1160e29a82f48b0317bc334457986ee354a2b2c0c904a115762f8866c8aaf14a4124451b8eae3c7a27bc31f1a5513563af85ef0e01134e1a89050897b03ec13e44b780022f0c5de8477179512b61218c3889371dc438f44918002090c002443d867610f2244c5250d3211ee0a8818685770d2c15d44798b1a00fc3d944519fc2372a21ec00104a510ee1b98978886b3894710443386ae347a214c00106760cbc12942138696084a1d6c3590759109e3a2862e88471ce441d42eb870a0baa20ec4330721100641a8d351ec90ff63138e0887eb35fc2a543d98d361d5c70a43ad819235321d5c6291ae10c363138d7083d30d6c31481e885ef032c70842f38eb618a46e742f19aa2372a175c64d04fd0b2e29180cb030d0b261ae818685770c345df42b986ea0be2150c31d03860b2a14ac37112f109de1b3890484e320dc127cd3919d1092622d854e84270c6c1cd42078426076a0ffc6a50e0507ae1bb8b9a81cb219c3b080e483cb14ac1b5845083b306bc0d8856283a70d2c17841cd89d6153a0e5c367072104662ca8118835b37042b2861481db0b6413381e4810b016c0198082807b299c480400f848200dc21281bf1bda39a2003c42304ed000e01f83ae800306cc04280010b5e35ec23d829f0006001c5f3800f08e6174c388850109f613d45ea8dfb1bf22d1c3c28c14801f000c00784d31819003e001800108f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc3cb85d30107193c6c286f505de0bb4261406580ca012c0008bc5181a30945a58595023a00cc6f987ad0f621fbc42d87cd0516097404c84191dbe309c22985cb16fe06b40414099809a001c1e0857501322dfc09180d481330974132808397b201dc03e40658096001c28084f5088a01240328c0d184a2d2c5b28425023a261c733866880cb012c024800700ca020c04c8b3881070fac08e80828133012408d808307d602061f380808093000404c8049178d0266121824116cd020e3348e67130901960008005168e2d8408b84b10ba21eb412e87ef00ca2f5403b85d300fb07740eb406580ba11f2025c00700021c44387870b0b4e3a1c318865f0bfe086c0258065000a2d1c5b08c1117aa045c13385d080cb0cec19a827b00ca00045a08bb917ba2afc5ad4065800216e4032807d167e2f245ac83eb04ce00bc09a407d8b1e09040908b3880cb2a2454083eb04ce2d3a025c001178a30345a58b65184e2f6408e82411c01001e000833b065e0944743843c8007015c000870f00fa000c5e28c0d17f6001c11b804b16960f7c08e8e0d00ba2f640da85d319f9012e19d832f000202a4128400780ae000c5fd8c0d0022020c02b800317f600045e28c0d00fa004438884f50e1613fc37a8c19000e18c420c8d5f1b7e1fdc36686e91852125423b875f16360a2422f400780ae30640008bc50b3600fc59a870509ea1c2c38684ff0b4a188c7248c291d0a11dc3fe8dad15922c8c5938b290ede08e411f8d310382220c152877f06da0c5c58b400380fa004400087110e16000c0028bf7007e197c60885b500ca03b423c84190c621694609804b000d0196000800517ee00fc19d832f046e09443b587b11b261f344278edd07ca2d1c020806b0222025c5ea810d04ce0a2a01dc6dd1829001e37a8c0a800701f4008803b0006197c1ee800702fa01040938099012e2f7403288451705001e00385b507ba163400084f509fe1ba437a84b7092a2b246c782090f1a2ee2003c5b507ba1c44385800708f2368c20c884f1b263be411b86310b4a03ac66e848281d700fc28084fb09ea13fc5b5804b00b71bd45b14003802201f401d83dd0b1a0004388833b0a020cbc27a870b00b611041288e710c62169432f80eb006a047403c817d0b6a3b743f0884f16b22dac5ad8077000605620bec0011792001c5b440eb81d62d3a02dc01100fa00ec1ee805b01d6197c5a740eb80022cfc01f87110e1616d476e8479109e10646c98ef9046e18c42d28b510096020637a8b4880b7004402b807d007603ac0da83dd0b1a000401a811d02fa197c5e48edd109e21546b58e610ba6112c74c80810b4a12dc02d87b9174105f6008805701d604741ee865f1d9e05f2001c50109f61c2c00189a31a5a077618b8d8482fb06d422585a5187615140bd8b9882b3140427d897d023334b40eb40eb87ba000428084fb043603ac5a0811d12fa197c77740eb87ba1634000833b066a197c13d8a9b04ce2f245a7803f00f100ee0008bbd0b1e03ac1208b5f00762f4c08c8b4502430fac019807882332f4c0008bbd0b1e010407683890ace2de201dc001177a03ac1208b5f00762d140208127013100ee0da844b0b4a30040008bbd07d6177c4278d93007605ec5c840eb80022ef40758b4507d600cc6b7876a81d70cec197800101d60944020865f17fe04445e9806b012e043409081dd16f10446020833909fe06d410484cf00d2026472f813b018903ae0758b4501da0cec19a8a890cbe08245ff8bd304f6099c56e40eb80022ef41f580330ed6197c6c98bff109e16d46d1407d80ae0044000807d01d61ba42d840eb97f603ac076c6f503cd03ae5fd8001177a2ff4121859517ee13d4280843f06760cbc12987110e1e2bbc4878a89084a19a42c2826d16be384c72e8bd307122de203ec4f50a0210fc02b8011000201f42c980ed0b6203ac0888119000a124401f8ea10ed50466088800107ba01fc5e5820f02271bd45e1411180020cec19782530e221c3c5e28c0d048610844888f510cd103ae27a8501087e000419d832f04a61c4438785b30b0a03ac5e28c0d0486108448840eb836a16dc2dc80eb17aa108449740ed8dd20042075c3dd03ce1b8c60a408387b615aa03fc593007e090c6c8407d981e30941ee86e9184a0004388870f0b6230c403e85b30b7216140da8bda80fb00045e3803f00961bd460d40578de60042024c24516b1000e01f8d6b1b26000c34581c0802300440248c2300ae1bdc61640578092308c02b8c43002200045e7858f0b6e01f45cf8ea1010501f603e80491846140427a828d0916169c6ec844500fe305c1f58b55015301ac761407f80fa012461180571886004428084f500fe2edc0548083173e0a3424585a71bb205ec22240a98f5a364c3f7884f1cda3c345f18c41013b06d42d5844a810700045e7803b0dde310203fc049184601f402b8c43002200045e787b90aea1bbc1468c41173e3c346cb803a80fb01f4616804918461bdc008407d80fe2d5460b811d00fa00045e78c090b3600fc0248c2300ae310c2db80790fba2f8c42a87971cc212d4040805b176d01fe03e8c0900d6305c0008bcf000e3b0c5b7407d981201f461683dd182d01f6604807d16aa0f7c60b407d98120124611801100022f3c19784f5067213fc03582151de61bac5cf82cd1882) (ReplayFast.packedGroup 6 0x124016803500722cfc7608b58809300045de8587075e12dc2d28bc710c60012021c009007a003c0018011008601245f2805717de012c2438b5c80af2f94000833b0a020cbc27a865f17ce2fb4129843f04861084577404b97de120c2da8cdc80931754000850109f62d0c11081d717ce0474696897c808700243cb85d3007a06d400785d50006000438884fb066a1c2c38684ff0086088477381d7159a2b3c72186cb14d61bfc7a090190d26220c5558ce91591010e0078009036a112c2c3803d0006012c024803f1b16003c01e8003001206d422585d5009601243cb85d30022000427d870b0e1a13fc14f80430b62181437f81410d96021c7988a43137229047a088830e35010e2a385a50e2213ec27f86d10d26130c02b80431c55015e5cb8b9d0b6e01fa024c00106760cbc60085a50092090c12989e68097000419783390d060aa41638a0c807b003c0f380110006003c004804b007a1a0c0008339065e0b1c0da85d5066a1c2c38680571786005c22585a71836001c1218a8315d22bac37f871520aa1d743538ae115ce0e34482405787ce00f434185d50f2e015c60886ff0d96193c04340578c6606d422585a70baa19a2025cbe907ce2f9a024c5ab0b4a2ff201ec03d07ce06d42258c130b56079a01ecc1f013a079a004c00f007a0024001800f0baa000401e8e8e80831dd4833403d801e000c01e80470002175410c8e52807b000c008800f007a00042ea821900821b440f3870d159e0cd419c82f9156e13ec27f84c301c22b2a020c003066a0ce4007803d05f200042ea8219065e13d438584ff058e12540208ab704222fc45ef82d7176501060f3800e807b00042ea821900b213fc27a850109f6397c01bc041103d005e5f482a9183d003e0078011006e1bc438780110006012437280010e220cec1978017007a16842ce825309fe13d424a80010e16015c025805b17862f2c5de83e30421012e27f84f5092a1c2c5f8804b0421016e02d824318362ff461883e30f8d016e5448a83055230041f18c1e80af00045a18b3f00f21ad45a8403d8e1e1c4400b800106760cbc19a86610982400c331875f04a642b401e401794ce005a025cbe917ca0f8c5a1404980020cbc19c86e5058d00ee000803b17762f2c1558b8a8077222415482ad171d00de00780370076007c2f484c08077019c2f8809a806f004437880110db213fc27d84c30fe1005e2f38eec801f000c0088001065e0ce4024803b043201a4025800f058a3b0c0008bc506760cbc5b2825104822782007c04b0092000401d821900d241640218001178a06ac19d8501012e04940938b7f015e2d94606800f014600ac01b8241184a04ac09981bd175a1eb43d8805f0f0e005c734839d083220945fd404b8092000401d821900d241645e28beb05520a9c6148b950086025c092812716fe2d94606800f08961694612403b809200045e28beb0076012c55582a7172a010c729404b80760124000832f06720b1c1628043013601a402b403b809200045e28beb00d6012c01d82a71de62e52025c06b00020cbc19c8ef3058900ee024803b17f6012c02d8e910da230645fd84f509fe30a424a84771559016e5ec8beb066a0ce461582fb1cdd012e19a83390f2e30341ed8c19096a0282024c001178a2fac19783391696088402482c718520aa4555844f007700045e280071506090c120803a809300041108b4b17d6303408e804b12fa016c5ec8049092e30aa02dc50109f6046202bcbeb17b2125c3688c2a80970fa43738c1880932f640008bc500662fac0a08bad05ae1b4424f8c2880772d947438c2480130e3c1f583ed1815000e02b8011000600ec02380491d0e1f1420c865f00c2012c28084fb09ea13fc0048b6516c20f9c02d4009800201f4004800500ca2f12004c037048202046068bd90236099c751828b001202d43e54081813212c43d887870f5a1fbc120803701ce002405b407d8002309c5e48bdd0b1e12c42dc8ea080c300ec03580570006012474380110cbe00ec023804b00c20cec19a827b19b6140427d84f509fe025c09280af00fa244c0158147103d01f6134807d16e901860008c2717922da46d58bdc8097082466f4049800600ec0258061008e001c04b81270092279a030c06b0075012e01d806b0022015c001803b008e026c0258209010602046068c250b2a090c5ec8b7f04ca018408a828b0f961f246c98ef71d6a37ca041c209010602665ea83e70dea2f5a041c04b0b1e02040418b7b07ce1bd45be40838b7239ac3ef407d8a0213ec27a84ff04ca3662025c047000200145e2804b00cb0f9c089404b80022f140358bc70b12026c10480988077000c02b80110002012c01d807900ca2f141218c2480f3000459f82431699019600880570006012c01d806500020fac03e8bc70b1e00cc03c8bdb0ba61e5c03b84fb09fe020c334407d80ca04741f580010b12090c03e809997720e24334845316e501f6032870b00ee174c2ef88510d9a117c3078acd03020772032c491181d00ee000806500fa00145a3858f00661dac6c9884f0bb216dc01d407d80ca012c003809900fa04540408b3a80fb012c03e808188a619a203ec065000e012c04c80810ba601dc03e40819676000419d8335043609e47558b4080fb01f412e808119a1026600084fb09fe0fac544821b0cd2)) (q (ReplayFast.packedGroup 6 0x62a0bec31102f900f63ae803c806b1c3c01a4037898e00da0afc33102bd020629d808080971d2c02540098b4600220d5c30705c5062e8018e6282fb0df480c415d8a6e320a0acd0a91fb5050e7a9822e826b0c446a4413381ae04be29b902e8233141c08c89d482431d1c1854119821a062408c8543017206a208cc50b13b5045e1bd874d0501044e1e3811881cf08ac7b440e1883a1532051c0cd1f8d009e45b80e701c20d344d48629069a06dc0d982510192034c013819d0145009e08b81b5034e067401388bd0242228c4938923124a0dc4089412186d204840da8953115624ec4a781138a12044a090c369036a227446b88e511da14440894117836e06e4386837b0679038645b80e106b226a2070c0e7116e233c090835f036618140da801f004618a43158133022e246448a83430a221c7c44788fb0eea0e4418280e0822f06d400f802303660a1c45588a511420d0c288871f022e223c3ba8391060a025c10b41218c0a18a431581330242245414388a4824306dc0dc812106b20cf2090c70d0006048408b89190686144438f88fb111e17cc3ba90a520b1045e14388ab11420d0c28885f30e3e416444783051ed5044e22d8e770223099c1348c9c81cf039c45b88cf036a15e422981ea81cf22dc0888133060a039a088c1110266045c1ac89a9036e06cc12880d3022618141c188af025e0d0c4744117822e2272099c1b7036604aa097c1b51ca203b43f4893d12a634e4288906e82570d642b240ed81da3942093cf3b1d89049614782e4822f045c1ad8629135104861b383631235046e34486870ae5045629a8dd481db1f9c69a8891023903ae3ae8f2481cb0d0c6a2871c815306d40d980eb060a02a4341811b0336069418e83170dda086c09380ed11ca04540728121024903b61ae80ec824b0e443f48d3912f623a208ecec51eee372a072c36506c223ca05ac50b0a9902a607288cf01d60c7405a8317060a008c014811d02de239409088c3119222bc1b090390a561f9c3f4809b1a72055c46f80a911b633a47e588e88153119426c80a920ea23b2090c33f0682243208ec19b0237045c44e411980063c3a08bc115051222da08ac0e5119d044e1c28111836a06dc74e410f8a4a0b22076c01f00521222072c0ed03460392076c0ed06ee068c47d88f9050a2282072c31f01c903b6088831f11f203b4089810f016a044418f83150e0a1c2c38681b311fa2424485890711fe0d1c285828f06da2cdc5e7823904861dfc807411387320446076832f1c4d043e076832f0636389a076cd4f11660e54075c5f120b1028e18a80a2816b15fc01180b501ab146405bc533016d028e0da8023005206e41ba80a301a9039e45980e5836a007c01181b301c33b4482c40d5836a06e415c40b78eba156a05ac4db09c60f5a054c53910f9028e83c82fa8143043c2378c4d022e322a04ec27f1cf609e204dcd3703190266383850f0ca502560c48fe4810b132c22e84e68107149c01d408188da058c261407f8a56206a032c5290a0e1dc467440618d861a44030806480fb08ac05f81011b8d01e6072863880cb14e417a40618caa194202dc25b09de0b546a78ebe80b315ec18882930afa15d47ac405786b641ac3168d6d0c3a1612025c6c51e6901262fe8f50808704bc16982910f32057201fc5f9014e045420d845f0c06202a01ec4e30bde1be201dc5070a9900e63ae855c806f118c29384a8806b0ce4385832f00020b1435240178a563dbc2a54011809a0f2c1e285ab0315003e29c86c305e9002602282068007002400186db0021000e01b80350006003c00b85d50002086401c84030b720004229803b07d62f9c0028c150b1e121201dc0010baa086419c833505f602545a1403997aa0fac2018b40806f000c0078017001213142ea801100020cec19783350e161c3419c86db0dce0bec163821904f21d7c01c803716ee15641328aa515462a8454a8a971532142c1a38142806f000419c832f058e00dc4e6403986760cd413c800106720cbc16384c50e161c345e88bb917be2dd4154855915522ac45598a95155e0d9c134850b12f100de00082d9179a30fc5c382a904ca2a5201ac017001e1754001800104322742016c50b0a52126a00bc0090006003c19a83390ba61e5c3dc84b305fa021c32785d30f2e01dc19c83350f72028425982fd010e1754000833b0a0213ec19a84f509fe088413f80fb1dd200dc04b4009805a000c00481b5089616ac00785d50dfe003c001802d001206d422585ab00020ce419782c70b4e1e5c00b803d09f61c2c38684ff0d4e050401a8b13162a1b2c0438f311e9629d45718f411866220c06b8d31205e2c4201ac1410f2e12840da844b0b56169c03b803b00a200e42ef884f10a621546c98d891cc200d45d982a9174900d62688085006a0aa46188b51037e025c0938b6a806b1c2c01a8bf080730004250870b179600d4268873f178100d63458a40802f003c0008bc300062fa4599802d007a00240da85d5065e1c14385870d0672112c3cb85a70b56306c1638c1f002e2c5458987170dfe1b2c3538141010e2c345d58f311e960db41698a7515c608f479c402d807a00240da800f000600b45fc844b106200045e1803f0b1e364c77c81c1002e16941218c1a805b00f4004800f008600045de8077036a112c2ef884f1ad6) (ReplayFast.packedGroup 6 0xaa46e58ec51f522362006c00d06460044030850b0e120b3c44f88b1033a23441438289117e3f8c45c40618a161c240cd82cf1161014606181a8802323ac00683230a521d4c0df830d011e0044192400d801a00f403088ef00a20b6c1858949022e24aa185c7070a1637fc49482cf06150b6e4a581171259014647582db00a20c8e01e88e680a301446ff88f5033622a216dc03d1bfe2524028874911ea3ebc1438916859f0e841cf81790a56225a06ac46d02c6051440340618ea6035470480610c4e24fa030c0d500c20ff449b40619c2a38242d2806081ab106401e839d07420e7c6b881bf1f96085c3a9860501aa1a0c16d847f10321ce421582cf1292056c4a842db9282056c4a342cf88ae0b3c360894c859f056c1e6893282b7191400740518a56014206ac03d011e250c2868938811f141c284893480a305e41cf83a10e0e142c32988370169003601e88e7001a141c28588dd006f06fc4754015859606a2006c03d11ce0e8400686a70029003601e88e70742003400ac4a70ee620e4850400d801a23ac01b88ef0e8a005201bc03d11ce149c25087090ea60d7401e88e70a3a0caa00ac03d11ce149c1d0808f11623e341c082cf1195003600688cb007a239c29383a100a212a40ab82db1162067419188d0801b00dc383803d11ce149c1d0839f05a203541ba856f002a00342b4818902b61cec43c86b280a300f402888e681ab00f419788e6806f1c1c01e88e70a4e0e741d086b111960e2446e80d5118a0d54188835f02a600dc40e87b7090211fc09e868319c10d7e149803d11ce0bf41bf835f11610e2601e88e70b3223141a3838911a20d9c01689790c0a18cc86788b486bf0e841cf835e871300f447387070a4e0e841cf819d06eb22c41afc179112d0c8e2858343064504b61af812c864b0e741d0839f180e301444b432387420e7c0708323064a225a1afc46904890cbe1d085271acd01463b988390a9900461ae85250022043c028880d078a169c0de432b807a0e741d0839f112e301461083f309c900f60d3803c8617067447a403d91a2069401e88d9113e425c14488b885df1d740af86c11bcd0b6616c81c989463ce206ac39d074233a43458816807b035401e88ef0e960bbc47581c9042e1b54322858285df14d4288870709b636340cf88b106ca2384465852f02ae0b62171c3bf077a00646e9403d85c614c40bc8709098a0e741d0839f09be00f433e87e71026220c46e847f09021a0c09e84db039223844758fb919d2012c46588c5060a0d54670403d883200f41ce850d0a2224c44a287591c1242a40d28d0b08b2229a023c0471df50bb61498fde807b067c01e42e3833e22c2170c6830e3e18147b1403d9162138c01e85170ed21d5401e42d982f20e841cf84ed0eca063204cc0931e0d012e1a18e50807b23ac170803d11ba138c014403d86ca0d0c383817907420e7c28782d9013219f444a87a31106063402588ef19ea1c7435386830079012e02583c71196055c47042e1834e234216cc52f05b10b7e1b2856f0ad222543d187e91e7206347588e5085b30f1c47042d781263d3a16ac5350e96156a167c157095220843b28f648487090c0cc42c985260c3c7e18ccb00550b16115832b0532094c7708d4c824f34d44488126857b08ac11e8fb71b610ae611f82568557070c71142a98a22155a011c3d10a3e0f1c1e98003191a105420b8022854f0df46f142a58bde1012148c0710f290a362848556836f1ac413b4027840a06da011c027004508460138210840f009c1034049804e012202bc02700ad0186013806080b3009c02c40c7804e031a140c0270981050e013814284f7009c843426d804e3e52133c0270d250996013901684b7009c170424b804e415a0bec02702f90576013815c848f009c7a94245804e3e42121c0271f1104d601381348483009c75f423f804e33f211ec0270c8508e601386c8845f009c7034217804e390210ac0271c71083e0138e4c841b009c6be40c5804e03120dac0270b0900ae013802a80c7018c75240a993c60a0c4fb4027916602a411b80268317388421a8d1d07ca31e20b7c0cb1f1d057e3258fc0816f224469a8531016e0632080c50b0a9233a205bcccf1e71008e3498210803f040432783d10a6e007c011827d1dce09f426c86cb06fa3a0413f856102be0cb419d82332082224c34985e90dfd008e1e38003004500a628980b68047119428f8138803f083432784d90a6e00a4011801f036a400c0c5827d066a0ddc07d816f1d0211346dd8eae820317c4327820f02021b7433641018be206042f8820f09b2193c35e9059020211941748e4902b904062f8864f0cda041c08085f120b2083c36882118a3e35f469d420f88ca14dc1078711082a147c281420f841a14dc26c8e8107a6083c3278029003e062c0b7420f8a6e13641e883d31d0217c410686930dfe0c5c6c1851f1a750836327846509b20e0c7988109078e3f8c0b48163041a02a4814827f1c7a00ac0f8833704661a4c0a083010b0a0eec1748494841b41c481642098cda17f43374207820603f401590171e6d07ee2f881eb843e011410c41e78d7e0a6c17e41dd88ce04b20e0cdbb016d014e37e80530e0506fe34c8fca837b0d7485f41b9803a00640ba41b7808a337a0d9cd7b088506b6313820a83570cfc0d5418b86fa))) (q (q (ReplayFast.packedGroup 6 0x34e45308a1919d229520a8c543035205447988189020210e46b1432188ba116c59241fd89e211b423d41518a8606a40c4810100460eac6b1816b0326054420b83c70642027c22581fd0be21124302824b0e020c147238a608643150c0d480230326054420283c7082e05ac08080cf02820c842f88ad918910c8606783590df21c0471b8321038a0152202c5430352008c1e3819302a2033c20244178a8606a4011819302a2033c1ac83c7082e061c06782e90cbe112404f80a0882f150c0d48193080b176c05042b98c4a092c261846b047e1a942f186f884870e0c12141018a8606a429d81010a46034c7bf840f05710f66207853b05730ae4236850306730f1c00142b9880a3c3c416800282ff05a40c9822f1c361ffa080c1011e7e150c0d4817f02c60f620bfc1011e7e147c2328543035214ec0bf819906620cd4281841707a600ac106813a82ff040479f851f08ca150c0d480ff020a0914106813b067204e2080c54303520eac0bf816b1fc604020a8c16902c6386c0a841e7819e08ba0bfc3ab0a8606a4798817f10460406212810082ff0eac080854303523cc41d5842502fe065c36580cf1e620d641e881e703ae0c0c19b829b0571079e224831703ce08fa0bfc54303523cc429d824502fe04065168a0b020228d20bfc46d084a0f1c22682990006140c0bf813a82a3058c1ac822f02a202fc0c384f3015d112e115838680af0f4402b4425884a10d2180c46b0601112606781c504a90e1e1ac838688870cfc83343fd817e0ff221fc6291a9910f67fc83d1047e050c2f489808027224479c8d350aa225ec837804b0ce21644799801288730a1c5034435850e27d2212cb2d087210d45258425143d10e614389fe886b155c41b82871a7233a45024425860e1a2c0724101945e116c294810108470f1c14b43d9848a05a41c8c22f0627386c1c842f38a52296a161c115073a0f64292875b1b9e0b0c087843906250b0e08a839d0eb6385429282f305860c4e4eb875b06a2414c18944219c2a085c37686490cd91076323866c86270d443ad8313063e17c463084f6880b36cc6ba440380420f5a039c07304f10af63a9835b0c5207a4316869105790ffe28484cd074a152c211842e873b0ffc518839d12d10ffe1d5811487fb033c01542d988d20b62020c33f00810fce32b864d070a17c43a48f670e7a1aec11f43e18c0a0f2e7d2906e849301fc69a88350a56142412442f58e9e0bd21e0c3cb07c10e7e285854f1aca34c21c7c52b0eee01fa08ac11514b10bbe327803885ab0b54177411592d20aa41e08115148e0a1c50080e7073904561cf89bf0a220d0c14489ed050e280408a8a5b0a62275c8328a231f4a3f3c83786830c0a1d7464b85f11426199c183838e87db17c437d43e98c7221841f143238e1e36e208dc32307850036006811a87cf00342824013801a004a1f1c00d0cfd0f86006868087b7003475d43cd801a15ca1e5c00d0abd0f0651881a705510eee1a682ce8763000c09c42d58a2a138c16a411f9d8a1ca408f43af89c607021d0c31720910a961d884e105490e363158f9285530e34154896914620e7e1438a011fc60e7614489ec873328f42668a4e872b0dfc1ca8874839b183c059888b111a1ce43b181cd08610e561328ddd0723105c7f4438f8c663ef21c6c19d05510e263af821285530aa40d442e185c21c72100c00d06920dcc285854f1cee20d441b88911a723ce455e871f0ce216ec2c8860904010d7e06b815e865f1d2417a42a9855209d452d42a994ae0cbc4b4835f04560ddc0738389137e406c41a82a88713039c1bb822b14f62cbc80d883505190d7e197896906be26fc5008f751a6a20d484b82a98552291a1afc96914f62c1c7ba8d35106a0a3484b8b2e865f0d3c1af832e86eb217c43d435f8ebe414c4eb432f92d227b41428a00865708fc16243258a4a0bca12fc7a30f4a158c3e9825e86470074238430b89be03aa039c13700e50786285802d03c225e2039c07302e90bd61cb864b0d761b0411f81430bd2199216ec3730e1205e469a889105ba1dfa16fc293061e1faa16dc5431d190b660a38d76859f1d7c782402989be00a2060c4c50181090613386fb0bd2410c0da405b8e161d0c78f83570d3613c427786210c2e016c120833106020bd4322821484b708c4132408f88ca41d2029c12d1cc900f61ac80c9030d00de29d822f0331003601e800d11cd00462f7870104b6377a006c00d002200dc475805311ba133404788d480a7014c46e40c189f23d32047c3cd042d018606080d1005500de008803680a7131c47040118022003402988ef116206740cd88d1113e0a1c79388be80a7142c38384c507420e7c0bc852b0cfa1f9c441806100963f3c182868311de1d2438180530bde2352030c189007a01840d4827511dd01860d188d080230034008819b033a018444f88d108b6023c46c4011801a0044167817911610b3e294850b0e0e0e841cf8653112a22c41b982d88023238425085290a161c1c00683a10ad215b41cf80610022227c0cd81a3116223440bc83730686194c44a87a305be1cd4762887f10e50046008845b033a2364468808fa12e3ed458e40618a52142c38384c507420e7c2a788350cfa05e4458819d11a203e42f888b4802314a4285870707420e7c45881790cfa194c41a88950f46) (ReplayFast.packedGroup 6 0x16e3a2805a82b71d240ad404787ee011a02cc37d00b1026e1b2809a83eb00bc06e83c703ea09ec6ff84571656094428489fb1372290452181790a56030431e85971f9e41bc20d80230ca611d451d427b87a2085a0fac02f01ba116c0cd81f484b3024c056425186c60d9c1b28a7284970d8c2cb41f580362564141895a83cf142c1a180e083c30d8c1b38b02831b0d0c0f040c18a5622543d188371e72372c8188ec50a9a1a9c319815301ae0302098cd3113c9037e1e8821481bb28b40178457009f0f1c515402f809e12846ff802f01ba037c0508a05140e26c41b385291eda423c2a78835106e210469a8d390eea063402f801281bf037401780df06ca14ac4fe85090a9e20d44208d350eea06340a98fcd13ea0cfc2218e5113ee0c1477289c903ea085a06fc02f009e26c206ec02f13f1010e1d483a7078100be6ff804f005e010c284850700462912021c4a1026214ac021854f106a037c098852b0a9e0a0c41a83ab01b9049e0938834826327142948f6d0a9e18cc41b8d39050626bc0f389c320de181486789ac81bf049c53040dd824e27ca017cdff009e29dc51688cd146e26dc29b85090e120dc473b826f02f2153c02a86330c6a18dc41a88371076035c06f80dd078e34d4393872b09763d34515818d1e82101c2628653026219d426c8a2f074a10ac21683f107de00bc2c483c080870d94295854f106a34d40c688410eea20dc69c908f01be05e438383430e3a012c13087e30ce60a8c0214209850626ba0c5c983131a062c4c84203850e356a0ffc28313e107f61cf8d310c1e13ac41341ef945a28d41cf89e483d30a144f2404f809e07a40cd801b02fd013e0cd801b03d2013c6ad41e98336013c4b041e78c521d4c335418b8a520e7a0bfcb1d12b505ee14189f282b3325c4d640f181e209b2027c1590036013a0acc01b1639050e4b6896f12b2427c4b2409f9ff21a7c0da404f93ca009614289f88037013c1dd8025009e006c327857904560ddc1a6839b02863de42e3866c80af08ac04f401b804a006c003c3c707a214dc26c84650a3e05ec13384950932001c34685a100ad006e00d804f069a0e2418d833106663eac7b48ffb0879006e0c5804f064a006c0b48159110a25bc4ad81e70a9a20d441b8d39024e05fa0f3c01b032b0f1c159418b833a013a0bfc17f12e905ee388902282b3045c02741439e5608ac10181ef1b363d2c1fe829d047d027e0fb833d053607e4195409793623ce4503406987f20fec1da405787a219bc104824b04ce1be2012c75f009d006e027801b0eae149402b401ba12e0f1c0ac9097009e1d7c1dd819d022e0d3400d903707360ccc19a802508ca136428f83d1191a105421b826702f612546ca8250804b425c59680250be20e1c0f4809700d2050c0ca84c50316027c22e81e7138626cc4e28065137907a62f883b483cf14ac1fa807e832b19dc0ff418b93fe27d450380651409027e5068a431482019451d4025939627544ee89db15ea019200dc04f063e0eec011801b0c9e3b9c2bc401b809e0c7c3af809f212e067400d83bf004a1bdc0c589d0804b013c18f809f0a6e0eec3af834d032a009415c83d31bc9065657a84fc82db27fc26689fa82d7336c6ba415184ae16a412840cf83ee05b477240a18a161424580401b819e006c05041438bd641a2085c34300dd034e34f85e90e050206314862d03d21a440a182470bc6199a038cd3511223b147df8dca80ab14ac78c404f9bfe0eac02a896f0a86013c0d4406f86ce20d47d18840809f008c02a896d02a206541e3805501a6042c1ac834300de05ac36588231c86020415984f100e200b41fe860503fa0954027818682d70154069810b032a05441e3834306ce14a415980e1039e079a037c34306ce14a41ac84c504ee00b407086a70c0a0c140e781e7104605ac7ef82ff00de0cdc14c83fd04ad079e4cb80651325073e183895c82a301540ca852901a6042c4cd83c71332115c2a788371a72008c0a8419986220bb20cac0d3078e05668038159087905fe4b98ce912e105464ce899f19d22652069c543035214ec7bf80d30a460f1c001815082d3142c28389aa82a3103c0a541018826083202ac543035214ec02a80d30202035471a817f1ec23dfc29183591ff205440cc833302d21ffc13683cf07aa0f0c70b861f0822111a0a8c10100aa38d42a181a901aa09120a5c4411e3a111202ac5430352040406a8055017e033c1e9802a80ab05441c885430352040406a853b06b2052c0ca84dd03ce056412c824501fe073c02a809f0592021c53642598486112c0e7809f00a905661ac8e3702b1079e26e853b033205a41de843c832b0d640a5818709e2150c0d4810102a2035429d84c3032a09140e781e7066e092c12c41958a760d640c384f1098613cc0cc8331066602bc0ca81e786b2073c7f786d70599052e2a181a9020203540a582450a8606a429d81510202052c0cc83331b8e06520e8c0011fe106561e9827a82d30ccc0e8825082a3150c08081a90326054406a819303ce0d640c384f302d206540e78359030e13d47fc83d11fda0cdc166869f1ee105a60b4822f1c3602ba0a8c14b02a1079e05f81e68723401c08041638a161424525410182023dfc06985230a860f640d4415182d2058c1c841018202008c1d58151098a137419084e7106e)) (q (ReplayFast.packedGroup 6 0x8e41f640699f7602e40e9869b063607d42f8870300d213920e8c1f12051015e1bf83590456015a0a8c35306fe0c441498ce1206a0b1c7d68fab03a208e40a841cb8f52226429641c38d42411a0dad0891c2105de34181678c0a325a0b2c7490c9a0fcc6e28fb0818b1c341c28d4704560d4c1758cb901de031473a8f8282c3032418781c31a96175c116826d011207cc672415d8ea61a8a0a8cddd04990526058841f079d022e28f80c906b2022a082c31703da07ec10387a704b6412202bc0570646189411f823d1fd502fe188829306fe36bc7f7816702c20994122831280af08ac1bf83591a9a10a405f8057067a09e408182c481ff3cfc1ca8193020a03fc122820d1951022e79f8187028e00dc1068e1b1a2500de07a802f811604a200fc70105fa0bec2f885e31f2d004e0178183005e004c52683b5002600dc5168151002600dc51681631496007c50f83430a5200bc0ae8a45033626ec0378fa50076153c8378ce9029218145078a391ff217bc3348633047a3ef418289d301263d7a0aec01302ba27a401b8a2d02c6292c00f8a1f06860d9c384819b200e26ec50781791f4a110c147906f0fce08ec3bf415d802600dc51681631496007c50f8343005e066c1d683e11375007e0098037145a007c0a8c01b12ca04ae14489e8803f004c525802f003e291402c8a0f00ca1334067ca39077a274a00fc01f005d0166365837d06aa0c4402c82931ff2061406786b9036a05940be900d03aa00ac163823103a1037e118832d0a3e061c1c780f3041902763ab8432806f00bc1bb801307f6274a009c0df0026115c22d83c712c5004e009802f013a00bc00990710212037c01b812b033a0a2405981fd146a085c1fc89ce825714244b785290a9e0e7c4208775033a04ac4b040378c9e41c4084801b12b2278c4f9828d10821dd40ce89e5088627844e3831d006d04ae1a08289039625b44af83071f9a257206fc19b0025027632d81090a8100de1c1827f1c7a0cdc7e180368047024c0944013802602744db80230036255414489ae8047008c0c1802e8047004c017809d076a271429489c301be26bc011839e81bf26dc0118237068614a408688ad0a12097415b8f6d0a9e16ec41b8d390e3a1c7c338860b0c0e0f6c3e5828a813b045c00989c50a52068c00d8955135e116c059850907aa270c3ad85251c2a38242a78605106e1c9c21884070a6e19e406f402388ae0aca009c02f0306008c78d80230a1200bc0098a3706ca0c7c02a809d01ae29844ee83f9042d027629585090a9e0e7c41b89f31a7241bc30283ac802700bc1da801308ae0bb404e832b02a10276017801308ae0bb4284822b013a03241d6812b0c0a0574441906f009d057669a8891203604741398129040a0fc20a8c3c713cd004e1b9802f0a561424250854f1cee09bc02a8835106e21043538d351a721dd4818805f02ee05440f7801313e2289c1a0806e82a31284284852b0a9e0dcc73b826f00aa20d469a903100be21043ba88371a72035c35386331af20eb40a883310c0a05740098a2708860f0450b415d81ae28d438c8683060205720bbcd352062054c295869d030a40fc0f7817707dd008e0178377042a074c3af83f500460d4421090368047006c29583fd003614ac284802f080a008c2a7839f106a285c51383451fb910164ac89f113c2278c14683471fba20d21fec96f14c227cc1eac45b073d008e22d8022842b00bc1bb82151f76134c15c4215805e1d7c10a83d487f70d3c82a43f98c9240721fac34f1e090fc64488d351dce04721f7c30503950f66327855d077d0f5629b864f1a5a19b433584150bd218c20a8c359045603240a8412b845604aa1e7cd25021d0f0678883bf81f6409a1dec31703da024c82543b5842e1d4c3249024813b0df41ac822b013a34cc09580ef0753000402b43a7910634c21c8c34115e102761be8359045603241d6832302a202721c7c37d04fa38f40fb820c870f3ca40e8812a853b032414e4185862206121adc0fb1c3d062e1be818a859b42443d142b981f640aa10ac377031708ac70241438d363fe428d831b03ea08542f886c70df500be0a189fd028600bc15c850703150ae60a182cd12ca00bc13d838f08ba0f1c51c427b833a26ea0c5c163017229120a1c2cd028600bc0c58275078e0ae20c5c2cd0316050c22d827b004725b41a4860f004600b218ac31509a90cae2848d311a720304159418b8286116c166818a863f115c1e38a4285db0f1c52042b3878e26e20fec50903f907360ce89c28317006c4ac4143859a006c13d8509005e050c0c5811705662c2c18f81cd15bd0ace017827b059a006c0a1818b051a20dc69c82ec831709d40c5898e82871424166802f0286008c1c7801b033a0c82011c3c700460aca0a1c02f033a00bc13a82cd003614240a1838f06430a144d74143859a006c13d8142863f2c2c6988ade85db281469889de859b068c01742c9938634c44d742bf9a62276a0fac75b06a21a6c78f8fc904260c6c198900483c3290c2668a5481bb0a144f9402f878e0afc06e81f51bfe078415e802f02c627f452689bb1472008c0a48596857f00bc0fa83c7147211740cd8964857b1d4c10b864720490ae619089a483eb10640fa41d1857e0742041c4c70105077638781dc853b0d6c21f429b9f920af2128c01b0585) (ReplayFast.packedGroup 6 0x56c00785ef0c7e027c37c40978a1626c429583651176150c05a81e720fe20d441b8d35112234e40f8897b0d06164405f8a07012e25e433885bb0bee0f6c1ba40bf860a1d2400f89f71eca28044e486c307d902ae0098a0103fa3ee42cc89f6813b07f41e3816c80db0bdc0d4401f8e92038c00f40538c0a05ba024c43b1f523962023c521013900860108047042a27d2023c02101ca27e2010c02101ca06745054025843207ac036401189ba0042010cfd3033603947e68215146e0dc451a850b12c2011c08a8021145a009422d89e504de1a9c35880bf1435008602380210a8617042658a69145500861b88020808f004c7fc80d51c6a0122010c9790c66014c2918e3506aa14fc20782291ffa350c01081451d16061c0cb8193027613fc19e80ab10ae199402380ac80a738d453480030a7e014a114c2451ff9012629d8048844f217450d422588ba152a10ac3790711081e2638a5483fb27fc2638a0083bf191c20781dd048e083c1db900083ab138417040e5833603920ccc6b104dd053e1a1839081db1a840a782a081cb0394076415180b63f240bd8a0681db03b40a8895b12ba3f2410141519f9a10d2076c96d050e2812024c24503be3994311804881cb0394389854301da27d44ad81990552075441b8d3912f61a0c0a88b1c83ab020c2cc89fe81db0a1c4ae81d5106e34e44bd868301d907562a1871303320aa404189670d4203b60a8820281cb03944fb828712bd03967e981d50a161c4c2a180ed12b6281c45d852901ca0c144e482071e5e153c0fe845d0d4227ec4ff83c7098e0aa2103c83511222174102c251163907f62f8895b0a163cbc26286ff05562c72072c52906c20d0c2858e47207203947de85910fce17dc44890cd0ce21abc1f440ed83f6080c285825110ba225444d8d390eea0a1c076895683bf148c70583d300c107564fa828712b9073e14489e083670f1c50640a3819a18ac0d980a28397289452f86b114ad071e1b9853102f21c1c39a8451112a070611d8562827b148c09e41bb81f608f413e40e98a42189c07441b18c9e12f20d7c4b90441031e29b9015018d06ae29b807083230a0c550417f82ae32ec7b2413d827a0b2a0a5c3b9088104fe29e80fb072504f629b80cb081e0f1c0a5411f8ea6075208ec0f5005502c62f681c7044102963d08f64810308b46894067835e06c43bf40318e923632014c317054d009e1488454800f009c0d38006804f001c0188027014a00a417789d28073072c7b24029845630dc7f1864f00521d7417781c10cd619b430286f713b61444040906f110626b44488d35203640fc08e8273204d00a6327822b01f6381413e837d05de3b9a013c007004e28b44fe81a500cd009e0038031004e27e40d28029033e26da014c18912c230dc51a8511065e00a41d781c1146e28bc51584c509b63dd41d2839d0f46118c3db848108fe04f4341868b139e0a845054027800e00c40138039139200e40584081865e277201cc0390102067c4d8408180720a1c0cf89548073047c61b813f140a14443ae8f21007218143198080827f0a1c3ae8c3712da14441a1863d0e3e1814790411f823e0bd4503411f850e0bd44b740ed86861c7c38e90390c0a1a0c64b81ce81630a1c4ab408185e241ba018c00700620204052c2ef139d020604082ef138d02060d2828905de255a03dc28912dd00c6013803080cf0a1c4b240319b0e080c0bf4027834a001a006c28313c100264f882831409001e004800d000e0d343af905313b1001e004819d1492009c52e85110e0e280c004800d069a238c4e0817906de019c4b5831901b628541a3827514be14c47ba87a30f4a1ea43e88d390fa622643af83f5144a0a3c2b18223044a089c0408007078e294451f868b08b21c84302860b04ae094c05881bb023e0abc131807b006204fc39b83e70d5e1aac1e64081944a27041b78a571f161ac40c8826b05cd019e0d18008804f0024192800d801200341bb83fb13b100364f78a0300120a1483e4009949228cc0048027144a019c14d816514ba297c0068fe3138100361a18511046e238c7d2906f1f9e1814303800d142a0c6469e80c912d500361a1825d060e110c07687e703be34d416e81ab1d8a029435782290019019e51989ef00ce066c144896a80cf27bc0138a25146629244e0808114be019c047c34114f902066b98008804f0024013810513b1009e0048d2f14be2704013906513b1009e4e080091a5e297c52489ef004e019e0338a5c804f34c4013888280cf0ed400440279a6a40c4762815301ae0e844ec40099492280c0408a5d001228cc0cd828712d50026519851114062704004828313de019c50a832f14be18f48378fcf0c0a1a0c0134067944a27040338a5f0c7a110c7dc8ce90fce295c52884d9011d019e141832f13dd00264e085111466280c14189ef1fb2297c31e906f1f9e18143418009142a009e64b89d8801328cc4e085111fb2297c143896b050627bc31e906f0c0a0a7c6748a5106b203240458f3f0a3e061c12a8257028e0cdc1998e1b01ea04a4033802700120c0c17c86dd0cdd02063a98a3301020a0c4f741fb850e25ba0faca5903e729847dc8a2683e3142c83741ef8346045200fc74905260e043628dc514de0c4478a863f0c8a0904272801e83ab0d5c34d8f1f06220a4c3108617200a)))) (q (q (q (ReplayFast.packedGroup 6 0x131c4f5828912cd01be1038a5a808b131c03b402b937a131c4df4015853e00440e980590a86007c0378297002a051471a802b099a27ac14480d512cd00ae4f3828912c60114065802b01e604a404489d080df074c01781a880b3150c00f829f0022074c036829f0022034c14f8011003e074c02c80bf01d22a4c20c80bd021201bc52a8a3714b6027c4f9406f8e0e153441b8d39106a34d414f801106e6241481886a702a60614056834303e225ec03785911446029e0bc854d106a34d441b837312f22414762903103b217dc2dd86a9094a0f8c44b80a7081902f60748a93053e004400f81d300b202fc2a688351386298405e80f680b303a4549829f0022074c00f818300b203dc383810902f214ac02d854d1c5a20dc69c8117146e27cc514814f01de079a08bc05b009104264d789c5136e0d2401683670c0a25e44d68633219d03de4e189f1146a2984513834100de3cba017c045002a032c13680f3005d03be0f882d3038103b62a1805081a71d241c2864d1bae039205fc52712ee04fc1ce40bd86fa0a4c2d640af802602fc52340ad81a628c2039ca1f13c634c4513405d859226ea02dc36506d6286a022c23101de104c05e80ae807f017411a81e2803f007c14f8011008a04d411580ed1001007e00f831d0622016a00fc045007e0a7c00886a1003e03dc85e8e10803f01142cc829f00223cc414f8011008a00fc00986a10706007c714404583360a7c0088d81053e00440228105063a00fc0098383065a0cec118864f1e6207447bd81b902ea3f348598fd10d3e01ca022c29f00220e0c05681091b020ac40918337065a0112056c29f002202b4188902c815b0a7c0088109053e00440918fe30c9e360405681170cd9048e14f801107061a7c34a823d205a09fc119817c80e71a541608072808b01148534117866e0cb4071d0b51f0903761138a36812f131c2658a3a80e70ad4449405b853e40b4008403f853e3ed4008401f866e01ca008c01f0022003c0108097034600fc1a582cf00ee020c41a8d351122016c4da885d138902de2638a44816b290c7dc8a1c80ef01a44de405b9eca01fc4af403f8ebe0c6c1a5901106620e6a00fc0770022003c05a805b0b3200440078077016a008402d8543036a003c0088077016a007c0bd8fb901c5007e010800f002201dc05a805b0a8606d40088021001e01dc05a8543003e016c0ae8749016e037426584c5094205cc2a18e111e5a06a40918461007e038e14189e2807f142c38381790a4e3d940ab87a303ca326469c8653007e41ba05bc283036a27c202dc05b01c602dc2858287022e131426384cb040e01a44b38a3b0c7a0c442f78fcf0d061c0c056809313a9045e143850b06c638b42cb828302ae25bc4ee89f302c228a205bca53016e2982071c05b1f92047c0348151016f049c041405b8a4e150c02d801f0e9202dc285834301ba131426384cb144228ec7b281570bde1e8c04d8d39060a402c7e740dd8a160d8c716828302ae0cbc4f140b78942367c5298507016d02d600780770022008405a89c501ba26f4350815d1386038c26589b90bde0a0c4d7828712aa26b418e82d681c70d0c01682830c0a26b464b89ae81bb141c04188371a720a0c4d78fc9138641bc7e786050d06056205ac02100ee0044293800f00b61d244e180dd137a1a8405a84cb137217bc0e1831d135902d628580b5106e0a0c69c89ad135e059c83740dd8a16020c41b8d39050641bc7e789ad02ee26ba05bc3631c5a055c7ec8a2680ef003c01089b7002212842a180770996170451580b7146e3ee42cc8a1a816f17bc3a481c3063a273a03bc36f01ba28d428585270942150c2a68e2d110e20d40ab896114360c4400f8a37052a02dc319807703ae1e5c7458093015a19b206ecfc9023e016c069ca1b1f7228da00ac355002903362fa8220818726dc7b28a1a817f287c7dc8a4c80d328847dc8a54803703341c64011817e00440f785430eb601a2008c0110036068c05f401b803602fa038c40f0a6e3c5c1e88047841e382a00dc0130186003c29582750a6e044c00d8169032a153441a807112dd006e13a852b10361ea444c80130036011c7fc875f0c660392023cdcb01b9004605f800f00421d7c0098047022e0c6c1a58213066204f400889c501c6131409d80d30d423e142f8870281c7004c7fc80e50c66038c14a40e58cd619b42f1820e81c7401c07140bf801e02fc1ce80e51461056e325866c81cb0a0c4f68f1113ad02fe009800f01ca02fc51840f58e9203d205fd097017d03d60af864b072e1b0407a86bb1d16083c33241438a4605bc065816a81cb0084072413d86660ca461a8250827726e426689bc81cb3c6c06ac33901a9038e285850714f103561aa813c817f0a0c4f640ab899a089204fc365068614ac0bc850b0e0e131c04181e71c5a20d441b815702aa34e4184897b03e21f5c342823b0b5d027622b83fe801f003c4fa4069828601a2007c00f004226c413a8a070ebe02745008fb9057627da04ec275140e1d7c0a18a05034614ac45d895b0036277c10083c708ba27ea04bc37b0e9a084a007c021136227e47e68a05012e003c50380ab13f23f3450280970a8601b404e400f93f23f3450280971362150c00f89f7001e401c708806d035228044fe80c91eca0b344ef400f8e9213140fe816d0d86) (ReplayFast.packedGroup 6 0x271a029c031002a26d400d89ac804b00c40048015138607cc4ed801b81ce17c40f683170432009425c820a801300c4004801b140e00be84b817a8037038c28584a10062006c01789ff0c7a014c837402f8a160cfc018802f00da18f4125828303aa132c4f3406d8a160cfc29380310832277c05a9085013227ea017d0970061006e4d889bd0412005401880a3003617c4017810a801300c484b8008807f0c34018403d868e03ca018c1a3006204c401e813f0312192c15e8a351b8a0cbc06187a1008900c601e8d73007a004c0188a0105060cbc4f64031802a00f4018800f05060cbc4f04031827e00f4295833f00b200fc29e8031015100fe197803d807a01b451b813f0a56004c52d801514320cfc02c8a29149a01cc4f983b514c200fc52183bd13b901ce09f852b0026296c00a8a19067e01640c58a2880db00540368a0b026228b409f8081146a0d1c044806d027e04c47dc8a1b031600f2036c03d002a04fc29580130102047c0368a0f148e02bc19f80ad106a153426580ce80db020408f803d002a04fc009806d1426285c7dc83431412022c05683a713c101b6040811f007a04fc009807314b201dc036835b13ad01de09f801303160eb45118605026901ce19f8081023e00f409f852b1f72022c03c807700e603dc2a64079827e14ac19f811f021a01e4009835b013602b444182be815b029c81f830501c1026e1be8e050466193c07d84bb036207dc32c82e913d63a2c133838f01be2a140c0408b8102047c01e813f03160eb40f98605017a41ba040c3b5007b005409f8013057a00f45268a5b140e28dc50c8a610506038c07a89f314aa115c0458a42807b0af408f813f01aa00540408a2d0262282c4fc8a3501c60d1c517803d0113279405f8044807b147c51680131e7e022c01e8a2b028e115c08e80cd1ced020615e811f002a04fc009808113fa283c5238a4b0506038c12589e9148a132c0458a3881030af409f8015002605140408a1314b20a0c31e80f513da33a422b8a4f011628f2040c13f057a051408f80150a560434141808113c202b403c84571422022c5064081857a047c09f81450506005419f80ad0496115c26280a70fce3944182808113ce271c2f780930135020626284570026150c04080970b9a024c05840818102032428f808b007a274410680891d59051609f8013001e2804502833f01c627fc0a280f313bd051628f80c9007a3cfc0a38081023a04a4035820c827f068c0cd813f136205146b989c4828b066c09f89b1002a26cc4db8013137e26ec04789b503160ed44d789c3007e26e41de89ac827f066c4db813f138a0a0c19789ae827f066c4dd8509002a26cc4db8013137e0af44e1828301c626bc4de80c906b2022c28f8f3f030e00bc4dc8147052a115c08e80cc827b28bc0718a34822328044fc8a07011e27da066c797022102c605880cd1aba07141e2413586860f2a08ec081023903d6285870706ca14ac0bc833f211e153c13088371082158c69c87751f9e0a8c728403f8a4e03d200fc4c7003d00ce019803e8157141c0554131802628c2096c53f0259049e0098a46824737fc16a40d586ca0352090d0c1000d00ae1a8802a823f058c00340bb801e2bca008c29f0021020605d8080822f14c4100410b86ce0632084c36904bd03e63a9842081ef029c44140f588ae132c27440e18a520382079c0bf1a6101e6384836502f2020c23184c7106a19f42cb907f12f209dc71684090816017c2dd807881df17ec31c857110c903a61ae8120813f027c071c271010503861b380e081ab0dcc1b78afe81a737fc07a40a5912a1e8c41b80a50a99031614783271ec902fe30780bd9106029c01640b58e12132c03740ada11e09a47b640a79a6a2244052c1c9206101661838058813706bc6ae408f90ba154c2214077906a20dc4488d3910ba01ca037c02d0c1a029a021c043085d016e2078d2c80b3055c04d402b8eb640da00fc5070106118c3ed4015802a0a7c008805d003e0df41158386803f017400a8353053e0044115801f0a8601dc0478c35018a004c0b18977036a0eb4302802b00b602b40fa8e4706861c7c441888d1a6a22443b185510a9a20f479c806e8057004c4df89b700560162047c015053e004414e805c80ef0a7c0e9801080bb007c14f80110a86074c0d44059938a06dc4da4015853e00446b98014808b04c45164015808a1664022815d053e00440e980150026007c02c84c500ee132c02e81f5015e02b405a808f13e628a40528d30811f17bc14f801101f23ee422d895f0c9e0efc12c83d880bb01744e28ff5136901de00989bf148e296c52c806d1461016600a804502ba058c009801f12ee01642a689c514b610045144045853e00446b980152182004c00f829f0022074c02289c5146e296c4f9806f14aa0d9404f8e2d14c2055c08f8a28808b0a7c00881d3002a004c00f90c10a8601642e0802b06aa3f346cf804506fa0a4c18882df0d7205f480280e303010116009802b015e0114036c9ed011e288a02cc29f0022074c00a8013003e25dc2a68835106e224469c8fcd00ba0dcc7168f3902a61a9c0c280ad00e6042c0fa4015853e00440e9801f0a8601b400a402f937e132c4dc401580b20a7c00881d3003e150c00a8077005e025c1cc407780b20054074829f0022074c2a185c1022a)) (q (ReplayFast.packedGroup 6 0x3ec6ba8025003e0fdc0944017802a04f450540118022005c0108017069e02244b78fb9059e257a010c19d12a9005e008808912de258402e8009011e257c00b8955020a255a00bc03b12da2584285808912de00fc4ac802112ce128402e833f007a34e46988965002e01ba01fc9610042259c044896f00ba023c4af803f01fe255201fc08912de0174047895f001241944ab403b807625a418680128077258401081bf12cd0086044896f00ba023c4af8367067e002428384c701c209dc4bc83050d4e18cc15389568023002432789690026003629b8ce3020e0042004c00d03360024010808912b600fc4ff819d007627e408880ff163900fe006819d001200340cd895b13f208140068021001227e40718a0507562c72017c53f07a60046291840f067240541e8850300c211ac023400f83ba077c0724009801a0674004810d001e0034010802f002200fc1618113050e010e517842300c900fe006802f007e103c291853f03be01b47fe8003025a03440a5403f801a008400880e3007e0022017c00d00120434007802100260e74008850b01c600fc02180ff005d010e1b88287021a004c1ce8a2d00be286a01fc287145d00460048011005f0a1c0f4401180120eac1438a3480130044006819b12c200241288202801300340cd800f004200240718967011e257c07f8202802f01b41d94009801a0674006819b00120b0c009830d12d90026004896d075635a2008c19d0019003e0068089033607ec0c480891ac5003600b800d001e004401780310012044c4df402f936626f401f89c300ce01944df83c70275003e04e800d802e0034017804300122804018850b001e044c060824f13fd010e0068017007e2812017c08b001b00bc02180170012012c00881a3001a282a025c3470062142c0d1816f0c0a1c7c69c863d018228c2017c0170112068c51b802f0061010e00b80430062032c0048031022601c2021c0170022010c0048031019601c4025909703fd01c68268a588087002401885230196068c51a8a311aea103c29b870b021e40546d94017802e010c4d8405f88b60662024c9b3137a0f1c09d80648087005c021804906420dc4128805f0a16425c4dd845b04de1ac44da8287077626da033c9bd01c626ca02fc3ab1385012600b809c8087005c4aa403d8a56029200bc049002e00f402f895b0086003c295808b00ce10640368a050a160d1c4fd80b513bd017e01e854304a2017c7dc81a9077627da033c373001e02844fe8a05051a00b61a387090a5605e441a88371122029c0338d390e6a1ccc016871d0d5a1aa4022c5f70d120fa201ec0170086012400b8071007a01fc06d8d35106a02140418c330d4e0114036807f1a6a20d4042828513cd011603f87a31a72092404480af1472292c2708287062a0112041c089013e01b4521403d80e200542508049002e257401e841900da0ecc048896d12b20d1c037403d813e25b44b2803d12b101c60448f1b077601c41249097015d01c678d83bb212e027c7dc895e80bf425c04f4049837e005a021c2c30077044c0094017802e010c024803b00be27fc007841901360b0c5028ce90356220a02fc017008600ec1b980490a4614ac03f87a911321cd4319801100be020c161840f0a6e0ce483680708107036c61986a700fe1ea444c885d14a6142c1438887145e131404b83151441017e03f8d35106a1e8c69c852b010602ac16182ed19d206ca01dc089140e022403f8d35106a29542958089010600ec16183c703c101260098115009202640074049802602a408a4043802e017c048804312d20dcc0b481950091010e00a804280bf004c08a80110087259c4ae80e312d9005e07680130a5605e41618121013e1c241b980a3015227f44ff88bb08b60a342638463042e35c473b826f00aa005c41b88970b6618142fd86a900be03640aa87270f6e052402140a98242092405b88868147048404f837300260b0c4b3895b098e0a541348e58813f02245268a07049225ba04ec0891389026e1b987090a5605e428384c708c6241472c8979112e1ab406c80ee813327fc0718a04812302244b7408b940e022604480d3006102267e982751e35017602e895c810328b451780b3013a0f2451540798a4e0bca03bc64f00ee11ac0724077825e193c415866d0c460a0409c40738bde0242036c2a509c20b6403580611bc2040481e405384d6014a02cc1790189014e147836b02fd012e290870b209a103c1e980c6804b03ec097401f8f2e06c200dcf6502ae05e419f8307051e0422004c1a3002a00c40048a0b00362864074819b142e26cc1af83650686142c00a85270062063c83f87a30996131c69c801f1419006e00a8009141600c42938419001a039c4f08341033626cc7dc8a090036285c28580b5015a027c5068883003f0754508401b8062032c00a8627035a06f408783a30d06124c00f8a10801b00c400a800f212e0032004c03101a6066c0188527083200fc0048a37136e28d4285834701c628bc84b89e5016a01bc51580a711060752004c03f033600542938031067e0024012804b138a0164514801b13b9012e285833f002a00c42938419011e014c03680b500de029c3f38883009641bc4bd86050546071c03986330b0101ce50e801b13a101be28587070a4e01ba036c08f0062039c00a89e30036) (ReplayFast.packedGroup 6 0x1244418ce902260112024c0510062002c01f83471a6a0b747628f750446035c045804880a30624003810d00a101be086807920e500be017800880c306740cd8043002e001c1449097009d010605d8283008101560cd819d033e01bc00b403d998a02146614029810600b463a402186fa1e5c30d8e30803700a401040118c56001a007c07d008500260d3803d0036002401d819d1f72014a004c3bb034600240d380070ebe0044029853f001d004601e875f07ea00ec02780b900620d2400d870900fe00fc14782e500220c1403880488013069c027803d008a06741a7805300361cb43af8f0500aa002400d8373002e01842318073010212aa030c2850091016e396805a80670ab4019405b80b6006c09180068037016c00d804f1ae609d402482830085006e02d808f02ca001c21380310e0e37fc01e805300923e84194833306f60e04021803b003600fc61a8060811f3f4c02d407b89c603aa02dc00700b6425c4f9405b811e28dc03d808f146e016c1418a0680b700e402d8006811f069c01c408b8c9e21aa037c06f163e273a044c5cb1e0100b61f2802c810b0f7c016408387ba00b2040c4c90059019e1f5802c80bf0bdc033405780be013a014c057005101fe0d1806080cb00b43ca806480b714cc02d407d80760c1c01f4079800e01e47da804880f3005c1438042805b00b40d38a2b00fa279c144807880fb00b44e8875d0be24174003407992c60694016406580ca01e465783eb196101e61f283df196901de0eb82ff05f601d409b8170801b1454207800c80e30d3c81b406f9f6a001a017c02f000d01b684b800680d317d472740679c6a050a032cc5318aa0f7462b40618016005a02fc283009101661aa82ca801300240e540578012064202ac0091f15014e00489c0809f00244f7404b801229c2024c0091405011e0048afa808b00245284043801228ca020c00915cd00fe0048a14807b002452b403b8012289201cc00914bd00c60048a5c805b002451f402b80122762014c009152100860048ac2802f00244b5401580122c12009c0091611001e004800680231ac41b7805900a600e2006c5330a05002e18c80098012004400a800b001a282c00980e7039d004e018802b002a002c50b850b001a282c008810d0012004c50782c308b60a247b682b713c218cc35889cb20c62822006c00b00620054008810d00120034507805d1412005c22e8a0d1f6a0f1c4d98fb90585005e018800b002a00240068a0f01ce27840158a171182097408b803a801b00241bb802b002a002c50b80310a52004422d828d073e20d44f0822b0042406c50480571365002e0158011021a0024016800b022a193c006400b802200c400580170052142c004802d01ce00f422e808f01c60124510403d8a52153c14488410082278a016c031002e00a4285833f00160044086800904ba004c161808f118e287c22d828d1eda0adc41b86ad0d5234e438e80450e3d00a600b800b005600c4008810d144e023c08a8047002e00c4294800b0056289c2218011021a023c3f68763022a004c2a781131525005e008810d0056005c08a8009001600b401e8523005200c401f875f00ed00fe0898042802f002c016803d0022117401580170096067401f404b8052038c005802d007a004422e803101123ee4034804980da287201ec01108b60224057827b145900b601483470a1600ac018852900220434004854f106e34e438e8ce90d0600b408a8013007a01241bb834f033a41544d640498a4628bc4db84d71a7614ec0018147029a17241218413045d00f6009850b00120dcc0998054805b20d444880290a16002c018800904ba022442e80dd033a26d41b9802c8053002c0158011021a28d40148115007a011e22e82ec807b00ac008800b033a270c004834f06ee289c0188529004227c41a28fdd106a153c82a8118805300ac023402180620db40158011021a002412880e70d62047c137400b805600c4008810d00120084005804b0a1600a422d803d022a049c0278fb5002a044c024404f8716043416d403f807e01b44dc403d802200c4010800b0096142c014845b0256038c22e828913ce01b44f5402986ce00241378e77007a1a9c3198028809700ac008828913e1002e02e8011021a00ac025811500161174027400b804227944668011021a00ac025811500160d1c28580310a52002412e854f022e20dc4db8d3910461c74674810301fa1a0c1088a2e80970044025845b08ba017c02e80178056005c0368a2a80bf0174516404b809601761a782ce8097008400580310012097446689e5022e26dc08289ce801700ac0188009146a06744e1800b13b500860108008808f02240f981cc807f005403389c280570c340158031002a0044086800900260b0c01f829b037e0484023808f0d62283c22d82b6808f0a244f1403f80560044086838b0012150c14d81a9020a00f614489c680570c34004803d01f200aa01ec0310a520044004829b1ae2085c0df89e50c0a020201dc19d136500c60048089006227147da8089006227146b08089149a1424008801300f2116c2a788410eea00c44e28015143200242218a2900ae0a244f94031802204342a18189035202240048377069e41544ee402186b201f4327822b06fa0c8c6a981f9075208fc1294011802200c400485230196))) (q (q (ReplayFast.packedGroup 4 0x15d43cb8075011200440b985bd1c5e3b2437782d103b601940118007005e103c6ba800b1e2e097401a8bd5168e00146068c130b1e00ca01ac0351696020c5a2403580ce02145fd4011806e12fc25784b51e0215d40a08075002238bc37d8035007b002c0034029805200f4016806719810106759866c807f3e3c005804d078615dc2ba840308e100a662d8c5901063172006cc7d005231b2005c00d001500ee7a2800a80733d0c005403789be002a018c4db001500be299800a8057138c00540258eba002a011c5550015007e28a800a8037006c00f8c77010631fa00fc02d010a346a00dcd0f18de019c6844017801614cc03d830b0a2a197442b897f1d4d00560d0800a8027069400540118ab2002a007c0070cf6002e015800b002e003c1ad80150022015c009400f80260e2c2f8800f0e92056a009c00b0026005a00ac00b002e05bc00340138346010a007c00f00da006a007c06d000e002c2f8801702de148c0658d750046003c25c802f002a004c0214015804a007a009c4b900c2002c00b8031011a336c089804f050601040238013002a04940254031810e086a017c09300d23a4c04340238196017c02c8023006e03c200dc00b002e0ae400d400b8016014c017806f0085002e02d80950072002c01f800900a200c4003805d0076) (ReplayFast.packedGroup 3 0xdc0078797000612fc00284af043a00040054003805600c40078797043e0044007802b005200240188013073a1e5c003803700aa000c4ab89cf135a055c14389cd13920bfc01086bf053211c4005400f80d600ac7618011001d00560418c80802300c401b802b05c6004400c8cdb000600fa008c031006e00ac171801f07ae3acc2be85750076046c1d8400980620022002c037000a12d4780808905c615d401d83c3003a3baa002c037000a12d40a08f01097e1e5c2ba84af0376004400a86f50839005600a8077066a00f2008c4b5000a00540b940059bb612d40448005000e064c01d4005806e12fc25784b51e02)) (q (ReplayFast.packedGroup 2 0xc22986ef001216342c5800d00ce341a004c5b70012002c2db85d91c06018a005cc6701063192004c067005a32846768e6b0ed9000e00880010dee1bd4688803100021bdc01586f5000a000c00086f70dea3472002c06b0081000e04280148003001c01580310002005c207802f004d0006003802b0062) (ReplayFast.packedGroup 1 0x4a000401c80068003000437a86f70cda004400086f7006200ac37a8005011200a43cb86e30036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28112 : (runProg 6 (evenMask 217) (s28112,get4 s28112 0) p28112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h56 h64 h76 h78 h80 h88 h99 h103 h104 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s28112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,(R (R Z4973 u12 12) u76 76),Z988,Z988⟩,⟨Z1859,Z6560,Z1859,Z1859⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1199 u88 88),(R Z5313 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2158,(R Z6873 u64 64),Z2158,Z2158⟩,Z2942⟩,⟨⟨(R u103 Z342 103),(R Z4270 u20 20),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1411,Z5557,Z1411,Z1411⟩,⟨(R u109 Z2325 109),(R Z7729 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4798 u20 20),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1592 93),Z6152,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2515 113),Z3357⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),(R (R Z4995 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1936,(R Z6649 u64 64),Z1936,Z1936⟩,(R u120 Z2771 120)⟩,⟨⟨Z194,(R Z3986 u20 20),Z194,Z194⟩,⟨Z1309,(R Z5335 u20 20),Z1309,Z1309⟩,⟨Z2189,(R Z7129 u104 104),Z2189,Z2189⟩,(R u124 Z2988 124)⟩,⟨⟨Z380,Z4474,Z380,Z380⟩,⟨(R Z1460 u76 76),Z5742,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2363 109),(R (R Z7814 u64 64) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3183⟩,⟨⟨(R u80 Z812 80),Z4858,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6240,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2551 113),Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1107 24),(R (R Z5019 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1972 u104 104),(R Z6708 u64 64),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u120 (R u103 Z2816 103) 120)⟩,⟨⟨(R u78 Z282 78),(R (R Z4069 u12 12) u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1351,(R Z5367 u20 20),Z1351,Z1351⟩,⟨(R u99 Z2235 99),(R Z7354 u104 104),(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4651,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1502 29),Z5980,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2424 109),Z3261⟩,⟨⟨(R Z907 u20 20),(R (R Z4932 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1761 u97 97),(R Z6372 u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2602 113),Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1151 24),(R (R Z5056 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2083,(R Z6798 u104 104),Z2083,Z2083⟩,(R u120 Z2871 120)⟩,⟨⟨Z321,(R (R Z4099 u12 12) u76 76),Z321,Z321⟩,⟨Z1381,Z5432,Z1381,Z1381⟩,⟨(R u124 Z2282 124),(R Z7543 u104 104),(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u124 Z3087 124)⟩,⟨⟨Z550,(R (R Z4740 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1554 29),(R Z6072 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2492 49),Z3317⟩,⟨⟨Z953,(R (R Z4953 u12 12) u76 76),Z953,Z953⟩,⟨Z1832,Z6444,Z1832,Z1832⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R (R Z4979 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u45 Z1879 45),(R Z6568 u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2743⟩,⟨⟨Z173,Z3876,Z173,Z173⟩,⟨(R u24 Z1215 24),(R Z5317 u20 20),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2176,(R Z6882 u64 64),Z2176,Z2176⟩,Z2964⟩,⟨⟨(R u103 Z346 103),(R Z4306 u20 20),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5580,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2331 45),(R Z7746 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z724,Z4812,Z724,Z724⟩,⟨Z1604,(R Z6168 u64 64),Z1604,Z1604⟩,(R u49 Z2523 49),Z3382⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1065,(R (R Z5001 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1943,Z6664,Z1943,Z1943⟩,(R u120 Z2775 120)⟩,⟨⟨(R u65 Z221 65),Z4027,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,(R Z5341 u20 20),Z1322,Z1322⟩,⟨(R Z2211 u35 35),Z7165,(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3011⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4531,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1484 93),Z5773,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),(R Z7831 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3208⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4875,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1730,(R Z6264 u104 104),Z1730,Z1730⟩,(R u113 Z2555 113),Z3465⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1120,(R (R Z5024 u12 12) u76 76),Z1120,Z1120⟩,⟨(R Z1976 u104 104),Z6724,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u120 Z2820 120)⟩,⟨⟨(R u78 Z287 78),(R (R Z4074 u12 12) u76 76),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1356,(R Z5375 u20 20),Z1356,Z1356⟩,⟨Z2244,(R Z7382 u64 64),Z2244,Z2244⟩,(R u124 Z3034 124)⟩,⟨⟨Z495,Z4675,Z495,Z495⟩,⟨(R u29 Z1509 29),Z6004,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2456 u64 64),(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z923,(R (R (R Z4938 u12 12) u20 20) u76 76),Z923,Z923⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6388,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,(R u113 Z2612 113),Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1158 24),(R Z5197 u20 20),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2116 109),(R Z6817 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨(R Z325 u39 39),(R (R Z4114 u12 12) u76 76),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1388,Z5441,Z1388,Z1388⟩,⟨(R u45 Z2299 45),Z7559,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3091 124)⟩,⟨⟨Z556,(R (R Z4745 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1564 29),Z6088,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2497 49),Z3324⟩,⟨⟨(R Z960 u20 20),(R (R Z4957 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1836,Z6508,Z1836,Z1836⟩,(R u124 (R u120 Z2665 120) 124),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1030,(R (R Z4984 u12 12) u76 76),Z1030,Z1030⟩,⟨(R u109 Z1905 109),(R Z6616 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2755 u56 56)⟩,⟨⟨Z183,Z3880,Z183,Z183⟩,⟨Z1278,(R Z5322 u20 20),Z1278,Z1278⟩,⟨Z2180,(R Z7009 u104 104),Z2180,Z2180⟩,(R u124 Z2973 124)⟩,⟨⟨(R u24 Z359 24),Z4334,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u124 Z1443 124),Z5608,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2337 45),(R Z7758 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z750,Z4825,Z750,Z750⟩,⟨(R (R Z1629 u16 16) u64 64),Z6196,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2527 49),Z3395⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z6680,Z1948,Z1948⟩,Z2785⟩,⟨⟨Z247,(R (R Z4055 u12 12) u76 76),Z247,Z247⟩,⟨Z1335,(R Z5350 u20 20),Z1335,Z1335⟩,⟨(R u99 Z2220 99),Z7251,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3018⟩,⟨⟨(R u1 Z421 1),Z4563,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1489 93),(R Z5922 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R Z7848 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3229⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4923 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,Z6280,Z1749,Z1749⟩,Z2574,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3795,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),(R (R Z5037 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z6747 u64 64),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,(R u103 Z2827 103)⟩,⟨⟨(R u78 Z291 78),(R (R Z4079 u12 12) u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1360,(R Z5383 u20 20),Z1360,Z1360⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7514 u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z509 u76 76),Z4707,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1530 93),Z6020,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R (R Z2460 u16 16) u64 64),(R u120 Z3299 120)⟩,⟨⟨Z927,(R (R (R Z4942 u12 12) u20 20) u76 76),Z927,Z927⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6408,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,(R u113 Z2616 113),Z3564⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3852,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1187,Z5230,Z1187,Z1187⟩,⟨(R Z2133 u97 97),(R Z6847 u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u103 Z330 103),(R Z4190 u20 20),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1400,Z5508,Z1400,Z1400⟩,⟨(R u109 Z2314 109),Z7614,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z560 u76 76),Z4771,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1568 29),Z6108,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2503 49),Z3331⟩,⟨⟨Z969,(R (R Z4964 u12 12) u76 76),Z969,Z969⟩,⟨(R Z1840 u35 35),Z6524,(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R u124 (R u120 Z2672 120) 124),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u88 88),(R (R Z4990 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1924,Z6632,Z1924,Z1924⟩,(R u120 Z2763 120)⟩,⟨⟨Z190,Z3885,Z190,Z190⟩,⟨(R u93 Z1292 93),(R Z5329 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,(R Z7067 u64 64),Z2185,Z2185⟩,(R u124 Z2984 124)⟩,⟨⟨Z366,Z4414,Z366,Z366⟩,⟨Z1450,Z5666,Z1450,Z1450⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7802 u64 64) u104 104),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z776 u77 77),Z4849,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u80 Z1651 80),Z6220,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u49 Z2531 49),Z3424⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1096 24),(R (R Z5012 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1967,(R Z6688 u64 64),Z1967,Z1967⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R u78 Z275 78),(R (R Z4063 u12 12) u76 76),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1347,(R Z5357 u20 20),Z1347,Z1347⟩,⟨(R u99 Z2229 99),Z7285,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R Z3024 u60 60)⟩,⟨⟨(R u65 Z447 65),Z4603,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),Z5956,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2420 109),Z3242⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4927 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z6352,Z1756,Z1756⟩,(R u49 Z2579 49),Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,(R (R Z5045 u12 12) u76 76),Z1146,Z1146⟩,⟨Z2043,Z6769,Z2043,Z2043⟩,(R u103 Z2832 103)⟩,⟨⟨Z302,(R (R Z4087 u12 12) u76 76),Z302,Z302⟩,⟨Z1369,(R Z5402 u20 20),Z1369,Z1369⟩,⟨(R u124 Z2271 124),(R Z7539 u104 104),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3083 124)⟩,⟨⟨Z532,(R (R Z4736 u12 12) u76 76),Z532,Z532⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6048,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u80 Z2480 80),(R u120 Z3304 120)⟩,⟨⟨Z932,(R (R (R Z4947 u12 12) u20 20) u76 76),Z932,Z932⟩,⟨Z1818,Z6428,Z1818,Z1818⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3585⟩⟩,⟨⟨⟨Z141,Z3856,Z141,Z141⟩,⟨(R Z1195 u88 88),Z5296,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2151,(R (R Z6862 u64 64) u104 104),Z2151,Z2151⟩,(R u113 Z2927 113)⟩,⟨⟨(R u103 Z335 103),(R Z4254 u20 20),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1407,Z5523,Z1407,Z1407⟩,⟨(R u109 Z2319 109),(R (R Z7711 u64 64) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4784 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),Z6132,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2510 113),Z3351⟩,⟨⟨Z980,(R (R Z4968 u12 12) u76 76),Z980,Z980⟩,⟨(R u99 Z1852 99),Z6544,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u49 Z2687 49),Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1017,(R (R Z4974 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1864,Z6564,Z1864,Z1864⟩,Z2731⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3873,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1203 24),(R Z5314 u20 20),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2170,Z6876,Z2170,Z2170⟩,Z2946⟩,⟨⟨Z343,(R Z4277 u20 20),Z343,Z343⟩,⟨Z1412,Z5558,Z1412,Z1412⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7731 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4799,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1593 93),Z6156,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2517 113),Z3359⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z4996 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1937,(R Z6652 u64 64),Z1937,Z1937⟩,(R u120 Z2772 120)⟩,⟨⟨(R u1 Z195 1),Z4002,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,(R Z5338 u20 20),Z1311,Z1311⟩,⟨Z2199,(R Z7145 u104 104),Z2199,Z2199⟩,Z2991⟩,⟨⟨(R u80 Z381 80),Z4478,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1475 29),Z5754,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7816 u64 64) u104 104),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3195⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4866,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1712,Z6244,Z1712,Z1712⟩,(R u113 Z2552 113),Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1108 24),(R (R Z5020 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1973 u104 104),(R Z6712 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u120 Z2817 120)⟩,⟨⟨(R u78 Z284 78),(R (R Z4070 u12 12) u76 76),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1353,(R Z5368 u20 20),Z1353,Z1353⟩,⟨Z2238,Z7356,Z2238,Z2238⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z483 u12 12),Z4655,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1504 29),Z5988,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2435,Z3263⟩,⟨⟨Z920,(R (R Z4935 u12 12) u76 76),Z920,Z920⟩,⟨(R Z1762 u97 97),Z6376,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2603 113),Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1152 24),(R Z5193 u20 20),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 Z2084 45),(R Z6805 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u120 Z2877 120)⟩,⟨⟨(R Z322 u39 39),(R (R Z4101 u12 12) u76 76),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1382,Z5433,Z1382,Z1382⟩,⟨(R u124 Z2285 124),(R Z7544 u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3088 124)⟩,⟨⟨Z551,(R (R Z4741 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1555 29),Z6076,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2494 49),Z3318⟩,⟨⟨(R Z957 u20 20),(R (R Z4954 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1833,(R Z6448 u64 64),Z1833,Z1833⟩,(R u124 (R u120 Z2659 120) 124),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1024,(R (R Z4980 u12 12) u76 76),Z1024,Z1024⟩,⟨(R u45 Z1880 45),(R Z6604 u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2751⟩,⟨⟨Z174,Z3877,Z174,Z174⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R Z5318 u20 20),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z2177,(R Z6893 u104 104),Z2177,Z2177⟩,Z2965⟩,⟨⟨Z347,(R Z4310 u20 20),Z347,Z347⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5586,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2332 45),(R (R Z7747 u64 64) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z742,Z4814,Z742,Z742⟩,⟨Z1606,Z6180,Z1606,Z1606⟩,(R u49 Z2524 49),Z3384⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3733,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1070 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,Z6668,Z1945,Z1945⟩,(R u120 Z2776 120)⟩,⟨⟨(R u65 Z226 65),Z4042,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,(R Z5342 u20 20),Z1323,Z1323⟩,⟨Z2212,(R Z7207 u104 104),Z2212,Z2212⟩,Z3012⟩,⟨⟨Z406,Z4535,Z406,Z406⟩,⟨(R u93 Z1485 93),Z5788,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),Z7835,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3209⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4887,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z6268,Z1733,Z1733⟩,(R u113 Z2556 113),Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R (R Z5027 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z6730 u64 64),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,(R u120 (R u103 Z2821 103) 120)⟩,⟨⟨(R u78 Z288 78),(R (R Z4075 u12 12) u76 76),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1357,(R Z5376 u20 20),Z1357,Z1357⟩,⟨Z2247,Z7390,Z2247,Z2247⟩,(R u124 Z3035 124)⟩,⟨⟨(R u78 Z502 78),Z4687,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1527 93),Z6008,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2457 u16 16),(R u124 Z3296 124)⟩,⟨⟨Z924,(R (R (R Z4939 u12 12) u20 20) u76 76),Z924,Z924⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6392,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,(R u113 (R u99 Z2613 99) 113),Z3546⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3843,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1161,(R Z5198 u20 20),Z1161,Z1161⟩,⟨(R u109 Z2121 109),(R Z6838 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,⟨⟨(R Z326 u39 39),(R (R Z4115 u12 12) u76 76),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1391,Z5442,Z1391,Z1391⟩,⟨(R u45 Z2303 45),(R Z7587 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3092 124)⟩,⟨⟨Z557,(R (R Z4746 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1565 29),Z6092,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2499 49),Z3325⟩,⟨⟨Z962,(R (R Z4959 u12 12) u76 76),Z962,Z962⟩,⟨Z1837,Z6512,Z1837,Z1837⟩,(R u120 Z2667 120),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1031,(R (R Z4985 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u109 Z1906 109),(R Z6620 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2756 u56 56)⟩,⟨⟨Z186,Z3881,Z186,Z186⟩,⟨(R u93 Z1281 93),(R Z5326 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R (R Z7015 u64 64) u104 104),Z2182,Z2182⟩,(R u124 Z2975 124)⟩,⟨⟨Z360,Z4382,Z360,Z360⟩,⟨Z1444,Z5615,Z1444,Z1444⟩,⟨(R u109 Z2356 109),Z7761,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3158⟩,⟨⟨(R u80 Z755 80),Z4826,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1638 80),(R Z6204 u104 104),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u49 Z2528 49),Z3413⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,Z6681,Z1950,Z1950⟩,Z2787⟩,⟨⟨Z263,(R (R (R Z4058 u12 12) u20 20) u76 76),Z263,Z263⟩,⟨Z1341,(R Z5351 u20 20),Z1341,Z1341⟩,⟨(R u99 Z2223 99),(R Z7256 u64 64),(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u65 Z434 65),Z4587,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z5926,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 (R u103 Z2410 103) 109),(R Z3234 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4924 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1752,Z6284,Z1752,Z1752⟩,Z2575,Z3493⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),(R (R Z5040 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6754,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u78 Z293 78),(R (R Z4082 u12 12) u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1363,(R Z5388 u20 20),Z1363,Z1363⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7521 u64 64),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R u124 Z3080 124)⟩,⟨⟨Z512,Z4730,Z512,Z512⟩,⟨(R u93 Z1531 93),Z6024,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2461 u16 16) u64 64),(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨Z928,(R (R (R Z4943 u12 12) u20 20) u76 76),Z928,Z928⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6412,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,(R u113 (R u99 Z2617 99) 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3853,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1191,Z5234,Z1191,Z1191⟩,⟨Z2136,(R Z6856 u104 104),Z2136,Z2136⟩,(R u49 Z2902 49)⟩,⟨⟨Z332,Z4206,Z332,Z332⟩,⟨Z1403,Z5516,Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R Z7617 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z561 u76 76),Z4777,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1569 29),Z6116,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2505 49),Z3333⟩,⟨⟨Z970,(R (R Z4965 u12 12) u76 76),Z970,Z970⟩,⟨(R u99 Z1846 99),Z6528,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u120 Z2673 120),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1038 u88 88),(R (R Z4991 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1927,Z6636,Z1927,Z1927⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z191 u76 76),Z3886,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1293 93),(R Z5330 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2186,(R Z7087 u104 104),Z2186,Z2186⟩,(R u124 Z2985 124)⟩,⟨⟨(R u24 Z369 24),Z4418,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u124 Z1452 124),Z5710,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2360 109),(R Z7806 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4850,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R Z1654 u88 88),Z6224,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2532 49),Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1099 24),(R (R Z5014 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1968,Z6692,Z1968,Z1968⟩,(R (R Z2811 u39 39) u56 56)⟩,⟨⟨Z276,(R (R Z4065 u12 12) u76 76),Z276,Z276⟩,⟨Z1348,(R Z5361 u20 20),Z1348,Z1348⟩,⟨(R u99 Z2230 99),(R Z7312 u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z455 u77 77),Z4614,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1497 93),Z5960,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2421 109),Z3258⟩,⟨⟨Z883,(R (R Z4928 u12 12) u76 76),Z883,Z883⟩,⟨Z1758,Z6360,Z1758,Z1758⟩,(R u49 Z2586 49),Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1147 u88 88),(R (R Z5046 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2045,(R Z6771 u104 104),Z2045,Z2045⟩,(R u103 Z2833 103)⟩,⟨⟨Z308,(R (R Z4094 u12 12) u76 76),Z308,Z308⟩,⟨Z1370,(R Z5407 u20 20),Z1370,Z1370⟩,⟨(R u124 Z2274 124),(R Z7540 u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3084 124)⟩,⟨⟨(R Z533 u12 12),(R (R Z4737 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1535 93),Z6052,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z2482 u104 104),(R u120 Z3305 120)⟩,⟨⟨Z933,(R (R (R Z4950 u12 12) u20 20) u76 76),Z933,Z933⟩,⟨Z1829,Z6432,Z1829,Z1829⟩,(R (R Z2651 u20 20) u56 56),Z3586⟩⟩,⟨⟨⟨Z148,Z3857,Z148,Z148⟩,⟨(R Z1196 u88 88),Z5301,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2152,(R Z6868 u64 64),Z2152,Z2152⟩,(R u113 Z2928 113)⟩,⟨⟨(R u103 Z336 103),(R Z4258 u20 20),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1408,Z5527,Z1408,Z1408⟩,⟨(R u109 Z2320 109),(R Z7717 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4788 u20 20),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1583 93),(R Z6140 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2511 113),Z3352⟩,⟨⟨Z984,(R (R Z4969 u12 12) u76 76),Z984,Z984⟩,⟨(R u99 Z1853 99),Z6548,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u49 Z2693 49),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1018,(R (R Z4977 u12 12) u76 76),Z1018,Z1018⟩,⟨(R Z1870 u104 104),(R Z6565 u64 64),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2734⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3874,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u24 Z1204 24),(R Z5315 u20 20),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2171,(R Z6877 u64 64),Z2171,Z2171⟩,Z2952⟩,⟨⟨(R u103 Z344 103),(R Z4290 u20 20),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1413,Z5572,Z1413,Z1413⟩,⟨Z2329,(R Z7741 u104 104),Z2329,Z2329⟩,Z3105⟩,⟨⟨(R u78 Z714 78),Z4803,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1594 93),Z6160,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 (R Z2521 u97 97) 113),Z3373⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1056 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1940,Z6656,Z1940,Z1940⟩,(R u120 Z2773 120)⟩,⟨⟨(R u1 Z206 1),Z4014,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1316,(R Z5339 u20 20),Z1316,Z1316⟩,⟨Z2205,(R (R Z7151 u64 64) u104 104),Z2205,Z2205⟩,Z2997⟩,⟨⟨(R u80 Z384 80),Z4494,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1476 29),Z5760,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7825,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3206⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4867,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1723,Z6252,Z1723,Z1723⟩,(R u113 Z2553 113),Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1111 24),(R (R Z5022 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1974 u104 104),Z6713,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u120 Z2818 120)⟩,⟨⟨Z285,(R (R Z4071 u12 12) u76 76),Z285,Z285⟩,⟨Z1354,(R Z5372 u20 20),Z1354,Z1354⟩,⟨Z2242,(R Z7371 u104 104),Z2242,Z2242⟩,(R u124 Z3032 124)⟩,⟨⟨(R u78 Z491 78),Z4667,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1505 29),Z5992,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2440,(R u124 Z3291 124)⟩,⟨⟨Z921,(R (R Z4936 u12 12) u76 76),Z921,Z921⟩,⟨(R Z1763 u97 97),Z6380,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 (R u99 Z2604 99) 113),Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1154 24),(R Z5194 u20 20),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2110 109),Z6808,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u120 (R Z2887 u104 104) 120)⟩,⟨⟨(R Z323 u39 39),(R (R Z4102 u12 12) u76 76),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1383,Z5434,Z1383,Z1383⟩,⟨(R Z2290 u76 76),(R (R Z7545 u64 64) u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u124 Z3089 124)⟩,⟨⟨Z554,(R (R Z4742 u12 12) u76 76),Z554,Z554⟩,⟨(R u29 Z1556 29),Z6080,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2495 49),Z3319⟩,⟨⟨(R Z958 u20 20),(R (R Z4955 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1834,Z6496,Z1834,Z1834⟩,(R u120 Z2660 120),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,(R (R Z4981 u12 12) u76 76),Z1025,Z1025⟩,⟨(R Z1894 u39 39),(R Z6608 u104 104),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2752⟩,⟨⟨Z179,Z3878,Z179,Z179⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R Z5320 u20 20),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨Z2178,(R Z6951 u104 104),Z2178,Z2178⟩,(R Z2967 u60 60)⟩,⟨⟨Z353,Z4318,Z353,Z353⟩,⟨Z1440,Z5588,Z1440,Z1440⟩,⟨(R u45 Z2334 45),(R Z7753 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z747 u16 16),Z4817,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u24 Z1611 24),Z6184,(R u24 Z1611 24),(R u24 Z1611 24)⟩,(R u49 Z2525 49),Z3385⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R u93 Z1076 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,(R Z6672 u64 64),Z1946,Z1946⟩,Z2778⟩,⟨⟨(R u65 Z232 65),(R (R Z4053 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R Z5345 u20 20),Z1327,Z1327⟩,⟨(R u99 Z2217 99),(R Z7247 u64 64),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3016⟩,⟨⟨(R u1 Z408 1),Z4547,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z5800,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),Z7844,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4921 u12 12) u20 20) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,Z6272,Z1735,Z1735⟩,(R u113 Z2557 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1131,(R (R Z5028 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6740 u104 104),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,(R u120 Z2822 120)⟩,⟨⟨Z289,(R (R Z4077 u12 12) u76 76),Z289,Z289⟩,⟨Z1358,(R Z5380 u20 20),Z1358,Z1358⟩,⟨Z2253,(R Z7396 u64 64),Z2253,Z2253⟩,Z3044⟩,⟨⟨(R u78 Z503 78),Z4691,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1528 93),Z6012,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2458 u16 16) u64 64),(R u124 Z3297 124)⟩,⟨⟨Z925,(R (R (R Z4940 u12 12) u20 20) u76 76),Z925,Z925⟩,⟨(R u99 Z1799 99),Z6396,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u113 Z2614 113),Z3547⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R Z5206 u20 20),Z1167,Z1167⟩,⟨(R u109 Z2122 109),Z6845,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,⟨⟨Z328,(R (R Z4118 u12 12) u76 76),Z328,Z328⟩,⟨Z1394,Z5458,Z1394,Z1394⟩,⟨(R u45 Z2312 45),(R Z7589 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3093 124)⟩,⟨⟨Z558,(R (R Z4749 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1566 29),Z6096,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2500 49),Z3327⟩,⟨⟨Z967,(R (R Z4960 u12 12) u76 76),Z967,Z967⟩,⟨Z1838,Z6516,Z1838,Z1838⟩,(R u124 Z2669 124),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1035,(R (R Z4986 u12 12) u76 76),Z1035,Z1035⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6624 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z188 u76 76),Z3882,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u93 Z1286 93),(R Z5327 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,(R Z7021 u64 64),Z2183,Z2183⟩,(R u124 Z2976 124)⟩,⟨⟨(R u24 Z363 24),Z4386,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u124 Z1446 124),Z5616,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2357 109),(R Z7767 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3175⟩,⟨⟨(R u80 Z756 80),Z4827,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1644 80),Z6212,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u49 Z2529 49),Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,(R (R Z5010 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1956,Z6683,Z1956,Z1956⟩,Z2802⟩,⟨⟨Z270,(R (R (R Z4059 u12 12) u20 20) u76 76),Z270,Z270⟩,⟨Z1342,(R Z5352 u20 20),Z1342,Z1342⟩,⟨(R u99 Z2224 99),(R Z7266 u104 104),(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R Z3022 u60 60)⟩,⟨⟨(R u65 Z441 65),Z4595,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),Z5930,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2411 109),(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4925 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,Z6288,Z1753,Z1753⟩,(R u49 Z2576 49),Z3495⟩⟩,⟨⟨⟨Z87,Z3799,Z87,Z87⟩,⟨(R Z1144 u88 88),(R (R Z5041 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6756 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u103 Z2830 103)⟩,⟨⟨Z296,(R (R Z4083 u12 12) u76 76),Z296,Z296⟩,⟨Z1366,(R Z5397 u20 20),Z1366,Z1366⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z7523 u104 104),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R u124 Z3081 124)⟩,⟨⟨Z525,(R (R Z4734 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6028 u64 64),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u80 Z2474 80),(R u124 Z3302 124)⟩,⟨⟨Z929,(R (R (R Z4945 u12 12) u20 20) u76 76),Z929,Z929⟩,⟨(R u99 Z1811 99),(R Z6420 u104 104),(R u99 Z1811 99),(R u99 Z1811 99)⟩,Z2628,Z3581⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3854,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1192,Z5237,Z1192,Z1192⟩,⟨Z2139,(R Z6860 u104 104),Z2139,Z2139⟩,(R u49 Z2907 49)⟩,⟨⟨(R u103 Z333 103),Z4231,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1404,Z5521,Z1404,Z1404⟩,⟨(R u109 Z2316 109),Z7625,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3097 124)⟩,⟨⟨(R Z562 u76 76),Z4782,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1580 93),Z6120,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2506 113),Z3339⟩,⟨⟨Z971,(R (R Z4966 u12 12) u76 76),Z971,Z971⟩,⟨(R u99 Z1847 99),(R Z6532 u64 64),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u124 Z2674 124),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1039,(R (R Z4992 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1930,Z6640,Z1930,Z1930⟩,Z2769⟩,⟨⟨(R Z192 u76 76),(R (R Z3974 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u93 Z1299 93),(R Z5331 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2187,(R Z7099 u104 104),Z2187,Z2187⟩,(R u124 Z2986 124)⟩,⟨⟨(R u24 Z372 24),Z4422,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u124 Z1454 124),Z5719,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2361 109),(R (R Z7807 u64 64) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4852,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6228,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2549 113),Z3428⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,(R (R Z5015 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1969,(R Z6700 u64 64),Z1969,Z1969⟩,(R (R Z2812 u39 39) u56 56)⟩,⟨⟨Z277,(R (R Z4066 u12 12) u76 76),Z277,Z277⟩,⟨Z1349,(R Z5362 u20 20),Z1349,Z1349⟩,⟨(R u99 Z2232 99),(R Z7319 u64 64),(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u124 Z3028 124)⟩,⟨⟨Z459,Z4618,Z459,Z459⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5968,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3259⟩,⟨⟨(R Z904 u20 20),(R (R Z4930 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1759 u97 97),Z6364,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2588 49),Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R (R Z5049 u12 12) u76 76),Z1148,Z1148⟩,⟨Z2048,Z6773,Z2048,Z2048⟩,(R u120 Z2867 120)⟩,⟨⟨Z314,(R (R Z4095 u12 12) u76 76),Z314,Z314⟩,⟨Z1376,Z5421,Z1376,Z1376⟩,⟨(R u124 Z2276 124),(R Z7541 u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z536 u12 12),(R (R Z4738 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6060,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u49 Z2490 49),(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z934,(R (R (R Z4951 u12 12) u20 20) u76 76),Z934,Z934⟩,⟨Z1830,Z6436,Z1830,Z1830⟩,(R (R Z2652 u20 20) u60 60),Z3589⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3861,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1197 u88 88),Z5302,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2156,Z6871,Z2156,Z2156⟩,(R u113 Z2933 113)⟩,⟨⟨Z340,(R Z4262 u20 20),Z340,Z340⟩,⟨Z1409,Z5531,Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z7725,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4789 u20 20),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1590 93),Z6144,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2512 113),Z3353⟩,⟨⟨Z985,(R (R Z4970 u12 12) u76 76),Z985,Z985⟩,⟨(R u99 Z1854 99),Z6552,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u113 Z2708 113),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1019,(R (R Z4978 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1871,(R Z6567 u64 64),Z1871,Z1871⟩,Z2742⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3875,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u24 Z1209 24),(R Z5316 u20 20),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2173,(R Z6880 u64 64),Z2173,Z2173⟩,Z2953⟩,⟨⟨(R u103 Z345 103),(R Z4294 u20 20),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1414,Z5575,Z1414,Z1414⟩,⟨(R u45 Z2330 45),(R Z7745 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4804,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1595 93),Z6164,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2522,Z3375⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3730,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1057 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1941,Z6660,Z1941,Z1941⟩,(R u120 Z2774 120)⟩,⟨⟨(R u1 Z207 1),Z4023,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1321,(R Z5340 u20 20),Z1321,Z1321⟩,⟨(R Z2210 u35 35),(R Z7157 u64 64),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z2999⟩,⟨⟨(R u80 Z390 80),Z4510,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1483 29),Z5772,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),(R Z7829 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3207⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4874,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1729,Z6256,Z1729,Z1729⟩,(R u113 Z2554 113),Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z5023 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1975,(R Z6723 u104 104),Z1975,Z1975⟩,(R u120 (R u103 Z2819 103) 120)⟩,⟨⟨Z286,(R (R Z4073 u12 12) u76 76),Z286,Z286⟩,⟨Z1355,(R Z5373 u20 20),Z1355,Z1355⟩,⟨Z2243,(R (R Z7376 u64 64) u104 104),Z2243,Z2243⟩,(R u124 Z3033 124)⟩,⟨⟨(R u78 Z492 78),Z4671,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1507 29),(R Z6000 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2446,(R u120 Z3292 120)⟩,⟨⟨Z922,(R (R (R Z4937 u12 12) u20 20) u76 76),Z922,Z922⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6384,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R u113 Z2605 113),Z3528⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1155 24),(R Z5196 u20 20),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2115 109),(R Z6810 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨(R Z324 u39 39),(R (R Z4103 u12 12) u76 76),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1386,Z5438,Z1386,Z1386⟩,⟨(R u45 Z2297 45),(R Z7551 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3090 124)⟩,⟨⟨Z555,(R (R Z4744 u12 12) u76 76),Z555,Z555⟩,⟨(R u29 Z1557 29),Z6084,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2496 49),Z3320⟩,⟨⟨(R Z959 u20 20),(R (R Z4956 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1835,(R Z6504 u104 104),Z1835,Z1835⟩,(R u124 Z2663 124),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1029,(R (R Z4982 u12 12) u76 76),Z1029,Z1029⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6612 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2754⟩,⟨⟨Z180,Z3879,Z180,Z180⟩,⟨(R u29 Z1255 29),(R Z5321 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2179,(R Z6991 u64 64),Z2179,Z2179⟩,(R Z2970 u60 60)⟩,⟨⟨(R u24 Z356 24),Z4330,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1441,Z5591,Z1441,Z1441⟩,⟨(R u45 Z2335 45),Z7757,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z748 u16 16),Z4824,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u24 Z1617 24),Z6192,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u49 Z2526 49),Z3390⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1947,Z6676,Z1947,Z1947⟩,Z2780⟩,⟨⟨(R Z244 u77 77),(R (R Z4054 u12 12) u76 76),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1332,(R Z5347 u20 20),Z1332,Z1332⟩,⟨Z2219,(R Z7249 u104 104),Z2219,Z2219⟩,Z3017⟩,⟨⟨(R u1 Z420 1),Z4554,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1488 93),Z5805,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z7846,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3228⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4922 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,Z6276,Z1736,Z1736⟩,(R u113 Z2558 113),Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z5036 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6741,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,(R u120 (R u103 Z2823 103) 120)⟩,⟨⟨(R u78 Z290 78),(R (R Z4078 u12 12) u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1359,(R Z5381 u20 20),Z1359,Z1359⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z7493 u104 104),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,Z3051⟩,⟨⟨(R u78 Z504 78),Z4702,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6016,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,(R (R Z2459 u16 16) u64 64),(R u120 Z3298 120)⟩,⟨⟨Z926,(R (R (R Z4941 u12 12) u20 20) u76 76),Z926,Z926⟩,⟨(R u99 Z1800 99),(R Z6400 u64 64),(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u113 (R u99 Z2615 99) 113),Z3555⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3850,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,(R Z5207 u20 20),Z1186,Z1186⟩,⟨(R u109 Z2128 109),Z6846,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,⟨⟨Z329,(R (R Z4119 u12 12) u76 76),Z329,Z329⟩,⟨Z1395,Z5464,Z1395,Z1395⟩,⟨(R u109 Z2313 109),(R (R Z7611 u64 64) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3094 124)⟩,⟨⟨(R Z559 u76 76),(R (R Z4750 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1567 29),(R Z6100 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2502 49),Z3328⟩,⟨⟨Z968,(R (R Z4961 u12 12) u76 76),Z968,Z968⟩,⟨(R Z1839 u35 35),Z6520,(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R u124 (R u120 Z2671 120) 124),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1036 u88 88),(R (R Z4989 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6628 u64 64) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u120 Z2762 120)⟩,⟨⟨(R Z189 u76 76),Z3883,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1287 93),(R Z5328 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,Z7029,Z2184,Z2184⟩,(R u124 Z2983 124)⟩,⟨⟨(R u24 Z365 24),Z4399,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u124 Z1448 124),Z5665,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2358 109),(R Z7797 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3176⟩,⟨⟨(R u80 Z758 80),Z4842,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1648 80),Z6216,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u49 Z2530 49),Z3422⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z5011 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1957,Z6684,Z1957,Z1957⟩,Z2805⟩,⟨⟨(R Z272 u14 14),(R (R Z4062 u12 12) u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1344,(R Z5353 u20 20),Z1344,Z1344⟩,⟨Z2225,(R Z7277 u64 64),Z2225,Z2225⟩,(R Z3023 u60 60)⟩,⟨⟨(R u65 Z446 65),Z4599,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),(R Z5950 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3237⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4926 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R Z6292 u64 64),Z1755,Z1755⟩,(R u49 Z2577 49),Z3496⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨(R Z1145 u88 88),(R (R Z5042 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,Z6758,Z2041,Z2041⟩,Z2831⟩,⟨⟨Z300,(R (R Z4086 u12 12) u76 76),Z300,Z300⟩,⟨Z1368,(R Z5401 u20 20),Z1368,Z1368⟩,⟨Z2270,(R Z7530 u64 64),Z2270,Z2270⟩,(R u124 Z3082 124)⟩,⟨⟨Z531,(R (R (R Z4735 u12 12) u20 20) u76 76),Z531,Z531⟩,⟨(R u93 Z1533 93),Z6036,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u80 Z2477 80),(R u124 Z3303 124)⟩,⟨⟨Z930,(R (R (R Z4946 u12 12) u20 20) u76 76),Z930,Z930⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6424,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R (R Z2649 u56 56) u60 60),Z3582⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3855,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1193,Z5267,Z1193,Z1193⟩,⟨Z2150,(R Z6861 u104 104),Z2150,Z2150⟩,(R u113 Z2921 113)⟩,⟨⟨Z334,(R Z4253 u20 20),Z334,Z334⟩,⟨Z1406,Z5522,Z1406,Z1406⟩,⟨(R u109 Z2318 109),(R Z7696 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z563 u76 76),Z4783,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1581 93),Z6128,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2508 113),Z3341⟩,⟨⟨Z979,(R (R Z4967 u12 12) u76 76),Z979,Z979⟩,⟨(R u99 Z1848 99),(R Z6540 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u49 Z2682 49),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u88 88),(R (R Z4993 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1931,Z6644,Z1931,Z1931⟩,Z2770⟩,⟨⟨(R Z193 u76 76),(R (R Z3975 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1307,(R Z5334 u20 20),Z1307,Z1307⟩,⟨Z2188,(R Z7127 u64 64),Z2188,Z2188⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z375 u16 16),Z4430,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u124 Z1457 124),Z5741,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7810 u104 104),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4857,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6232 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2550 113),Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1106 24),(R (R Z5016 u12 12) u76 76),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1971 u104 104),Z6704,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u120 Z2815 120)⟩,⟨⟨(R u78 Z281 78),(R (R Z4067 u12 12) u76 76),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1350,(R Z5363 u20 20),Z1350,Z1350⟩,⟨(R u99 Z2233 99),(R Z7352 u64 64),(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u124 Z3029 124)⟩,⟨⟨Z469,Z4619,Z469,Z469⟩,⟨(R u29 Z1501 29),Z5976,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3260⟩,⟨⟨(R Z906 u20 20),(R (R Z4931 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1760 u97 97),(R Z6371 u104 104),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2590 49),Z3503⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1149 24),(R (R Z5050 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6778 u64 64),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u120 Z2868 120)⟩,⟨⟨Z317,(R (R Z4098 u12 12) u76 76),Z317,Z317⟩,⟨Z1380,Z5430,Z1380,Z1380⟩,⟨(R u124 Z2280 124),(R Z7542 u104 104),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 Z3086 124)⟩,⟨⟨(R Z537 u12 12),(R (R Z4739 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1553,Z6064,Z1553,Z1553⟩,(R u49 Z2491 49),(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z936,(R (R Z4952 u12 12) u76 76),Z936,Z936⟩,⟨Z1831,Z6440,Z1831,Z1831⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z3591⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1198 u88 88),Z5312,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2157,Z6872,Z2157,Z2157⟩,(R u113 Z2934 113)⟩,⟨⟨(R u103 Z341 103),(R Z4266 u20 20),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1410,Z5541,Z1410,Z1410⟩,⟨(R u109 Z2323 109),(R Z7726 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4790 u20 20),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1591 93),Z6148,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2514 113),Z3355⟩,⟨⟨Z986,(R (R Z4972 u12 12) u76 76),Z986,Z986⟩,⟨Z1858,Z6556,Z1858,Z1858⟩,(R u113 Z2714 113),Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28112 ok28112)
