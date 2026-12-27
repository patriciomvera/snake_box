import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 139650057355316) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 1130533258372415502) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2089201) (lf 9002758795676143108132) (lf 2089201) (lf 2089201))) (node (node (lf 42332338626571) (lf 16107044931) (lf 42332338626571) (lf 42332338626571)) (node (lf 65424633258023) (lf 9371810767442782191646) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 17181311131) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805995245751) (lf 1062957271447371844) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832446984211) (lf 1144046255204073539) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592303) (lf 9371765740242601426990) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 1107963581577674760) (lf 1826975) (lf 1826975)) (lf 1157563658807279808)) (node (node (lf 100617059360903) (lf 9371864802941729341456) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027664485213765386246) (lf 9298167936022699835476) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781927) (lf 1153012773467504652) (lf 16577781927) (lf 16577781927)) (lf 3408183))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 97318524526761) (lf 138551351017536) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843418129) (lf 11812429846) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792527921232) (lf 1107975676206186532) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7527046280383705464964) (lf 878307491728326696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499305) (lf 8264916056523206393896) (lf 1499305) (lf 1499305)) (node (lf 1007711) (lf 140754334285892) (lf 1007711) (lf 1007711)) (node (lf 206716105818200) (lf 1153049061244076102) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 10551816850382935736334) (lf 6198817656675055681552) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 7822284277342989189172) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 108863462883336) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 11879653543) (lf 123155906297886) (lf 11879653543) (lf 11879653543)) (node (lf 57729259987013) (lf 11812429832) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 78070694461454) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3227973))) (node (node (node (lf 107763146522757) (lf 864780748316999696) (lf 107763146522757) (lf 107763146522757)) (node (lf 106114751733905) (lf 123159530176596) (lf 106114751733905) (lf 106114751733905)) (node (lf 16309182611) (lf 96768164585510) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 9003056034351061729318) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 864786796906020910) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558540946620442) (lf 7822338313941447966760) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 17181139024) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 1062977062656868440) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351843) (lf 6641602564839673528336) (lf 1351843) (lf 1351843)) (node (lf 1581233) (lf 9371954895824997842998) (lf 1581233) (lf 1581233)) (node (lf 7047258181) (lf 1044943972181000200) (lf 7047258181) (lf 7047258181)) (lf 3162391)) (node (node (lf 11745452171) (lf 139649252048936) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 138005084798984) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 1153051256509267982) (lf 68727060930605) (lf 68727060930605)) (lf 3244369))) (node (node (node (lf 22541129293831) (lf 12885450816) (lf 22541129293831) (lf 22541129293831)) (node (lf 16308953267) (lf 7379454321087469649950) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364932) (lf 107763951951940) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135041812513980628) (lf 135251742343248) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956877) (lf 1144019869408149568) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150015983770) (lf 9297969755648862617644) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 1130538761970434152) (lf 16980353229) (lf 16980353229)) (lf 9445881521099733975230)) (node (node (lf 6641602578041397330052) (lf 7379517363785671557136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747322053) (lf 9298239982621621616704) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 1108013059601661960) (lf 15369543845) (lf 15369543845)) (lf 3260711)) (node (node (lf 130303739125925) (lf 109962840309806) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 1130531059214909452) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 11811880982) (lf 139104127590605) (lf 139104127590605)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 1360121175480811558) (lf 116560447045686) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 13624729743) (lf 11812429844) (lf 13624729743) (lf 13624729743)) (node (lf 17114685615) (lf 1098975077108449316) (lf 17114685615) (lf 17114685615))) (node (node (lf 42334217674757) (lf 17046683715) (lf 42334217674757) (lf 42334217674757)) (node (lf 11437512784544503578662) (lf 7896161313535881281566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288983) (lf 107762542051396) (lf 6510288983) (lf 6510288983)) (node (lf 135805189939383) (lf 140750642413636) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10256777031044682629126) (lf 95667175669776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228309023) (lf 7896071250339426730030) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 127550328324104) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3219847)) (node (node (lf 8486322021408760414342) (lf 9298239956233342550032) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430052551) (lf 9298240000213807661152) (lf 14430052551) (lf 14430052551)) (node (lf 7584161893) (lf 1098975075497836556) (lf 7584161893) (lf 7584161893)) (lf 3473723))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 106114751783081) (lf 117661166649416) (lf 106114751783081) (lf 106114751783081)) (node (lf 62128917192721) (lf 129752774836246) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175145137) (lf 1153049058962374692) (lf 16175145137) (lf 16175145137))) (node (node (lf 1171471) (lf 918841537642201128) (lf 1171471) (lf 1171471)) (node (lf 1581225) (lf 7379508369780556333096) (lf 1581225) (lf 1581225)) (node (lf 104576584825608356753915930) (lf 1130531063107223622) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 129749620555856) (lf 1040507) (lf 1040507))) (node (node (lf 999903581552459918) (lf 7526983229984559317008) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 8265060178308352278580) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 129754184122376) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 128104984289445) (lf 94569274638376) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120453641) (lf 138001863180296) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 96766553423886) (lf 15906726091) (lf 15906726091)) (lf 3162439))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (node (lf 8855301943827497320616) (lf 123159664394326) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 64327403610181) (lf 1130511269750145062) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679221) (lf 1153051258119880742) (lf 7852679221) (lf 7852679221))) (node (node (lf 11745222791) (lf 1008905283517022260) (lf 11745222791) (lf 11745222791)) (node (lf 1548443) (lf 9298077839840896450600) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 129752774836312) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 1108015258624950360) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 9297933711458680799248) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 9371846814931498893376) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 5906235400) (lf 7852564549) (lf 7852564549)) (lf 3408159)) (node (node (lf 59926403964965) (lf 105564659515436) (lf 59926403964965) (lf 59926403964965)) (node (lf 127556839325892) (lf 698136016963354636) (lf 127556839325892) (lf 127556839325892)) (node (lf 110016382146554406048989228) (lf 134152230699028) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359063))) (node (node (node (lf 9740205138888510980100) (lf 13690830915) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 29140480991253) (lf 7527046288075924013086) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 11812429904) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 134152230699096) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 96766755192972) (lf 963880282359513160) (lf 96766755192972) (lf 96766755192972)) (node (lf 8389140541) (lf 8265042159511796252716) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 1108015258624950299) (lf 6510338079) (lf 6510338079)) (lf 141304358904033)) (node (node (lf 8412526040113556504708) (lf 7379562399781945344016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 9298077857433082495048) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 1108019656671526920) (lf 7047274535) (lf 7047274535)) (lf 3375405)) (node (node (lf 130304007577765) (lf 123156980039726) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 1107970729880502284) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167116) (lf 108857020432406) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 97318524510375) (lf 138550679928886) (lf 97318524510375) (lf 97318524510375)) (node (lf 1630351) (lf 10402594836) (lf 1630351) (lf 1630351)) (node (lf 1892527) (lf 891802891542118436) (lf 1892527) (lf 1892527))) (node (node (lf 112709673787531) (lf 900827138461597726) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819292327) (lf 9371909846634584522782) (lf 12819292327) (lf 12819292327)) (node (lf 5973385289) (lf 1044942876092203076) (lf 5973385289) (lf 5973385289)) (node (lf 1112522164304265398) (lf 108857557385286) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269787) (lf 109960827043856) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 7527172397661583638574) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401323098192) (lf 1098968476816801800) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 57727112241189) (lf 95668115193886) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 137998104625160) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807456308923179341512744) (lf 1153029266142167052) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607919) (lf 139651399532616) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 96768030367780) (lf 1728595) (lf 1728595)) (node (lf 141303419347121) (lf 96768164036646) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 25840603750407) (lf 1135014319756378152) (lf 25840603750407) (lf 25840603750407)) (node (lf 499755) (lf 8265006128515753967656) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 10402594896) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 1062977062656868432) (lf 2089211) (lf 2089211))) (node (node (lf 1581201) (lf 6715371526736136437776) (lf 1581201) (lf 1581201)) (node (lf 175926223028284) (lf 7379562420672666271798) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990891) (lf 891820483057057800) (lf 1990891) (lf 1990891)) (lf 3244303)) (node (node (lf 1400875) (lf 105564391079976) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 16844980232) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 1153029266276384782) (lf 1941613) (lf 1941613)) (lf 3342663))) (node (node (node (lf 4764852231) (lf 11678277678) (lf 4764852231) (lf 4764852231)) (node (lf 8855301943827363070096) (lf 131956428636256) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 102762974726248130400632900) (lf 137999850078246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 108863463030854) (lf 7852433461) (lf 7852433461))) (node (node (lf 9346855575561) (lf 900827140072210486) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564827) (lf 9298113868637915480104) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 138005219033176) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 9003074085033454960744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414891845003001860) (lf 7822203192758487072784) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 9298077853035035983936) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 135247849717768) (lf 16443580645) (lf 16443580645)) (lf 3178789)) (node (node (lf 11068532865973856059428) (lf 117659287601196) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15570903238) (lf 1130494775330652172) (lf 15570903238) (lf 15570903238)) (node (lf 139104127639725) (lf 1108015258624950292) (lf 139104127639725) (lf 139104127639725)) (lf 3539287))) (node (node (node (lf 9740205152083120300036) (lf 14362001443) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11363716799950764785700) (lf 7895990176750040891422) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038939215151126) (lf 127555161251944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 1108015262517346412) (lf 8523800663) (lf 8523800663))) (node (node (lf 115460667555987) (lf 1080976071694614604) (lf 115460667555987) (lf 115460667555987)) (node (lf 12953559213) (lf 8855392013067104190508) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 140753327317100) (lf 15101321431) (lf 15101321431)) (lf 141304224686273)) (node (node (lf 30239724199943) (lf 7527172381168909221904) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840311429) (lf 9298167929425630068808) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908967) (lf 96766418649100) (lf 1908967) (lf 1908967)) (lf 3506477)) (node (node (lf 130304812884133) (lf 105565196386356) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 96767426281486) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 17180524566) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 11879702671) (lf 116561118134336) (lf 11879702671) (lf 11879702671)) (node (lf 62127843418185) (lf 135250333057044) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 1098968476817162276) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552868493) (lf 1144003926154002462) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405033) (lf 9372080983420424912926) (lf 12282405033) (lf 12282405033)) (node (lf 761931) (lf 1098986071620747332) (lf 761931) (lf 761931)) (node (lf 7986913369) (lf 140750776565830) (lf 7986913369) (lf 7986913369))) (node (node (lf 1302683) (lf 123154966773776) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 8265060175009817395246) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 91265370996744) (lf 843877) (lf 843877)) (lf 3514795)) (node (node (lf 1333122667058085896) (lf 109961766567966) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8486466154191170060422) (lf 10402054152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789159081) (lf 140746884317196) (lf 132506789159081) (lf 132506789159081)) (lf 3522881))) (node (node (node (lf 4630814725) (lf 9664225296) (lf 4630814725) (lf 4630814725)) (node (lf 132503030833321) (lf 131955086458956) (lf 132503030833321) (lf 132503030833321)) (node (lf 16309199059) (lf 1044925283906158628) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 91265371340838) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 900814494413422636) (lf 9731956875) (lf 9731956875)) (node (lf 516139) (lf 8265042157312772997160) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 129752774836304) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347516) (lf 1108015258624950352) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 303139) (lf 7822176171160722800656) (lf 303139) (lf 303139)) (node (lf 17248559295) (lf 8265060179407863906358) (lf 17248559295) (lf 17248559295)) (node (lf 8929278100447367282850) (lf 1062957271447273480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178773)) (node (node (lf 7181033515) (lf 117659019165736) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 138004279394312) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478765) (lf 140747018469390) (lf 68726792478765) (lf 68726792478765)) (lf 3490125))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 139654083887216) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 1130533259983028262) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134706483601589) (lf 11811881040) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1224988445433233416) (lf 918839888039215168) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2056371) (lf 7822203208151649861676) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 1130533264412213352) (lf 15101305037) (lf 15101305037)) (node (lf 1720444884831944766) (lf 9076897092324469669996) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 125905692598437) (lf 7822230214356251344912) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 9371900858127027437632) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 134148203937800) (lf 15906676933) (lf 15906676933)) (lf 3309861)) (node (node (lf 97318390292645) (lf 139649520484396) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 85221547048972) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 91264834125846) (lf 132507057823917) (lf 132507057823917)) (lf 3539291))) (node (node (node (lf 11476770955) (lf 15033720928) (lf 11476770955) (lf 11476770955)) (node (lf 16443154597) (lf 9297969747952281223198) (lf 16443154597) (lf 16443154597)) (node (lf 122060220809414) (lf 134152231018612) (lf 122060220809414) (lf 122060220809414)) (node (lf 65428660084791) (lf 891820483728162884) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1243039678052057092) (lf 963886879429279828) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16980091053) (lf 9298239971626505338924) (lf 16980091053) (lf 16980091053)) (node (lf 1827031) (lf 96766418583560) (lf 1827031) (lf 1827031)) (lf 1157564759124345024)) (node (node (lf 88859811120682653817520134) (lf 9298059812248247402512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 8855446073854818779212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023655) (lf 738667310608580620) (lf 2023655) (lf 2023655)) (lf 3457327)) (node (node (lf 8707655931444491223180) (lf 117659824472116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 85221681332238) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175161519) (lf 140753326931990) (lf 16175161519) (lf 16175161519)) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 25841409253391) (lf 105565330604086) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 1098963530759962638) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734767) (lf 1153012775078117412) (lf 17114734767) (lf 17114734767))) (node (node (lf 42334217674763) (lf 16912769148) (lf 42334217674763) (lf 42334217674763)) (node (lf 65424633258007) (lf 8265042151815214858270) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 17181311099) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323415) (lf 140750642348100) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30238650327047) (lf 86871082516496) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362592287) (lf 7379562416274619760686) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 5368872968) (lf 17114587295) (lf 17114587295)) (lf 3162371)) (node (node (lf 6715398561535624495238) (lf 7896161305839299887120) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736542807803314182) (lf 9372026969911710318676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 96766419140620) (lf 15503777959) (lf 15503777959)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106114751783085) (lf 139650862661696) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 11812167702) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177961) (lf 140748494929956) (lf 16175177961) (lf 16175177961))) (node (node (lf 918828891648401546) (lf 900812295390167080) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953493673) (lf 9371720700947792756776) (lf 12953493673) (lf 12953493673)) (node (lf 778267) (lf 138001997496390) (lf 778267) (lf 778267)) (node (lf 206716105719896) (lf 9076861042636729712710) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 10551960982613777399830) (lf 6715326490739862650896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 9298023803242437673012) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 11811815432) (lf 1925349) (lf 1925349)) (lf 3227913)) (node (node (lf 128104984289447) (lf 131951999451166) (lf 128104984289447) (lf 128104984289447)) (node (lf 40136939708425) (lf 11812167688) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110232232) (lf 738668409583337486) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3260741))) (node (node (node (lf 1105927) (lf 900799095143686160) (lf 1105927) (lf 1105927)) (node (lf 132503030800529) (lf 131955623329876) (lf 132503030800529) (lf 132503030800529)) (node (lf 8929188018558074372242) (lf 96768164323366) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 9076843010646034153510) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671480971) (lf 900815593925050414) (lf 10671480971) (lf 10671480971)) (node (lf 1564861) (lf 7896125290236420390952) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 17181925456) (lf 2056395) (lf 2056395)) (node (lf 141304224719069) (lf 1099005860212703320) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1368227) (lf 7379472327789397770256) (lf 1368227) (lf 1368227)) (node (lf 17248559281) (lf 7527172407557188288576) (lf 17248559281) (lf 17248559281)) (node (lf 7047258149) (lf 1062958370958917640) (lf 7047258149) (lf 7047258149)) (lf 3277079)) (node (node (lf 15772016811) (lf 95669054717996) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 135250333057032) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722466349) (lf 1153055654555844622) (lf 62129722466349) (lf 62129722466349)) (lf 3375445))) (node (node (node (lf 22541129293829) (lf 13422362691) (lf 22541129293829) (lf 22541129293829)) (node (lf 16308920467) (lf 8855193846986918133790) (lf 16308920467) (lf 16308920467)) (node (lf 134155184283844) (lf 138001864065092) (lf 134155184283844) (lf 134155184283844)) (node (lf 1135041812513980596) (lf 17181311056) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 97316511015053) (lf 918844288233209928) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548349) (lf 7084369473998944649260) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 140753058881640) (lf 1826911) (lf 1826911)) (lf 141304359002353)) (node (node (lf 8412526040113757855906) (lf 7527091316375616405520) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907840344261) (lf 7822338331533634011208) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 140753058463752) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309863)) (node (node (lf 130303739125901) (lf 112161863598126) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 1062934733606715404) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 134152230699030) (lf 139104127590573) (lf 139104127590573)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 1360112928808026126) (lf 117659958689846) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1663119) (lf 11812167700) (lf 1663119) (lf 1663119)) (node (lf 1925295) (lf 140749300858916) (lf 1925295) (lf 1925295))) (node (node (lf 9887797105876965343236) (lf 756694358199435294) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512784544503578646) (lf 8265096195010743402526) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401673) (lf 138001863278660) (lf 5973401673) (lf 5973401673)) (node (lf 1144050111280365782) (lf 1153049061109858372) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10256777044239291965458) (lf 98965710602256) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8523341879) (lf 8265006131814288850990) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 96768029392904) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227907)) (node (node (lf 8486322024707295297670) (lf 9372080975723843518480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 9372081019704308629600) (lf 15503794375) (lf 15503794375)) (node (lf 7584161865) (lf 1107982274752593932) (lf 7584161865) (lf 7584161865)) (lf 3522875))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 97318524493969) (lf 123158724870216) (lf 97318524493969) (lf 97318524493969)) (node (lf 12396644407632368042000) (lf 135250333057046) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248952497) (lf 9076861023945032040484) (lf 17248952497) (lf 17248952497))) (node (node (lf 17043571204103) (lf 954870334661230632) (lf 17043571204103) (lf 17043571204103)) (node (lf 105565331554472) (lf 7822230227550390878248) (lf 105565331554472) (lf 105565331554472)) (node (lf 1827037) (lf 1062958374113345606) (lf 1827037) (lf 1827037)) (node (lf 1007731) (lf 134148203937872) (lf 1007731) (lf 1007731))) (node (node (lf 1302673) (lf 7822131135164449013776) (lf 1302673) (lf 1302673)) (node (lf 175926223028284) (lf 8265096207105371308084) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 134152230699016) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 15637749925) (lf 95668786282536) (lf 15637749925) (lf 15637749925)) (node (lf 57730333745223) (lf 108862053597192) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 1044931880103510030) (lf 15906726059) (lf 15906726059)) (lf 3211591))) (node (node (node (lf 4764803079) (lf 11275624488) (lf 4764803079) (lf 4764803079)) (node (lf 8855234388183685070992) (lf 131955757547606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972254741) (lf 1130512369261789222) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 107763951337540) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745353871) (lf 1080962874132160564) (lf 11745353871) (lf 11745353871)) (node (lf 2056381) (lf 9371864816135868874792) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 134150821412952) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131196) (lf 140753326932056) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29140078370853) (lf 9371720687753653223440) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 7822338327135587500096) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 127550328799240) (lf 7852564517) (lf 7852564517)) (lf 3440927)) (node (node (lf 33538124849165) (lf 109962706092076) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490503876) (lf 1130481581190922252) (lf 13490503876) (lf 13490503876)) (node (lf 139104396091627) (lf 17181310996) (lf 139104396091627) (lf 139104396091627)) (lf 3408215))) (node (node (node (lf 79791760605864921497911300) (lf 13691805772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987412517) (lf 7822194193255813709854) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 16845766736) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 135251742343256) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 963880284506996808) (lf 1204243) (lf 1204243)) (node (lf 4094074925) (lf 9371846803936382615596) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 1108015261108060268) (lf 8523604055) (lf 8523604055)) (lf 141304358904001)) (node (node (lf 1368103) (lf 7822284257551779889168) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 9371864833728054919240) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798663) (lf 140753863868424) (lf 7986798663) (lf 7986798663)) (lf 3391789)) (node (node (lf 103915728511117) (lf 131953073193006) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827885064449117683724) (lf 85221680775182) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167084) (lf 5906235414) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 97318524477583) (lf 139650191573046) (lf 97318524477583) (lf 97318524477583)) (node (lf 1826959) (lf 127553751547924) (lf 1826959) (lf 1826959)) (node (lf 2089135) (lf 90165859713060) (lf 2089135) (lf 2089135))) (node (node (lf 112711552835723) (lf 918841536971112478) (lf 112711552835723) (lf 112711552835723)) (node (lf 16577454263) (lf 8855446048566051340318) (lf 16577454263) (lf 16577454263)) (node (lf 6510288969) (lf 1130531062973005892) (lf 6510288969) (lf 6510288969)) (node (lf 1144050110474928310) (lf 1044943972181082182) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 253979) (lf 112159850332176) (lf 253979) (lf 253979)) (node (lf 12953575607) (lf 7822320302841473335342) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 140748494503944) (lf 17248821471) (lf 17248821471)) (lf 3416479)) (node (node (lf 57727112241161) (lf 98966650126366) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503909063) (lf 85221680726024) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404873) (lf 76971720179724) (lf 132506789404873) (lf 132506789404873)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 132503030849681) (lf 116561923440716) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 138000521789476) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314353) (lf 1044931881714122790) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 81604190059559036492267526) (lf 1144006675268616232) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 499739) (lf 7527172394363048755240) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 16845045840) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 1099005860212703312) (lf 2056435) (lf 2056435))) (node (node (lf 1843345) (lf 7084306408210998558736) (lf 1843345) (lf 1843345)) (node (lf 21475369022) (lf 7527136373262611120182) (lf 21475369022) (lf 21475369022)) (node (lf 1925283) (lf 107757508788232) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 3154485291) (lf 109962437656616) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 10402594824) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930667) (lf 78071231807502) (lf 68727060930667) (lf 68727060930667)) (lf 3375433))) (node (node (node (lf 2617434119) (lf 11677491246) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 138553498501216) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1044926383417786406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 1044943977013116998) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898509) (lf 1008906383028650038) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056383) (lf 8855446054063609479208) (lf 2056383) (lf 2056383)) (node (lf 8389369941) (lf 17180876888) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 9076861061328427384936) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044026257412) (lf 9297942718657935556624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 7896161332227578953792) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 17180524552) (lf 15638241477) (lf 15638241477)) (lf 3195173)) (node (node (lf 11068532857727317475340) (lf 123156845821996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15570903236) (lf 96767426265100) (lf 15570903236) (lf 15570903236)) (node (lf 130307900154029) (lf 140753326931988) (lf 130307900154029) (lf 130307900154029)) (lf 3359067))) (node (node (node (lf 1006739467) (lf 14362632278) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950764785684) (lf 8264925058224903012382) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804116164807) (lf 138004279984232) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800631) (lf 140753327489132) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801122323) (lf 1080976073842098252) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980123837) (lf 8855446056262632734764) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 140753327054956) (lf 1843423) (lf 1843423)) (lf 141304224555201)) (node (node (lf 56628540203047) (lf 7822320286348798918672) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182341) (lf 9371900864724097204300) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 96766418665484) (lf 16577798375) (lf 16577798375)) (lf 3522861)) (node (node (lf 130303739076749) (lf 109963242962996) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 138000521609230) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007367613317292) (lf 17180590102) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 117660629778496) (lf 11745452175) (lf 11745452175)) (node (lf 44535388905489) (lf 17181925396) (lf 44535388905489) (lf 44535388905489)) (node (lf 202317723697256) (lf 1107975676206120996) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 112711552835717) (lf 774711505823563816) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499317) (lf 6715389554328785485864) (lf 1499317) (lf 1499317)) (node (lf 1007709) (lf 1130537660042870852) (lf 1007709) (lf 1007709)) (node (lf 7986815065) (lf 1044943972181147718) (lf 7986815065) (lf 7986815065))) (node (node (lf 1269907) (lf 131951059927056) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 7896161322331974303790) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1098969576328445960) (lf 827459) (lf 827459)) (lf 3547567)) (node (node (lf 1333122667058069512) (lf 112160789856286) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1646665) (lf 90170355646472) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 9076861010750892507148) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 13087408144) (lf 11074117765) (lf 11074117765)) (node (lf 106114751766673) (lf 138552156323916) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1062939682415673380) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 1044926379995037734) (lf 16443662547) (lf 16443662547))) (node (node (lf 96216999387271) (lf 918828892922937388) (lf 96216999387271) (lf 96216999387271)) (node (lf 516123) (lf 8855337967672552390696) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 138004547862608) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675216444) (lf 140753326932048) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 319523) (lf 9297915697060171284496) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 7896161326730020814902) (lf 12953575601) (lf 12953575601)) (node (lf 1876069) (lf 140750642249736) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 11745468587) (lf 123156577386536) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 129752774836232) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722662989) (lf 1044913185855569934) (lf 62129722662989) (lf 62129722662989)) (lf 3539277))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 139654889193596) (lf 12148170899) (lf 12148170899)) (node (lf 120960574963908) (lf 1098969578946330662) (lf 120960574963908) (lf 120960574963908)) (node (lf 139104664461525) (lf 127555160834128) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1225023080250851340) (lf 954868685058244672) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1400987) (lf 7084360466799689891884) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1099005862830047336) (lf 16980386013) (lf 16980386013)) (node (lf 17249067255) (lf 1153056760375722092) (lf 17249067255) (lf 17249067255))) (node (node (lf 99517413499013) (lf 9297969740255699828752) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 8855446067257749012544) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 17180590088) (lf 15906676901) (lf 15906676901)) (lf 3326245)) (node (node (lf 97318390292621) (lf 98967723868206) (lf 97318390292621) (lf 97318390292621)) (node (lf 1925323) (lf 137998105182220) (lf 1925323) (lf 1925323)) (node (lf 139104396091597) (lf 1044926379994693654) (lf 139104396091597) (lf 139104396091597)) (lf 3318163))) (node (node (node (lf 11476787339) (lf 15033172035) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319574692) (lf 8264961087021922041886) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135254830145746) (lf 138005085290612) (lf 135254830145746) (lf 135254830145746)) (node (lf 69826975031351) (lf 891820484265033796) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10182981059645083369476) (lf 963886881576763476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1135012671898681516) (lf 7084369475098456277038) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17114587351) (lf 1107962482066030600) (lf 17114587351) (lf 17114587351)) (lf 1157564759124213952)) (node (node (lf 88859811120685952352403462) (lf 9371846788543219826704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 9298167931624653324364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892551) (lf 8560027917512914272268) (lf 1892551) (lf 1892551)) (lf 3391797)) (node (node (lf 8707709976289488486540) (lf 123157382692916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464516) (lf 1044920335231418382) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114734823) (lf 792724804888477732) (lf 17114734823) (lf 17114734823)) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 34637770711055) (lf 109963377180726) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097415308) (lf 91269867290644) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974447) (lf 96768029753380) (lf 1974447) (lf 1974447))) (node (node (lf 42332338626565) (lf 16912449603) (lf 42332338626565) (lf 42332338626565)) (node (lf 65424633159703) (lf 7822338308443889827870) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 17181925552) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323383) (lf 1044942872669519940) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47832447049751) (lf 92368640737296) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523358271) (lf 7527136368864564609070) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 11811340296) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 8486322024707362447522) (lf 9298113855443775946768) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 8855446079352376918102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 96766419206156) (lf 1908841) (lf 1908841)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 97318524526737) (lf 112163608428616) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750363153) (lf 10402594838) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248952557) (lf 9003056033251550101540) (lf 17248952557) (lf 17248952557))) (node (node (lf 918828891447050372) (lf 900827139132686376) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1581237) (lf 7084333443002902364200) (lf 1581237) (lf 1581237)) (node (lf 680011) (lf 108862053744710) (lf 680011) (lf 680011)) (node (lf 206715971502168) (lf 1153055658313941062) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10551960982613777399822) (lf 7084261372214724771856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 7822320306140008218676) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 11811880968) (lf 1990885) (lf 1990885)) (lf 3260681)) (node (node (lf 15637749927) (lf 138549069316126) (lf 15637749927) (lf 15637749927)) (node (lf 48933703852103) (lf 16845766664) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992018976014504) (lf 792724803412082702) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3293509))) (node (node (node (lf 1006706695) (lf 900827137522073616) (lf 1006706695) (lf 1006706695)) (node (lf 132504104607889) (lf 138552693194836) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 138000521805862) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 1153049059096592422) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 918829992434565166) (lf 11745222795) (lf 11745222795)) (node (lf 1548467) (lf 8265060171711282511912) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 127553751547992) (lf 1663131) (lf 1663131)) (node (lf 141304224719037) (lf 140753058463832) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1400995) (lf 7527046280379342618640) (lf 1400995) (lf 1400995)) (node (lf 2105537) (lf 7822320312737077985344) (lf 2105537) (lf 2105537)) (node (lf 7315693637) (lf 1098987168514752520) (lf 7315693637) (lf 7315693637)) (lf 3293463)) (node (node (lf 8633859947400709554314) (lf 98967589650476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 17181138952) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68726792429613) (lf 90165322481684) (lf 68726792429613) (lf 68726792429613)) (lf 3391829))) (node (node (node (lf 40134926016521) (lf 13423370312) (lf 40134926016521) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 9371702681051725103134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 108863463579718) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 127555160834136) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 11879456911) (lf 954873083104755784) (lf 11879456911) (lf 11879456911)) (node (lf 4362575925) (lf 8265006130714777223212) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 140754334580840) (lf 6510338135) (lf 6510338135)) (lf 141304359002337)) (node (node (lf 8412490009117514285188) (lf 7822239221555506102288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713432342661) (lf 8265060189303468556360) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1108015258624950280) (lf 1892455) (lf 1892455)) (lf 3326247)) (node (node (lf 103915728511141) (lf 116559910174766) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162573) (lf 1130533258238197772) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 135251742343190) (lf 130307497500845) (lf 130307497500845)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 1360121175480811534) (lf 123157516910646) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 1827015) (lf 16845766676) (lf 1827015) (lf 1827015)) (node (lf 2089191) (lf 882795692287361060) (lf 2089191) (lf 2089191))) (node (node (lf 81000834017446539126980612) (lf 819744752982736926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388647) (lf 9298113863140357341214) (lf 12282388647) (lf 12282388647)) (node (lf 53332287332425) (lf 107762542116932) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365750) (lf 9076861041537218084932) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10256777044238822162438) (lf 100065222246416) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228243487) (lf 9298023799943902789678) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 90165322481672) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260675)) (node (node (lf 1384489) (lf 92369580261406) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 129752774959212) (lf 13490512007) (lf 13490512007)) (node (lf 7584161833) (lf 140749300662284) (lf 7584161833) (lf 7584161833)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 132503030849705) (lf 131954818023496) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396716465226405969936) (lf 17181925398) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347177) (lf 1153051257985663012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 25840603766799) (lf 963862690173468712) (lf 25840603766799) (lf 25840603766799)) (node (lf 516157) (lf 9297969753449839362088) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 1130533262130511942) (lf 1810643) (lf 1810643)) (node (lf 1007723) (lf 135247849783376) (lf 1007723) (lf 1007723))) (node (node (lf 1581215) (lf 9297870661063897497616) (lf 1581215) (lf 1581215)) (node (lf 175926223028284) (lf 9298167918430513791028) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 135251742343176) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 15637815465) (lf 98967321215016) (lf 15637815465) (lf 15637815465)) (node (lf 48933166964745) (lf 138001997414408) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925323) (lf 1098975075632054286) (lf 1925323) (lf 1925323)) (lf 3260743))) (node (node (node (lf 1543626759) (lf 11544059948) (lf 1543626759) (lf 1543626759)) (node (lf 8855301943827497320592) (lf 138552827412566) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 64327403610133) (lf 137999850012710) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566517) (lf 107763951403076) (lf 8389566517) (lf 8389566517))) (node (node (lf 6420178585566483398790) (lf 1144013272338382900) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564851) (lf 8265096200508301541416) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 138005084799064) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345000124) (lf 140753863868504) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 55528894341157) (lf 6715398548333900709904) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 8265060184905422045248) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 129749620490248) (lf 6778560549) (lf 6778560549)) (lf 3473695)) (node (node (lf 59926403915789) (lf 112161729380396) (lf 59926403915789) (lf 59926403915789)) (node (lf 127556839325892) (lf 85221546557452) (lf 127556839325892) (lf 127556839325892)) (node (lf 132507057873101) (lf 127550328799252) (lf 132507057873101) (lf 132507057873101)) (lf 3424599))) (node (node (node (lf 9740205152082650513412) (lf 14228414548) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 8264916051025648255006) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 11812429912) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800691) (lf 17181311064) (lf 8523800691) (lf 8523800691))) (node (node (lf 1543675923) (lf 1080973869248479299) (lf 1543675923) (lf 1543675923)) (node (lf 8389107765) (lf 8265060173910305767468) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 1108015258960576620) (lf 6376054815) (lf 6376054815)) (lf 141304358772929)) (node (node (lf 30239724216359) (lf 9298023783451228373008) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 8265105225299742343240) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 792711609138135052) (lf 7986798631) (lf 7986798631)) (lf 3440941)) (node (node (lf 130304812916909) (lf 138550143057966) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 747682759824424974) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 127550328799254) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 11879702695) (lf 109964048269376) (lf 11879702695) (lf 11879702695)) (node (lf 122059348295822) (lf 129752774836244) (lf 122059348295822) (lf 122059348295822)) (node (lf 1144046262452797614) (lf 1044925280483409956) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 95117487743109) (lf 1008895937332641822) (lf 95117487743109) (lf 95117487743109)) (node (lf 16577388711) (lf 9298167906335885885470) (lf 16577388711) (lf 16577388711)) (node (lf 778333) (lf 1062957274601717828) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 1062958370958999622) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 221203) (lf 116557896908816) (lf 221203) (lf 221203)) (node (lf 12953575599) (lf 8265042160611307880494) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 96768163627016) (lf 17248821469) (lf 17248821469)) (lf 3449251)) (node (node (lf 57727112224777) (lf 100066161770526) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430036103) (lf 137998238859272) (lf 14430036103) (lf 14430036103)) (node (lf 132506789388457) (lf 1107962482066587660) (lf 132506789388457) (lf 132506789388457)) (lf 3473729))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 106114751766697) (lf 117661435084876) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704933395) (lf 90170356006948) (lf 5704933395) (lf 5704933395)) (node (lf 1153054011597586608) (lf 1098975077242667046) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 9961448974183116652550) (lf 1144021519011135528) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1007677) (lf 7822320299542938452008) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 127553751547984) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 140753058463824) (lf 2056427) (lf 2056427))) (node (node (lf 1843393) (lf 7379454313390888255504) (lf 1843393) (lf 1843393)) (node (lf 21475369020) (lf 7896107283534492270646) (lf 21475369020) (lf 21475369020)) (node (lf 1990851) (lf 107758045659144) (lf 1990851) (lf 1990851)) (lf 3490065)) (node (node (lf 3020251147) (lf 112161460944936) (lf 3020251147) (lf 3020251147)) (node (lf 44535120437257) (lf 16845045768) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722712141) (lf 1044913185855504398) (lf 62129722712141) (lf 62129722712141)) (lf 3391821))) (node (node (node (lf 4764917767) (lf 12080930868) (lf 4764917767) (lf 4764917767)) (node (lf 3691421747) (lf 139653010145376) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 1130531060959739942) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 1107994371796418630) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361898505) (lf 1144014371850010678) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466539) (lf 9298167911833444024360) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 17181925464) (lf 8389369933) (lf 8389369933)) (node (lf 1720444884832141374) (lf 1153055660595642472) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 99517413531813) (lf 9371729694952907980816) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 8265096213702441074752) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 127550328864776) (lf 15638241445) (lf 15638241445)) (lf 3227941)) (node (node (lf 11068532865973856059404) (lf 131952938975276) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679563) (lf 138000521592844) (lf 1679563) (lf 1679563)) (node (lf 139104396091621) (lf 90165322481686) (lf 139104396091621) (lf 139104396091621)) (lf 3391835))) (node (node (node (lf 2885804043) (lf 14362001475) (lf 2885804043) (lf 2885804043)) (node (lf 12148170917) (lf 7379508364282998194206) (lf 12148170917) (lf 12148170917)) (node (lf 135804653068487) (lf 129754184507500) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 140753864360052) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122309) (lf 1144026468625399884) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685058221) (lf 9298167914032467279916) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 140754334679156) (lf 17114603743) (lf 17114603743)) (lf 141303419248833)) (node (node (lf 88858040197222780681601030) (lf 7896107262643771342864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172896167502018) (lf 8265105227498765598796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 792723703766220812) (lf 15638257863) (lf 15638257863)) (lf 3359023)) (node (node (lf 6936768500368374268044) (lf 112162266251316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 882790748645785614) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114734827) (lf 140753058463766) (lf 17114734827) (lf 17114734827)) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 11745419407) (lf 123158187999296) (lf 11745419407) (lf 11745419407)) (node (lf 62128917192781) (lf 91269867290646) (lf 62128917192781) (lf 62128917192781)) (node (lf 202317723697232) (lf 140748494864420) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 774698310208405636) (lf 819747502097350696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953510057) (lf 7379472340983537303592) (lf 12953510057) (lf 12953510057)) (node (lf 761883) (lf 1107993270875504708) (lf 761883) (lf 761883)) (node (lf 7852597337) (lf 1062958370959065158) (lf 7852597337) (lf 7852597337))) (node (node (lf 1269899) (lf 138548129792016) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 8855446057362144362542) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 140748628738056) (lf 843843) (lf 843843)) (lf 3383707)) (node (node (lf 97318121824421) (lf 116558836432926) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453701) (lf 91269867290632) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461608) (lf 1153051256375050252) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3178821))) (node (node (node (lf 13221601413) (lf 756694357259911184) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607917) (lf 139651667968076) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309215443) (lf 140754334023716) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 140748629082150) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 918841537910636588) (lf 9731956871) (lf 9731956871)) (node (lf 1007679) (lf 9298059825442386935848) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 138005084799056) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 1108019656671526992) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 352291) (lf 9371702673355143708688) (lf 352291) (lf 352291)) (node (lf 17248559295) (lf 8855392018564662329398) (lf 17248559295) (lf 17248559295)) (node (lf 7315726437) (lf 108857020432392) (lf 7315726437) (lf 7315726437)) (lf 3277077)) (node (node (lf 11611234443) (lf 131952670539816) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 138004547862536) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722662957) (lf 1098956382189322254) (lf 62129722662957) (lf 62129722662957)) (lf 3178833))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 6346436652957855711262) (lf 16308936883) (lf 16308936883)) (node (lf 134155184283858) (lf 1130537658029604902) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104664461493) (lf 129754184122448) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1225023080250851336) (lf 963875884313002048) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 2056363) (lf 8264952087519248678956) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 1130537662458789992) (lf 14832804045) (lf 14832804045)) (node (lf 141304358953151) (lf 1153056760912593012) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 125906229502117) (lf 9371756716550672252944) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 9298167925027583557696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1062977062656868360) (lf 16443547845) (lf 16443547845)) (lf 3162407)) (node (node (lf 130304007577771) (lf 100067235512366) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663115) (lf 85221547114508) (lf 1663115) (lf 1663115)) (node (lf 139104396091565) (lf 108863462883350) (lf 139104396091565) (lf 139104396091565)) (lf 3375457))) (node (node (node (lf 7453250302387237781643) (lf 15033983072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 9371765731446508404766) (lf 1499191) (lf 1499191)) (node (lf 135254360342726) (lf 135251742646390) (lf 135254360342726) (lf 135254360342726)) (node (lf 140204310421719) (lf 107758045757508) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30238650327059) (lf 1008923975214694486) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564735) (lf 7379517380278345973806) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 140746883694600) (lf 14967038111) (lf 14967038111)) (lf 9482770506746634698944)) (node (node (lf 100617059377319) (lf 8855355968876922372112) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172895966150788) (lf 9371954907919625748556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892519) (lf 1153011673955860492) (lf 1892519) (lf 1892519)) (lf 3424565)) (node (node (lf 8707709974640019669132) (lf 131953475846196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 1130531059349127182) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974503) (lf 747687703466000420) (lf 1974503) (lf 1974503)) (lf 3285391))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142112669538808283150) (lf 112162400469046) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1663175) (lf 11811381268) (lf 1663175) (lf 1663175)) (node (lf 2089195) (lf 1044931881579905060) (lf 2089195) (lf 2089195))) (node (node (lf 42334217707533) (lf 17046986878) (lf 42334217707533) (lf 42334217707533)) (node (lf 11437260579116744491030) (lf 9298077834343338311710) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348809) (lf 1130512371275055172) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310192311) (lf 1062957271447437380) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256632915856606773254) (lf 94567664025616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309039) (lf 7822284274044454305838) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 5368889352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195139)) (node (node (lf 8486285992611741450374) (lf 9371900831738748370960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 9371954913417183887446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584161895) (lf 1044931879969292300) (lf 7584161895) (lf 7584161895)) (lf 3391803))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 132503030849709) (lf 116561655005256) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843385361) (lf 127553751547926) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248952553) (lf 9076843009546522525732) (lf 17248952553) (lf 17248952553))) (node (node (lf 918828891648401540) (lf 918826688060915747) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482921) (lf 8264925063722461151272) (lf 1482921) (lf 1482921)) (node (lf 1007691) (lf 138001997561926) (lf 1007691) (lf 1007691)) (node (lf 1024123) (lf 127550328864848) (lf 1024123) (lf 1024123))) (node (node (lf 12819095695) (lf 7379409277394614468624) (lf 12819095695) (lf 12819095695)) (node (lf 9371810785588483047582) (lf 9298059832039456702516) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876131) (lf 127555160834056) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 11879653541) (lf 139648580960286) (lf 11879653541) (lf 11879653541)) (node (lf 57729796874311) (lf 107762541953032) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941739) (lf 96766553358350) (lf 1941739) (lf 1941739)) (lf 3342661))) (node (node (node (lf 1543577607) (lf 10940039198) (lf 1543577607) (lf 1543577607)) (node (lf 7084346957107568115856) (lf 139652204838996) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 48933972369429) (lf 882796796832153638) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 9076861025044543668262) (lf 2007157) (lf 2007157))) (node (node (lf 10671480967) (lf 1144009973803499566) (lf 10671480967) (lf 10671480967)) (node (lf 1548459) (lf 8855355982071061905448) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 138004279394392) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224653501) (lf 1099008059235991640) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1466531) (lf 8855211853688846254096) (lf 1466531) (lf 1466531)) (node (lf 17248559281) (lf 8265042170506912530496) (lf 17248559281) (lf 17248559281)) (node (lf 7315693605) (lf 140750776483848) (lf 7315693605) (lf 7315693605)) (lf 3359007)) (node (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 17181925384) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 11811815444) (lf 68726792233005) (lf 68726792233005)) (lf 3424597))) (node (node (node (lf 9740061023700435124228) (lf 13691543628) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1482805) (lf 7379472335485979164702) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 138001998282822) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 129754184122456) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 11879456909) (lf 954873085252239432) (lf 11879456909) (lf 11879456909)) (node (lf 4362575917) (lf 7527172396562072010796) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 1130537662727225452) (lf 8523620447) (lf 8523620447)) (lf 141304359002305)) (node (node (lf 8412526037914533249156) (lf 9371765723749927010320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 8855355999663247949896) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 140753326931976) (lf 7047274567) (lf 7047274567)) (lf 3457321)) (node (node (lf 97318390243469) (lf 117659421818926) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 1130537656284774412) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 17181310998) (lf 139104127393965) (lf 139104127393965)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 1360121175480778766) (lf 131953610063926) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 14966907023) (lf 16844980244) (lf 14966907023) (lf 14966907023)) (node (lf 17114652847) (lf 1153029267752779812) (lf 17114652847) (lf 17114652847))) (node (node (lf 95117487743115) (lf 864780749256523806) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577388723) (lf 9371900839435329765406) (lf 16577388723) (lf 16577388723)) (node (lf 6510288981) (lf 138001863344196) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280234678) (lf 1153051260133146692) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10256777044239291965446) (lf 105562780467216) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341871) (lf 9371810776238875213870) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457315920) (lf 90165859352584) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293443)) (node (node (lf 22542605918217) (lf 94568603549726) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 85221546491912) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047028777) (lf 882782498684698636) (lf 7047028777) (lf 7047028777)) (lf 3375425))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 106114751783057) (lf 138551887888456) (lf 106114751783057) (lf 106114751783057)) (node (lf 12396716473473078755344) (lf 747687708499165220) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507057856689) (lf 96768163971110) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 25840603750411) (lf 1080971124227833896) (lf 25840603750411) (lf 25840603750411)) (node (lf 499763) (lf 7379562412976084877352) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 140754334302278) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 17180590160) (lf 2072827) (lf 2072827))) (node (node (lf 1843359) (lf 9371657637358869921808) (lf 1843359) (lf 1843359)) (node (lf 175926223028284) (lf 9371954894725486215220) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892515) (lf 17181310984) (lf 1892515) (lf 1892515)) (lf 3162383)) (node (node (lf 1044931881915957412) (lf 100066832859176) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729259986953) (lf 10402529288) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925291) (lf 140749300678670) (lf 1925291) (lf 1925291)) (lf 3293511))) (node (node (node (lf 2617368583) (lf 11543273516) (lf 2617368583) (lf 2617368583)) (node (lf 8855301943827497287824) (lf 139652339056726) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 64327135043605) (lf 91269867700262) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564533) (lf 140750643134532) (lf 7852564533) (lf 7852564533))) (node (node (lf 1187857) (lf 864791194952532022) (lf 1187857) (lf 1187857)) (node (lf 1564843) (lf 8855392010868080934952) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 135250333057112) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513899808129212) (lf 140753998102616) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274378863047984037892) (lf 7084333429808762830864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 8855355995265201438784) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 134148203872264) (lf 15906709733) (lf 15906709733)) (lf 3490079)) (node (node (lf 11068316684945203691532) (lf 116559775957036) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127556839325892) (lf 137998104690700) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127639757) (lf 135247849717780) (lf 139104127639757) (lf 139104127639757)) (lf 3490135))) (node (node (node (lf 9740205152083120300038) (lf 14227767363) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11363464594523139899412) (lf 6715398556030482104350) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103367511432038939215151174) (lf 16845766744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896951) (lf 140753059053672) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 1144024269602144328) (lf 14161436819) (lf 14161436819)) (node (lf 8389107757) (lf 9371864818334892130348) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 1130538762238869612) (lf 8523603999) (lf 8523603999)) (lf 141304224686305)) (node (node (lf 56628003282983) (lf 9371810759746200797200) (lf 56628003282983) (lf 56628003282983)) (node (lf 117111747289221) (lf 8855446071655795523656) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 9076437672385918910476) (lf 6912794663) (lf 6912794663)) (lf 3457325)) (node (node (lf 130304007577741) (lf 139649654702126) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 1130494775464869902) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368015970476) (lf 135247849717782) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 12819243183) (lf 112163071557696) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 138004547862548) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 1062939679261327396) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787525) (lf 1080950779504255006) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107989974220161190) (lf 9371954882630858309662) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761939) (lf 1130533261996294212) (lf 761939) (lf 761939)) (node (lf 7986913385) (lf 1107994367903793222) (lf 7986913385) (lf 7986913385))) (node (node (lf 221195) (lf 117657408552976) (lf 221195) (lf 221195)) (node (lf 12953575583) (lf 7822338317239982850094) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 91264834125832) (lf 140752589668572) (lf 140752589668572)) (lf 3482023)) (node (node (lf 1333122667058085924) (lf 105563719991326) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 15503777927) (lf 10402037768) (lf 15503777927) (lf 15503777927)) (node (lf 128108474212521) (lf 140746884251660) (lf 128108474212521) (lf 128108474212521)) (lf 3506497))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (node (lf 97318390276241) (lf 123158993305676) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430150867) (lf 137999715794980) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395719213236274) (lf 140749300875302) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 96216999387275) (lf 810742501865848876) (lf 96216999387275) (lf 96216999387275)) (node (lf 516147) (lf 7896107275837910876200) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 138004279394384) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 1099008059235991632) (lf 2072701) (lf 2072701))) (node (node (lf 123158188507280) (lf 7527028265980833103888) (lf 123158188507280) (lf 123158188507280)) (node (lf 1581247) (lf 8265042165009354391606) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 1044942872669356040) (lf 1990819) (lf 1990819)) (lf 3522833)) (node (node (lf 3154468875) (lf 116559507521576) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745221) (lf 127553751547912) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478797) (lf 1107963581578215438) (lf 68726792478797) (lf 68726792478797)) (lf 3457357))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (node (lf 7717953587) (lf 138554572243056) (lf 7717953587) (lf 7717953587)) (node (lf 134705007206597) (lf 1062940781927301158) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 140750777352262) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 44531361882121) (lf 900825489529700416) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466523) (lf 9372080988917983051816) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1062977065811017832) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 1153056760107286632) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 95119098552453) (lf 7084360451406527102992) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 9298113881832055013440) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 129749620555784) (lf 16443613413) (lf 16443613413)) (lf 3260709)) (node (node (lf 11068532865973856010252) (lf 138550008840236) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 1130511268005314572) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 1044925280483049494) (lf 132507057823949) (lf 132507057823949)) (lf 3490139))) (node (node (node (lf 9597722763) (lf 15033172003) (lf 9597722763) (lf 9597722763)) (node (lf 12685058213) (lf 7822230222052832739358) (lf 12685058213) (lf 12685058213)) (node (lf 1108007568553951430) (lf 138004548419692) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975260727) (lf 140753998577782) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1243022085866012676) (lf 963886874261880867) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16980091061) (lf 9371954890327439704108) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 140754334695542) (lf 15101321375) (lf 15101321375)) (lf 1157564759124345056)) (node (node (lf 88859811084653856798556166) (lf 8855337954478412857360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 8855401037858544992332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 738667310071709708) (lf 15638257831) (lf 15638257831)) (lf 3408175)) (node (node (lf 8707709976289488486564) (lf 116560312827956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 85221681266702) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974507) (lf 1108015258624950294) (lf 1974507) (lf 1974507)) (lf 3309929)))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 7010555477762724118670) (lf 131954281152576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395921) (lf 11811381270) (lf 53331750395921) (lf 53331750395921)) (node (lf 202317723664464) (lf 1044925280483475492) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 918813498284261508) (lf 864783498371137576) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1581239) (lf 7895981175048344272936) (lf 1581239) (lf 1581239)) (node (lf 778315) (lf 1130538759554515012) (lf 778315) (lf 778315)) (node (lf 206716105818216) (lf 140750776631366) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1302559) (lf 139647641436176) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 9371954891426951331886) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 107763951239176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 11342766245) (lf 117658348077086) (lf 11342766245) (lf 11342766245)) (node (lf 48933166964805) (lf 11811381256) (lf 48933166964805) (lf 48933166964805)) (node (lf 8855486620552901755048) (lf 1153055654421626892) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 774708755769425936) (lf 13221798021) (lf 13221798021)) (node (lf 132503030833297) (lf 117661971955796) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 96768163627035) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 1044926379995103270) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671497359) (lf 1144008874291871788) (lf 10671497359) (lf 10671497359)) (node (lf 417835) (lf 9371846801737359360040) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 138005219033168) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 140753863868496) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 417827) (lf 6420241635954756255760) (lf 417827) (lf 417827)) (node (lf 1581245) (lf 8265105215404137693238) (lf 1581245) (lf 1581245)) (node (lf 7852597349) (lf 108857557303304) (lf 7852597349) (lf 7852597349)) (lf 3326229)) (node (node (lf 15772000427) (lf 138549740404776) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 134150821412872) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930637) (lf 9076861011850404134926) (lf 68727060930637) (lf 68727060930637)) (lf 3211601))) (node (node (node (lf 108862792384647) (lf 12886237248) (lf 108862792384647) (lf 108862792384647)) (node (lf 12282388627) (lf 6715371534432717832222) (lf 12282388627) (lf 12282388627)) (node (lf 134154714497220) (lf 140754334040102) (lf 134154714497220) (lf 134154714497220)) (node (lf 139104664330421) (lf 134152230699088) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1225023080250834952) (lf 1080969474624847936) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 2056347) (lf 8855247897879028072492) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 1108013062084804712) (lf 16980353237) (lf 16980353237)) (lf 17249067199)) (node (node (lf 125905692565637) (lf 7084369458605781860368) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115941660810297348) (lf 9371954901322555981888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1099005860212703240) (lf 16443547813) (lf 16443547813)) (lf 3211559)) (node (node (lf 95119232770189) (lf 105564793733166) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1044920335097200652) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 11811815446) (lf 132507057627309) (lf 132507057627309)) (lf 3408225))) (node (node (node (lf 1155085) (lf 16107462768) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 8265006123018195828766) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254830145734) (lf 138005219508342) (lf 135254830145734) (lf 135254830145734)) (node (lf 140204310421687) (lf 1044942872669454404) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47830836371475) (lf 1080981565829988419) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592311) (lf 8264961095818015064110) (lf 4362592311) (lf 4362592311)) (node (lf 2089183) (lf 96766552817672) (lf 2089183) (lf 2089183)) (lf 1157564758318907584)) (node (node (lf 100616656707719) (lf 9298077826646756917264) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 9371909876321398472788) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 792724803277864972) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 8707709976289488437388) (lf 138550545711156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062962225558880396) (lf 1062934733740933134) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175128751) (lf 747687704002871332) (lf 16175128751) (lf 16175128751)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p31668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3712817ce130aea050c0d28dd50312011c13e829500de386c38f846b102e1d0408680ed1b893ea67d4879ea05b00b4805502b8aee068c319859ca05304ec2b781788ad715ac7d25027903e1f7c284502588ca1a42811c7290f1a1ec47d743819c22012c709806f0e521e343d883811ba940861a5856b08ce0e121c0c34b08d20e0280fc2151ec91fe668687f9032637f4709869b0d3a386c70c8e1d0c720a547df47f98ff240461e18e128ff3010c80f805d1bfa37542b48dc5005201b439487270f1a1f6c3fc87630b22185c8088e1ca03f4064708856700864076804806ca037205c38f806ca03300a46e241db83d6076c17050178692384c6e2846908960e141af90159e5e1eaa809c7db0ec5404609d81791ffa05dc13e8e1b0402403e2bc86db1f7e07be298861481430024009853d1c2e15040f78e0d07f20282806c5eb0a621982805c3490a9211241af50098e521e343d88382a00f0d2c1c0447f86961eb41c0447d88fa12d423f5005886e11ea801c6390aba14e2800c44b06bd3bd61a88ef49fff00b40364ffd850a3fca7fdc02b004e35da7fcc56b08da0e127fbc7db0e4d3fd62a885a09fe704ec7f74731901a1cc27f8c95b00d92cee22f844d16753fbe2b4805302f13fb631c86908ec31d847f5c7fd0e853fa627c838908ed3cb602e8f2c9fcf13f423d4adb95c22c8c1778ada95c30ba417282e715c13f9625884ab063e1b827f1c14100760582334c30309d23dfa332c3d5082917ce33485250cc917be2f985230bdd3f8635384d5010e3ddc2e381d51fbf208c3b7c8050edd3f76326865116ad1dce3cd87729fb706cc1064fd98ac205a27ebc07701393f5631c855d0cc53f4e149828f05c13f4629b80229f9f148429186149f9b15641fc85f29de308343548ef09f971e343fc4fc98ab23c6a7e3c8170f520e0a0a7c139006207340a74fc580ee03327e1c07701413f0635886af0df51a4e31c86668d1f1a3c29586928317050c2c0818a8f1720d4160879b0f151e0e40987829f7f15e436d868c9f7b07dc0ff81bd013d3eee03b809e9f73047404f4fb7887219127cdcf9b1cb53ed60a281bd00453ece36d86149f4b012c7d243398dbe0ce437f4fb1802e14e27d7c56f07070d2c1c14217842e1b7c30a4fad8696015c1c24fab828615f429c495b8eba1c7a4accfab12b6192c4ac4fab8c9a19444c2475380d61d4c7d4c8190e413e9e3ae87f29f4b0d2c1c18fa380d63e863d488170e3d3e7e1e083a717593e760dd821e8f8f114441088130f8d3bb63538eec9f37397c34b8e609f3314e4359863f098d3e5e2b8859c903b0c041964713903a1c4c3ef850a9f2b2084408c6a10e2b1c544084f9385d21ae27c8c34906b93e3e40b87a89f1b12cc26283fc9f1704e40a746b98d4e1ae27c4c6a705da1ae27c2c6b31f093e1e1a4854107660d72396c72d0ea93e1631d84c69f0706ec03d80cc9f03197c36640a789fa04a2051c0a30016029a7bfc4990a153df626e836107f93dee35884fb0d0e1b827aec3011eb93de632d86550a713dde17785c70d793dd6286849986620fbe3f287e70f2d0fae1f5849907dd3dce26a85bf1dd93dc623887cd0e951b3e27086ce9edf1abc36686cf0c72155c29c47098e421c1e00387090e0d3db628686d91ed73b843ee4f698aa60dd26ecc543029d36860238da10096035c6f44da181ae011c02480450086377c6ec8da10286160c0d0818688af115422b84c69ecf141409b4f65828615dc0d181869ec715442ce4f6184c20b827afc4dd08013d7617483309eb70d440a0803f00453d662ac83f506e93d5e26e84c69eab158401f83788eb720643a947118e221d6a39fc0f90e221cfa03ec11d00f93cde06781369e533cdc1af47479e521d1a6d0cda1042637627a9c4d91ea30f541fe4f459e8a1d1a38ec7470e3a3d3e3ee850c9e9b133c5174f4b8afa062a7a4c14303153d1e09789969e8b20ac3ee4f438a62198a7a0c4dd08b53cfe795850c9e7b04b44d34f3b8286160c0c54f398f421cb6406872c9e6f03ec79ac7a31e671ff439e47fb901a1fea798c6af0d9d3cbe40c879e9e5b160c0c447c990561f223b5c81f0ed53cae77587de9e5320ac40d47cf8fce1f3a3e6c7150f993c9e4d3812d14451e963d287db0eb13c9627084029e470bc47864f218f3e20643fa4b03860a0c3c5814f1f8c9a0bb435d4f1d8b1a052c7034f1b8b4e17aa78cc8030c393c5e3be881310413c562b9859a9e271544331852b0b351696290868c8b47168c29085a4905315e43464803905220ac3ff47178e2e200a788cee110353c3e0a2814705c13c360dd81fa9e171abc17c85e70da13bde17f8ef69e131c5c39980da8e6b3be419647198f2e036c38c87349e0f1e443bdc81f0ef50d561aa8357098d3c16242843308a5200640086209e0717040ea4f0184b23bf277fc2e9145d3bf60dd82f505c13bee353864d065a1ae477cceeb0f213bde12a828a9deb15741bd4ef38ea21d7640b875c8fd70cd41994799865a1c6e38d87988e0b1c143f5851e9de31b644188779900a1de23bac82b0ee93bbe21b845c9ddb187435e880190023bae40f881c9dd3044c1818331024a3b9e3c78ee590561d1a771c8330e9f1f9c3a74ee1905620a276fc331066b20a4415878e86670cd415683328a23044c27483030245143e28884950a1d) (ReplayFast.packedGroup 6 0x40620c4cfa70b2102862bc86db2041000e6868f650e4e06346868003032637f4050805d1e52386c34d8e12821b050c14a8581030902866ea8dc5000634347088727032637f40a1818d1c0a04340508e1b052a160410a81848143000c6868727032637f402c8da3075e11b428d80d1014235da086cd0d01da000c70883af06961c9c0c98dfd028606347948e1b1ff211b43d687fd0e86043413e857d03113ca60a18f288e4f343400190110e4d386622887df0f8b207c3e247279a1a384c70c87269c3b03940664e1988ca000c34d869d1c36386470e8dd51b8a18e4038827d1f7d40061a485412001408e08f81368e4f384c6868dd500061a6c70d869d1c32408c6fe804920aa000c8118dfd0ad21ca4393878d0fb61ec43b18ff304fa3fb42bf8e111edb0d2c7b650238b020a547f6502183de1a2a1afc34906bd05e609d8178a03b159c80450198db61a2a3fcc0d100d502860678e05000602843fc50178aae40e27f8c567070501c60238fcb00e23fea7e5c02900d9031606280229edb11a41c24f65808e3752796d0270f893ca62c0903e9c2b16a42634e0d8e523f2c2c84c379f5201b223ac47520ad000e0018e15186e0e6c8124c37a06a3852207c40f098d30d626e845c8f0b139c7b6472f87aa131a392c8170e5d118e4158785058101c63a187fd0e49000e70a800300e2016c6d18d0d1baa01746fe85750086384c70281ad209a38347f8839108c6386c142846b208a0d2429d80631b89118e31481ad186e30d42ce852508c61a4406780d1051e0a4c6bb81db1c2f0d0412847a98aea41023cfc0ed089600dc07d474181ce07f2038ce1500e2000a39dc4f30a2d03de31c868a80e301c46fe80431baa3434708856f0696384c23483850f52205c38f87410f5a1ff43a187ab10321cec6e2802901da043413e8e0506820aac13380f68e83063482a4071834a15dc038905a8a3700a428d80688e7b169c31185ec8a3314641c1451b8e521e343d8900688c7154c2a88e0d20923862001c0031a19117e0a18f2c8703117c256846286f70d441bd435d8ae616720bdc4bd096e11da037c79f1032015c8234063806e112c076835f021a1e7440b874080073854001817b00c601bc70b85450a363832108c351007a408a0bdc17b070237f4708804b1c26084470d902108ce1eb46e28dd50ffa03b4142874302190846702818d00c614ec817417b9c22406402580630a324072031c0cf06ba06340318d7701a238146d18341043218a4127406386ba018c030818d019e084470290170e7a384c6fe8e1b0ada4134706834902760d04794827d1eca08040bd875f10321e7c8184f2986920aac1338e131b8a3754076844b1e513d96821824e8e7b0d740c69017209a38342ba8e0500c6033c61b8c351c2640cc3d187fd0e7a0d04314859d04a2154470c844920ca0aac1338dc51eca3752832c28f0526076a82fc6410d19405e1ae821100c601847088dfd0ade0d2c702818d1c2637146ea80ed08d2405c1c28e0d0f5a154c3fe8743021a0a1470d902f8ae640ba7fdc0ed02193d9607680fa84230d740c680cf028615dc0c38189063638141088c37186a0d0414682e103d6410c128435d86ba01240228f651bf93fc60d690430b450d767fd8e1b06ba37f46ea90190ada04ec1428ff102f10d7680c90651aee417c70880cf06b941960688f659c0a418c6d1435d9c0a01b40d1904d1c1a0d247b285750e422064709879f20160d7470c83df0aa2167411380a2a0c7084c7b250618a5a14bc011505f80963fec70d83811bfa375482ec34b050a3fe48149013a0261eba82dc59d0b46154c1e5503786a6153c01e83c720470fe41bc4ffb870237f48118e11206e0d4c2b98c37186a00940168ffb1c1a154c1e3839906f211cc23a905987ee0fcc26350379c26012481b50418aa6410282bc473098d40de81b806ca0470e046fe80492046012482ad01900d9414e27c84c688ff1d0c3fe847ea0373ebc80d87a88703407c70240039c2a000c1c08e05031a14ec2b89044a09f012c8104381a09e01bc1c050518a323e92827ce170a8a38341c0851ba06a41321c0ce110096384c000851b0a321ca43c687b1070a11a46ea40039c2a000c1c0504b878e167a824c047209540ae0a181888007000c2ba818d1c264134706802d205637f402480710b3a15448248e18a057000c7098575205541362ba83c70aa61682815c143031a061c70282131b46011481585530aa2383470c904b805a4126805903b9f5201a2815d02b1c3940962d18071a0863812001ce11000615cc70d804b1c2640843d488170e3e40ea001ce13031a3814025904900e237f42b780030096409481dd01900d140961a587290f1a1ec481d90250709000e13e80031ba9412670d90210f52205c38f8069005a38342a990448007012c1a5846900060e12823c7ab1f5d41162ce90438c66387281dc525205f18a42ce407180960d2c0a185770312375413e82951c363fe423680038f521eb440b87fd0e3e1d0c0348003021901be81785750a9e40ea000c06f000201c2820c3c70b3540fe14a8188a07b0d24016835ea07740d42ce50398c721b04330502f8c5a38721c0ce150702384c8178dfd009201bc81bc72110321e7c81b83c72066383281bc575206638342a985a1206b06b47025033869200b4818c35f0896)) (q (ReplayFast.packedGroup 6 0x33bc7698e7101ce366c0c38e471b7e35940228ec90786101438f875d209e081410180290e423cbc6e28e8d032633a4676869d1db215740e58e0d1c55072e03985690e421d6c09d87ed02a21e040e5826901da118c383878f065a21827ffc24f049a069c0e387ed1c553ce629d85430a7e38ac76c8e0d807e059a6fbc561210933be0c38e471aca37dc715818f005236fc0228cef20ee01b2677ccef035a39c2677ce7120ee18a43908f2f1d9235940148f970a76154c6774df78aaa06ac8178e7099df418c7464ceb85c218f4132459f807a0dda0c3c1871ce107962b0803f06f907662a18e0c8347009c7d241878afa36fc6b28cef19d608540d1818d030e061400980090b3e18a476981951c560a4414681e505c207642d7c5af0389167e10a857d031a061c02e8ea3030a35946778ceb1bee148c30a84ff063e1b847ff8ed30b3e15542a98e2b1d1a00ac1468343204e092406781c703b63ae46cd83e300e63ce483e4fff842a15f40c68187001206146b28cef19d60654715828d0686079483782489bef08542be818d030e00240c28d6519de33ac6fb8ed3032a38ac148828d20e137de0c68f96834715f46df90831da6407c0d1862900ba3a8c6fb859f1ffe1c7c7c78ea31aca36fc0229057200d167e6b2839b074641e42cf50839b7e359484490831fff359402287f91b363ffc715802b00d93ffe6b2819d03ce00ec0b285611ffe3a32844cd651b7e0114844508b8a62148c33350899aca1c7c7c782150afa06840c3805d1d460ebc7f847f9804e01143fc50879b4200020b3c1a704f2059a842c03f06f53836706806aa1070f0c76440fb81f6054283ac0291ba13f1e7e38750881f154c83a44098812103a840c5510b3541fe2a68f90a0fb15347d3475787c6039449b40fb8eae03ea83dc575078e3fd283cc5531d1941de7648d65077e3ae20f2c1e504ee058283ac3c706f141ce2c18186a0e3059c0b2827720df0764170501587be0e0c80a8f90a0db157c0b3506b895611ea834c2f51e19419e2aa8164a0a710dc829506589ba1c9a831c44b06bd1cc62b88730a0bb15840b3505b8ac2059282bc4691d9141560f38164800f00dc1a480ed000e1e7a3abcf330ead3ce679c808ca09f15a40c981768f031c8438f875b0eba05447c5817702f20bac13481b3060e1c34257c7810515101602481931f950ffe1ff84af080940e610e8808905708744154f6d8882190407847bf80aa3db22d5c7dd0a15078e0f185ab2071146601983e30a311ef628587870fbd146621687bf0f7a3cbc7c78518a093098478041c3838614e2823c0f10045411625d84c50829410e29485e8a0831404094503f8b5e40e603c81c4a06b15c42a786230b3940ce2a7859ca0630f847c3502f8c523e5a814c3d507f5409e1a1862b049d40961a18250a043204c39d50198c7e146a809c4d708b5404607f8706a01b13641fd4f4780663d1a801c54906bd4006280831d02511c2e1618296816b1c2c05a4ff98aa60de27f7c5730b413f8612d80f08e63189c2cd40f78ae603da385c7310e153f662ac87269f6f140c0944faf87b201f27d3c3e31f21146628c8f909f031e3c1974f7b9ee6150401b87f51e5e0d7a7bbcee502453dce2a085909ed315ec1cc4f4ba0263d527a3c3e31f0d1d963b28e1a9e3f15641bc4f03896a12f420a47658f621d940bb4dd9842a20ae2be8186902712ac409481f89e61992003cf33000d20662c18398902f15d41cc4813895e1052406c6a71ee5202e1778fe09013050c7a5480585de3c0a3f8c35120051fbe02b905c842f18ac10b47ed827237623f3c6a71eed1f963578f808fb704d47a3412182260482092c11302491afe35386be82a704e40a9415182720542091c113024505d609d8174870b0d2c1c24177827605da36ac6a90da91b5e35486d68f371a9c78f46bb8d4e1aea1c3c34b070d1af635386bc8db31aa436c47378f361cda3c4c7e70f111ee63f387e48f1b1f9c3dc47298f1a1ca2387c7db0e1d1ebe3ed87ae8e8b1f6c3a247b7900a1eda3b3c8050ecd1cce40287328efb204c3be47d9903e1f623c3c81f0f0d1c3640f870c8f6b207c3da4637905618da3e9c82b0fa51dfe415877e8f8320343e0472b90321caa381c8170e0518de40486368fb3202c31b451f8fe2147a3ebc7ef0a3d1f563f6851e89531f6425447d38fa612a23c4c7d709511e1e3ea84a885831e24160470d8f0e0b02003c70d000d1c2e38580068e071c0c003470f8e1e001a7b2c6c10aae40327acc5310bd53d5602b90289e770eb48274f0b82823f62780c6b31f6d053e2a3814e9c37015c7d740a78232029a367c6af0d9d384e1a88f589c230d447b440f1823603c2322c6b30c8907160a281c48dc31ac437041878286061a0c2c143030905a60a0816882cf05040b341638282058a0b2c14102c9060e0a1818286ef0d441bb437d86a20df2366c6af0d991b2e35786ca8d931abc364439986a60e62132c14704c9110e1ab844282c305040b04129823204a2368c6af0da10de61a8837886eb0d441ba4e0580b2418a6fec31f1ef5375602e8f3a858f0d447aa41ff89c23c2a0fcc1f9058e07fa3b0c05302763fec3b08fee9b8b0edc8004da38b4e17a2108c559042135de18d8f008ecb1e343b24d0d8db61a3a3fec4ad08ed1d0e14682e08e4f0f54200451b8af2) (ReplayFast.packedGroup 6 0x1efe31285ea8d27009c41544038b4e3eaa1e7c35106a60f3a0cfc7bf080631c4636819f202e308408d811d0d26008c1a8835318ca0f3c23488ea8d271a4c63847bf880631c40cf811b0976047487380230d2705040a18c31188206443df419f98da100c6388bd3029e1a4c620819f0d3631f20cfcffb004a16045d083c3033e31847e58c208d271a4c80bc3c317411a4e34985691ff62f4c16d82c90966130434d8c7d20c2164430b869d18f232042ab86390d82405c331827908b607d41b785eea0c300943fb8ff710562e82349c1931741067e794818d033e20ac61887211e5e1d6c805835f02a231e422282670aae1a4a7e5c04707863fec012800f007e30c460481951f961c843ad815104da31e434d8c7d0b4e1fc27fdc5410a86318401f8c309fa3056c0fa486b808e30823dfc1af1095166608d811d0a6a3f42201c4c5023612cc08e84030b32008c1a88c6907fa2f4c1a88c6107c621aa2cccc6d17a60504618803105920b6c0fa85330286100c830814f0a9e43dc0c68ffb073616642f68c691f1a43ac6328ba100961efc06b871f00d543de87b8ba08f7f050c620856f1f1e1efc61050f7828230c40a18c41031e212a830c11b023a4182201c403031a053c2b888bd8a9e1cf645e859c8807100c6308c6d09661304604804108b6112c0d589b68807053c16d82c9007e07d46188ba11812100c39e47af8ec61ebc1c3473d97420094636873d1ff615dc2ba85731882319463e84670f011cf62a783650e793fee2a78c810c5a166a45ec62d1901100e25d84c1031a063c6208f290aee40ac63e8c2104fa011c636847b08d63fec7f587ad1e7631941e38816829f0b6c16481fb117a31d45e9840318c22e84636814f21e70efc634414f974231b401f8c31039a009425d84c1029e06340c78c411e5231f423d8c2108d627420a7d0f3029d100e5e98c75098a12cc260835907ce100c6048c6d08b6112c51950f587360002879c7591fee20aa878cf911f5201aa5d3cba7007e2e6a877c4e921a122f616482db03f613142598c7517a643bc2008c31039a22f41f28c68a1df2f4c63a84c5023612cc08e81411eb6008c2018c6107ce21aa876c303065d22f608d811d117622f401150eb878e06ba3f2c4df05ee1f92874c27902c517362e685d70a71439e1ab835308f143962ac855708b1438e2679084a1c30cbc86fc7830f2516b635a85ad098d437621b845aa1b717542e58538a1b3195c32e8538a1af139c7158f6b0a15435629585210ccd38ae1858e2aa1a7143c06d87378e6e1fa2868c12503af3d1428541d383ae0ac40e950cf9dc242ca866c437219713e41c484789503139c2748a80a1930c5c19286fea18f0ed41d98d62a18b3a0c69d83c11d15430e2c281aea1830b9c84c50bf89f211ea850c5f31ce9208e32682ef0b821ae441088230efa1dbc85050bd866a1b5a85dc4cf0f35202e0d9880aa17310fc0784f1d86863c7285bc2f31e6142d6256847a830701640c150b3862213bc36c50b18b1a39ba857c41d1e3142b62ad816483df14ac0f750ab89aa1af23c5c6a90ce609543c586d6a15318fc22150a78ab6058a852c16d040d3c5e78b8270a1470fb424f8506a143052c0e8909f857e09c284ec4cb091e141a84dc1630abe156c3684e2b89ce38aa229c48f08a542660d981d4a12f171c26a86be8fcf13543f3509587ba02e403e470f8e1e1f5a82bc4eb20ad424e18286d6a1230bb432986baa0eb136c17c84f50dca0c7c79886e10ba241d2847c095011e008a846c4b7080142262ac837aa10f1cd435d5085865a420e77c86bc9b8b37141f4507982d60a2283bc7830e9506162be81849ce319cc36b8e710d3d41d62bc8f6ea0e33b8436c506f887603c2719c18f1c65205638d8814a0af19c436b504f8b1a1882825c43708f140e632886a0a03f05b4144501b8b1a1a7a801c39508f92036210880c9fff17747984fa1904a1ee42834f39813207ea78ccf190db13c46244850e9db70c4436b8ee302493b667c286669da73bac3cd4ec984f60b540fb4eb989a6192c35d4ea39e221aea746c6a11ce31c544174e478cf61b5a715c6730dad383612a84629ba315dc0c247cf8f9e20ca6e2c78d104936fe2af81629b37208c3db83ec9acb05f410f4ce98aaa058a3c0c049075a15bc0368fa1070908162a9904a830f359483a818708223a8c6b28eb9075239c467481871c0a391c3c082051aca104480d8ea28f03061c3c08d6499d3061c6b28ce90f03012c3c04ce9830e1e046b290751aca3b4c1d78567201233a2677c5af05c133b602c903899d308140368d648583150c01587210e3e1d6c3ae87ed02a2413c17581b3058120ae843806c858315a4024904f02f20954183820d0ef20b023c0c4111d451da60148fcb1f523712395c44f200508160c38d65031a0fdc723818f040a38aa1fbc059105508160c68d6503263b4c7388555205d080e2a1802b0ad20114390871f0eb61d743f68151209e05e412a82eb04060814231876903a9022e3fc87210e56022a134c03d07ee0de20e5c0290772418a0c3cd651ba200a40c38e471b7e01146778ed3032615a47388ec907861014390871f1fee3cbc3ad875d0fee37148278e8d04023ce42c886171db60d0c7ff8dd119de3b4c73881871c8e3b246b283c3080a00a43908f2f1b8a3a3479c8edb0686))) (q (q (ReplayFast.packedGroup 6 0x3cbc3ad87f70f4e1ec4052803d1ff63184604859106be1cac30b844518f23d940d447b187be0fe46348f8718c11e9e00380b3038e07cc3f68c308a7f047429f4711809602cc08e80cf0e220094016809f07f23182388c0cf000e02cc08e87b1013e02741ef83f918d2071c0f98c611f0e30c43d387110fd91ec60678567000e00ec61887b1007a31847fd856720291ec605181c71f8e1fb23d1c1c7014914fe012802d0056318461883f903e602920d1c19f03460164620853f20e631c43d185691f96001c7d28c648f47009c5e941a38a7e068c632479f8e5a1d5c7b7472d89760b4416b84c10c8a1b0437041a3833e010c7e5800718e20ebc2b381a30ace0ebc0038bc920121cb23abc5a70db6189430a473d98e20eec630472d80d61fe45e6453f85a2067c02d82db00ba087c00b8007016631045f88c7117a63084634856907821fe4390871f1fee169c2bd8f2f0eba1fdc7a38ffd18c231f43f88c790a7e164430b86150db632021c1cf3f0d79068679586bc800f02cc0c6800703422e84830872d0406067c02e83828e5b31c40ca8c3087072e840d0818d20e63194638886b032a159c618838304061ec47e58bd30e52009c03441a18ae20682101c03b040515262a78fa28343153c0c6873c800f02cc0d080068397153c317859c8343063481a414f807e053a003c0b3031a1d5c0a4855b029e07a48748025007e058c133800703422e9c5db8bb3172e15041db90630f463ccc3cf8b988343072c0d08c27032630720e5ccc50326313a0d0c1a11826336c6488549039506860c9882b180a316c5c68c46800f02cc3ab855b031a07a40b1826721d2053c01f8381004a002401d8149097613040d08f2908f623dc396800717f62fe45f58c0317ea20ac5c6cb8d20591cb66138c250d3630aa003c045000e33146468bdd199620ac068903b0e59001e003846b19be327460c85410397072c5c6cf350f3d001e4388b8d1832001c5f44b8d971a1a6c6094b8d800e1a6c5ef4007808a01cc0038c910d3a326247bc4bb098211ec0128ba717662e5c5c78b9917262f0c1a4879f089603b4039804d08d61ce447b87028eaf06341098dd9042606340d0805d20891c96318902484271c941098bb68ea71a1c14b47258e4a314c0c78c388e4b064c0ca8c2e84272e740c88b9a8407156c0f9816483530b2425985ef0bda155c366414f83d242b207dc54b04da03ea059c0b3197104467798f8a81672eec392821306a202cc5f1803d0eae256c62b8bbb0ea631d40d48bff008a03540a78c3b00562e34088806b0406335c2bd8629035a08124adc11b023a050c02e8022878f0f1c398421384261d5e0d490448427053c61d8c950a9a00e40d48bff0426033c5dd83b5008a1d4c03587211e5e30540e58cc88ea706340a78c3b031e31d462b82c180ba3762109c4b3098a0fec64a81a917fe053c61d80b317c60b6c164819d1f72071c0fb8009177603541da804503b206340c78dd918ad07662a680390ea63e2a0d4c0b317c6047408c8c7501c606a40598be318ea038c0a78c3b03b22eec02c8c57031e32ac5dd814f187600ac61487811991076608e8119042506a602d8212833b1314259811d0146027401e83fa82eb02a420a414f81662f8c0ba814f03ce31d20bac1a718e9053e01d84c509660474052905b07f502ce03f80b317fe05d40ec81a918ae01640a7819d034106a65dd816b02ea06a40c690fd0aaa40bc63a4213843203320d4c1751776035c0598bff098a12cc03f8401023604741098cd70582053c7ad81a90eae3252160c027009201ac38f8f8f0eba046402d8cab185215bc7aa8385035604144c642139776035c013804900d61c84797817501662ffc26284b300fe100408d811d0b0a3d1c64a8f5b058e016c1e841759776009c06b80b3171a044461d817519ae0f040ca821318ae0124160806a842702cc5ff807f023a046402c814f042638720d0c0591bb105d60598bff00fe05d462b8e0500b2067a0bacc3b02ea32540ec8bbb031e06820ecc725177506865dd80490aa6009c06b80b317fe1314259807f080201ac38f8f8f03420de4488800901ca053a0d0c3c71c3632aa0bacbbb004e035c0598bff076a41f463a87a71c0a1ca462b8049031e01aa059cbbb0152131403f84bb016605d40cf805d082905d605981a10152131425d821517ee1052059cc57016643f40c78c75187615540ba40b38e4a1fe44ad807301a6011462b8c29004e1fe4390871f1e5e3e3c0598e1b195631d40ec8ff31f4e335a0ecc201004e1314259807f080209f414281871f4e335c7a38c95220230ec0ec8617201e33c2880c4b3098200fc2b081e502cf059c22e4fa78af618a40d682050b3a325429d8fa68e4b0efc664451d873601a20bac18d205d02ce09d87250eba05dc0ba80b30a3a03f438141d9831e0f042b481d8a1ff13bc09250fd98ae064c66b50fb879a2aca87cc53d0326164287bcee7065d41ce63883af18c92fde02e90728edf1dbc3ca4bd997ee2f6406880d3175d2f665c780d517b12fde5c98bc901ae2fda873c119026d4186620819318e1405e05e80e88f0311a43c04bcd80522f327e5cbd31742035c6344fa38c5a16727a1c1a520693b6e2778eda98233d0c2f5472d8e5640b4608408d8e5a0232644c04b1f463cea415c3bb07823222033c72100cd) (ReplayFast.packedGroup 6 0x81a7d2c07f01a207d40d882069f4706e41064f89924e274a7c3c5db0d9d3dc63008a54972f13e421b8b969eb709ec16383809e873b841828a0d0ce61b5279ac60313d13cce1ad83ea9e533b8c091425b84b641ba785c14719113c2618287349df712ac8464ef38d6a06fc170427f82263b943ba827f08c5300e2778c0285030a041044e7185d243da58ec779041d2a4e5498b1c9c8f3c243a64c9d818e327270ec32b1c0b3b9c0914cdf8efe1dd40b68cde833701942c7819a9ba30c3409240c99dd61af2062c0c90189369608d825b1df93596056830d185133c6054873c99bf407c15f820699b70d8486e4cd791ee04da62bc4dd18ad33261b083fe99732e741c04cab86020c0c5394a93815a2a4a64ec0c30045202640480590e79326627f86e0992b09743224c918b822bb2644c25b004531f617a8efd1e1e097429c445989ba0d84609845884ff081c13f812098771a1461d41c587ae0f640e24c79854e091a63ac4b3098a067420041c39e1e070c1704a7b86060bfc53d4c718076419a634c30118d131b626a8a3698d30bfc57f4c6584ba0b82601c0ad02491fee601827a8eab1fec3aa4c4785ea311a31fc63f0a7131860b68e3698b70afc1044c5786c20fea629c58d02da39bc6e88e36989f056c0fc4c4783ee09d613a82e09883183c29c4c3b8cfe14e261cc4dd183130c629c8361185f10e422c4bfb8b8e2fea615c2ff0e6930a62768124984f0c0c0924c2585721e62610c31d05c1307601d905498330d848144c15820a13b409148018b7e10844008c08982712f41fd4c098b7e42aa602c3610701300e16a81fc97ff07e40fe81bb049d2fee04381d497f308343ba878e97eb17dc2fe853897e30bd4113815d17db06ec0fb45ff871211f22fcc5f90bfe14e25f5c30f1e312fa61858e708a330e7428c4be38ad243e25efc2e921c5114e265845297bb0c3c36c484387aa210a1e3c553078d2f4e21f90be880b0f0c2024bcd806241f2355c03720c518de35586368fb31aac3ec497589de25d24adc30b12b52f26279882a9787136439347578af21d5a5dfc4d3212108162ba82048e5700dc3954bbb85de425a5d3c2e91df52e8639a8f8891ef140447b4b9d807e416a40cc05d10312e6e01f8f0a97333b845cbc4ef12ea19ac23d4b93899a10742864b8fa13e073a5c6c8270e363d724bac3110dad256e2758e46924f0b9c19548f78642032c09448bd8afe11cc1cc486b89ce142a421cfd907f920f62748489020a11c4288849703ad20ae26c85168ff33dc409142819dc21b6436a84a30502118a3c2c6a90f091fde1ea84e10bce10023f7c50b0f633dac36b47a7863635923d2c503064a1b823d1c3ef0a191e7e1748eb88ed3108406d47658bce1b3a3acc71d02491cf61928fb68e230bfc195462f87e20fd4263456b89ba0f54829453f99fe36ac0c98da483e7046c08e8710831302cc00081890c622f120d1c36107a506260d18bb703e62f0c34d8bb282ef06240bb41f3978a1b6c0d18bb7000202cc1a386f90d822efc34e8bb2834707cc5ce81a3175602cc000862f000e14fc5e1856b073606b42d1456b8fde2e6229fc001016618bc2a781ca86bb2ecc2338bc283e73d0c05941cb835a0d720d1c575000206b405981cb0001012e1f189b4800300045d0401980323ec2000c1a3000e02cc0008c650eb231a429f804b033e1d942b5404b8166012c29f873d000231943ac84c50976084463081f301c210520f9c0070166047404f809d07be071c0f98c310a9a1da229fc0270a7e2f4a3b4cf910f4a3e2a2b5cc7d0ad603545f8805918821fbc610456b8ad631f2025c0b3000231943ac81a3000e31b41e5804b033e3f2c5e98027191231f43b2c5711902131425d875701921052025c0b30e7a000463287590096001c08e853f07f202947dc81c703e6033c618806b0e421d6c8288f8a8eb30ea46344001800243cc636400198da1d6402d8bf106a61cf44ad8c211882012409d800702321d947e58bd30002009c039872101d20e541c68975124e210c80847658eb20d4c39e895b188201240d185750166001c29f903700da31843908f2f201631e4311838d21011d661a9873d12b6310402481a3000e02cc08d811d033e008c29f903702823184618854d0eb201b43908f2f0eb641fc7c583df0f451cf6004819f007a318439e8759877231b239ec1a301661d943ac8c65034602cc2ba8009033e0b6c168873d0822087a3acc009033e02cc0d1800700961d9462085710e7a08043ac47658aee069445e47598ade1d9239ec00f0022153c16484b30b4e188c29c86150f3e06a62f4809b0bd5068e05981a303520e6c108873c835306a46384711828200ec01141a9834606a4388803d000e3184604841117e201143b48c6c8e231c440d483530346001c059895b0eb21e9c3d887f70ff201aa3fbc11b023a010c0248023028230ba3d8c1a30e221d643d381a906a6256c0038149035e20ac03580450fed1e9e059811d019e02743d387a50f611fde3fb806a905702cc3fcc7211e5e1ec23fbc11b023a010c024802317da038441e475983520d4c4ad87110346001c08e80a51f72071c06787f70fda1d647fb806b009201140708bec8fef02cc08e80a503e630c2388c1a30a7e02ca0d4c1a30166169c00380b3023a319402585670e2214fc03587211fee)) (q (ReplayFast.packedGroup 6 0x7fc323913f04e600d439e80a91f4645ec52080f3021219bc105820d036206dc8c082e0821303cc8c182550efe0c0477b82890d421a7c029810902e6111c2c487450c6e1f5a8bdc4e103fe179c8bd45878b0e187a8c1c675090a1a828c0c63d02e214ec333517ba2f6076c1ea84e1098e1154792517f8ba2178c61d4f89864a1ac408c8f0f1f123cc28bed14f019e04dc1408239229e043c62989fb13d228745298a5105d20c04198878f0f221dd47758bbf1812290451b82a1141a13741838503064a0464358873d015208340d882e122f745243974f898ba23e228bcc4dd098e0fcc2304b818ca22e02706c3071c1945de3068538a2eb1a1c80251738c8610fc132410f821e26ea888c6732221043e154810f1e6d05f6110817d063640d28b8c25504e145be1829122a2db1104322516b9a5e363406b8e62a2d31104078410f91ee043a04fc01b001a027a8b3c2d71e014596172870e821f043c52a89e921f240944d05163906642ca087c9bb14aa27a40968a1d05422bfc62989fb05ca0cc43c7910f1419042e3ad8f8a800b043c002810aa2c30e241e8515f8d5e137c21b840908f144fe12a913ea2bb0bb4604515b8ad205e2887c673221d45662d8861c8f1719cc3c54281819e453c1408136a0f319d477b47198e320cca140c8f705011e2e1858255022613bc4ba8edb0f1620bc05481b10f0641e410f51578b62191c36851558c8e194436684df1481454e31c868ca2a316c485b42818502033c09b914f855226ea28fc6490c9e147a885c5750a710a0614089d2841f191c10750fd89c2176c3934c0b89c2176c1ea910a980f0a844dd4281825a0a044f48a1d03660c04493878f0e7a1dd4054820c96bf301c605870c8503314c4fd812d05d627a452a8a1d03662d7c35483310f1e1dd4140820d141a02a48004b5f86020c3c5af4affa1fa2bfc1858b1e9dd3305452440c99eba3ba43c88495019145363358fe6a29708641265149887610e4132421b85fe249a03dc21b00f530462ab8c10a28f097c170420f829209c2105c20f0572082a411c82314a145160d8870c8e8f1d1c3cd514389f24012870d0e11ded45060c8827099e301fc678507785da433c794881b149230245df8a370ad6290260ac3091829417601f905c85170414276828b20ee048a89fc32b1e0e09c289ecc5313f515462a88662a27707ec0fb9139807641b289bcd250762347a5c3c01d001e027a59fcb87167e2d025c3c6730cea2e1a888d1110f1d44d617381d0988318246204e8d8ce63a32899d0bd0665314e1528c529b6736cc6c980d11a9144c62778311024544be17b865f09be1b4287fc31121fd44b6632853896f3171c5bc512b871e0f420e4c1c90d7144a61c4900b89f2402a893c437224b0d847a051239dbe1b627efc3db20a5201617785c1100a3f7c35c508d8ee6201a308c60b0c2214e2141c30b09de25d4141812298cb1acc63245af843e15f4815407b80f616ba67fd08d19fe034406a8d82a1870524861512189c21b3c2e78f88a23f1f3c237511d887e131a88dc335124d44660b582089843096461050f387aa43ca88bc0870b8e074a0e2c1c505c144560568edaa22713842ed86d0a2233b844ba4281861e1dd4140470f860a0cc20b8c17302e21c3a887c3071dc21b52886c1b3039d442e39383fb1faf00f47eb51099f8a00247eb5107861e0832882c4dd07f5440e2c5862097770bbc5dd8fdf17f544062bf868ca1fb0c1c1878b4088e319d42198485020a11c2384c70900d943e6186830f152d43ce2ae83faa15712fc258845a9c6719d421987f989da1fe2703c6072155342e6858e071c66349a685cd0b032606546fd50e98d3e11343514be989de2fa27c4c6af0f4a140c2bc8f88a1c71abc17a8c4703ee12cc13c86d0a1bb34bc71b818f1c15342e68581911a2943061be81e5007a07d285fc57d0c2942b627f86e10c0e30ea855c60d21b1427e17a865d0bc61b2a58ec16d1639425e3388eda967f19c459f5091898212ec23c5035862240d27f9c41108f9369e7c182e09adb3fcc6974cff99fe35b406b8da6a11b33fc67c80d31a4542067c18fc503f541fe3398edaa0130b540fa4d1da012347283ec54f0aa21fea839c3f70e79418e2b9868ca0b7162c30f50558886131a794c4ed0622256c0828f28a0a30c34812503b8a02327409450378af207bc3464c5398a6287258ec0ad18062c743a650358376087c0548ee321fd40b66c28d2501a236a2629c32918a540966018ee39dc642ca63ec32318f94056129827aa02313ac5ee500f8b6210025f8c5d917e1402e7818478a013344c0c88d629ffb0ba435d4ffb8f1e0cca7fbc2e713a53d0e33585fe98a70a6c62983331e861e3a7f9cd8d01a236ba63ec60f0c1231f27ecc5df03f13f2e1c583ca96eb10845ba4fc78b86413a7dcc9270ede43027dbc389079509fe13f84a10249314e14d8c529f6313b47744fa7807a02727d2c6c306aa43627c4c3551edd314e62980cf19ad314e6348c53054e3e243c78a0d14aa27a44dd8c69019e04dc3ba816d0e7a02a41074f718cbe3012629cf7114aa033c153824f1f4a294450689e918a626ea7d2c0cf054e093c17a8c690e020ccc3c787950eea1ccc3b38a51141a27a44dd816d0b1a06640cb81491f4a04dc7d38a37084233c667880da9f4f179c0fb81b119e2) (ReplayFast.packedGroup 6 0xde4007853891bb305446e519d8fd21c6c1998996a337025c0115199899e26fa552c30d1549465e12d8022819b133c2668a3a8017002c00480cc9687107c5a14f45a27a39947188e591a4a0f047a25195899e132c52248e58926123c47251938926123c513519185d21224526518f8912123c51f518d9d223a9c1d78d489d930bd4764518b8ab20dd27a2c19314c13cfe2748f3e9c7f0b9c17489d69c3f3d1409141d789d2075c0914dff92063466043899a84eb09dc13a4937884a105c49b4d0f9c3e343c0c881951a31343e68781931bfd387e70f8d55031e38fa3fdc2f5007a1fea5a9c489091e2d4a295c3990a56110a839cd0b20e52a1e26784cd150d46262678ffc96a3133c2668b5096d310945b44c899e1e322417051878f7214328c2cef9066546064c1838912e7123c2498972930712242478982a10f0ba4843517d8b1e1a9289ed0ef21620c341848afa9667396469283b51c991cd63cf82e90e692b8e4af8ae3227a2cca8aad0f70249454618690ee94cf299c2488a6a9623109420f8b10968b124c2478b44a29f107c5594b9f97462e7c231513d883e021c86951218fd2440e38d8332955f124c55750e186060494868cee51ff542c6274830321a1429e3dc850ea0ef171c5ef50738912124c55b501f89ca11ba5cbcee1172d401e1ea80991ebd3fae20c91029fc7131c21c86109dbf0c1476f905690470c944114f8989be181c364860d1ef13c6e76f8bdc952f0c141818a969def06cc1044d87973a429c7f183fe99df12cc8a88006993304c403089188eef13bc089825506161aa43aa81b3105a1d243bb86d71f120822640c3031f312fa6170828d043d2e062a78f1a965b0c6464c4b2b8abe198a549ca9317022cb2549c64d165505a65cd81690ab60fea29fc01b04be33ba075c2ff21c10186067853f026e03ac0c68be900c241cc0c68e3721ba34bc64081931cdd14fe075818d1b0e32040308be9025a0a7c075818d0c26061477b853f21622a4a77bc0eb08220f4451580651681361e5f4829f01d601840c68613030a4372640c5551f2d2fa6075818d00c2033c1a08be9049d18fe00d801501990d561aa863f098d316e20883c897d304dc10c873c963b35fc67c81931b0d208e08c86b11e1e4482320c64104c90a2e184828a8faf05b462d901e8f5b044c4d041079df22072030ca5518a627ec41180cf026e23dc4118ef718a60aac0758823019e3bdc1278d2f00ca018418e90411bce09f408f8a1d1b960c14172833101da1e3c0838ee11fd61eb44f49011200e1f5a57fc1931c6d208e41182f1025a2bfc52880eb053e2684506858d22aa2fa257fca5110462bfc1118c81190a04b414f8a53134241dc5064aff853e2bfc0968b1ca1bf06446a54b1d81d627a45068b1d1341300e1878c02904744f477b882318a6033c194825114a203ac4e9814b1c1633a48584823904644f2595c64b1655208e50e8ef713a603ac629814b10460bcc86183411c15208e075882314a5430e6df90a70d953bde0c680ea83db0b940f68ef684e70b941394f998b822e9a7c4c28502453246172833097130ba435e4b79887a131a5a0cd251a4e0eac6904af58afe3e62579c43306b611423b2c30906222d023aac1b305d61c3235fc2ed0d7d09ae3b5870d04d607422e4c5c916f62bd42e18b888b9317242df8c908b932de4579428185f21d920f6c16b03d7095417f871121be0a220dccee70e21043e17c82e081d7043c30989bb229e033c09b828101d60be452986a7229e28744f4830118a627ec17181c71eba1e3c3c8877b1dd607ac30b8ba70c9a1e6c24e84d503720a8450641b98602095489f846304e6151c0dc80350b921d547c541eb8502043c8a780eb05f21c0417c81eb04723e220f5ca1d05f2294c62989fb05c60a845288a0d101a1c4451b87911dd62efc7c48a4103d607b4832487d82b207e2084c37107fd03ae8a780cf026e430c0878281229e04248a486e314a245f451b8421143a314c4fd89e905ca0c0419887950e6621e443d887710fa0a844048a0d0e7a02a43b480dd00fe02140408da105ca0c04198878f0eea02a47d187950e2e46042d886210b0a162c0d7870902ae03ac64e518181520b9418081fb03f206c40a48157040e44fc64e864f0c9203ac0b8517da29227a40ff864709c2179c50e8c5313f6140c08c82e5060221e443e86b107aa131c7c282a1141a1cf489f814903f2026c64e843b07f645ee2ae8666a293180438050c38502430c3b28a37021e04243008a510842398a861d14f0212043c06781371f131e943358a5318a627ec50e82e513d20c041508809141a193477bc3310f261c5489f90c30d3d1f5e2088e568cdf156c2f44109a29e033c08481368c6f007400b80cc888f181c8bb4109a2fa0a0411c914f021e314c43b887b13f627a450e8a5106020b9419587910f2a1e4c3bd87330e2a0a845068255021228dc210873d01521da406e807f010a02046d084471482194413980f30e12162c24886a4888f27ec1928a0d05ca0c04195873d015208e452887950e2e046435884df088e1b442d881dd0c420b842c2858b229228ac20483d0888f137c7c482e506020cac3c787750c8e1b0489f814903fa06c4106410993f6283412a8a1d05ca27a4180832b0f261c543c8877b0f1e1dd443d88770a060c9408f81190d62)))) (q (q (q (ReplayFast.packedGroup 6 0x40a41b68f0112063b245a984f90ce2245a780c50116a53b2648f8837107625d441a871b17ea195488981ff05e646ea636cc21099624548ed91d518da176c48d8423122215c41b083c898db132c48a91d5099240a41b08911084617f448d4b8f906e20ec5c74c21a3aa132c48a91db106e20ec264857b081a2d4c48d842312222e3e1b090290bc2173c29c8f79087211725a9c3d50d5e176c2fb90291ef20db48898bf5058a0b241aa8f009697243c599c2e51dbd2c068908f109547178432d86d095370c4482b4a9189ca12242854163861e1fba0b0c16102c60024290902a88e313b42384a65899e31b247dc26322d9239616d80010b620b240fd48d18056000a456c3110f0922861758b8e80c70d24031483d8cea20f21c1c4cf070522761b49196912328d42418a328ac70c2c57d43cf89ce343428543b3860a0c0417f8b0086af34d41d98d5482ab284486b8a5a814b0bbc35d401f82aa180428286250c4e18142fe85f70c560a94153829b0df63f040c282f7225e007c54f80a5017e02f405c841108260c9c1e890e318420b6c7d28b4b0ff612b41e7835711a22ccc44843cf85aa0f3c0ef8ec8879f056c82340a58a0a0a9437d82f7153e44bc7e0829b054e03a40958099064e469487182db03be3b247d290d909f20f3c45088d11a1d007e31285050c020a9437d912f0c0a0a9c14d81850c5617dc2fe862702aa007c05480bf0822104c1e88c21054a44bc8d283d105360a9c7a2913d11ca0d5c52e84ad1305007e31285050c020a9437d912f0c0a0a9c14d81850c5617dc2fe862702aa03a4095801f07aa308471784e107a20f3c1c48b9d14ba342c44e401f8a0a0a9437d903f05360c9c2b1912f05ee0a9c0c28fc1234a029400e801f023a297413a8c65095a12ac7df847b1522342c47d88ad15462a245a9831114bf446c36c48fb94be23ec4e04a5f89ce13a453248fb94be142c477cf6b2165158e17b8011001e00f454d803b21b212cc2b1912c914322944548417114123ae78487e691cf1f9c4e448d191f623ac24188e6912323ac46888ef1e5222420adc15b008123ee243848d11f54676247899ca27b2a448d291b30a1644f48ce51b396a62a8c54490d121fd46062a991cca2a313344da4a9189ce13a42728a90a1e712e420a4e3b815a45426e8c4e709d224ba63cc0ad1ba1260e27c84788027004c004809c926b124c51448b58b0614e2422c303124d1b0e0ca818f1c75055645a89830c561b0c17a8625153e17dc2fe86050c4e140408c88450c0214141a28fc10df6473c6108b4b1f4a204c7648c7902aa24d48c0914f1cb61a7472f49838c561b0c31285f70bfa189c300850507a60d1437d90f313051fee3fd8376a30f139c7ba50418a420e62361c6c32082180428291d6a1e71bec820c625225d1b0e31286c29f7b0bdc3684dc7a30e20ca3d8c7b10a19343683887dc99db139c8494c79a0023752605c4e7060a0b9c7ba4b4b85ee2d2a361c34511ee31e41538505108a0d1430086fb0bee17f431388f70d863084605829b0309308617b85f70bfa0f5427091131c5e43cc54d837a9817028c49a8cff12e51b0e1a285051f820bdc280811920820f441e982cd080e0e245ce827b0d86195c7d284c70042110a5a5cfa50da12cee27383051ee924d672c8d251cca38c40c98934955f44842874845908a22d628291d2908b04b428286010c4a47241a28844914322843d188b4953f05045a5498385ea0d444c1911304f22d2c86c498386a20bd40f281f71f7a0b3c6e348458a0a04dc0938119153e0bd4209862b0bee17f420886270c4a180428286fb1f82438c78783d1054e0a6c7d291131d9207941fb82d50a0a1bec17a841308221b4476484ad02b6077c0788479193a3434557898316662112557d1b3229e2cea54fc6250c021414557912f153d2abe2828345155e04da571cba503263112557c12702320d1403d862b0bfa104431380a90c02141437d8fc105ee302c610827518ca4694676868d035e11f41e88ae31a162abc55189350f45297e52f90d714c9476e267891ca3b3109451251d7825a1bea8eac4cd1225474e1a28136a3a30eec73e4c21823230828e7c5dd225d472689786fa8a6b37dc0f383fe8a5b026c3fd83fe86af0d5c29a852d2391473601e837aa397139c28651c98d1a12025a5c14503ed2d2626684cb16952cc659890d716912c5e26684cb162d471e174870ea38b37dc1ff51c3807a10024bdc981082e25ea8e0c5b1000146fe21f8fe0a37b0c0449351bb921e241c48f82e70e1d46e62498a24a36f124c4f051b5892626ca8a7c425083e123c5b14937884a107c5124935926e453c49a51b39cb239345998d251b0a0f8c06b8970a363132c86b47a38666139c3d151af89c238bc7eb8400a35b154c1bd4b57899e132c5ab51ab860a3dfa8d4c2ff210d469e79586ba95c7469c86b84e70a161fa438d8ae3060a249c4e351a794460ccc3cb87b90a16139452751a5899a132c51947fb807e1fea5bfc67314152a26244848f151123e6244848f11f12a8e244848f16fd2a7e1a286fa9537003c0088a5d85ee436436848ad95362a8c54f8f2914b91fbe27387ee913b22cc456888b1e522272717c4e107f5371e007815b21c606fc86c8ec89677371c6ef8e2f1cc2397c142846b1675468e71f90eca34305040a181aea33f) (ReplayFast.packedGroup 6 0x69c35a86b30d5e05042aa84490096327c2b98539116222a42df88ae8097069c01b8555191630341bf804b07ca2f5c225cc1d18c511263138ca0809719ac25c86b1097e11dc5614037981a069c35a86b30282012c01b855508920f8445485710a71112601b855500962f3c6068af5034e050459586b50d6612c435784bf08c232f4224844f217e2b4445585bf0a72164c567403780962f3c01b8c0d15ea069c25886af097e112c2af84610aca159c2d98cbd089e2b4456085bf1ef516ce8188f211ee5159665b8cdd07c2113c560444b809615145e78037181a0d2c57a81a70d6a1acc35786b10282112c3368cb707c22b2445488a715963e4456385b30a721e742b2875d0e0a3eac2bc8c5519c219dc7aa466d8896012c60681a70cda0f8430c8ac68cdb159c0258545179e00dc606834b15ea069c35a86b30d5e1ac40a08c6b183a2ad45ed83e700662b2445488a715961e742d985390e0a15e43368cbe8897012c2a28bcf006e2bd430b8be70ace16447bd87f508963cbc8188cb297cf012c606837f15ea069c65b83e121f52ad62a285670b221fd4797903100662f6a025cbcf181a2bd435a86af009632ec2ad85e90c2e3e7c65b85671ef6112c659404b998e2f3c855837f15ea069c025858507922ad4225844f1999012e5e790ab181a0dfc57a81a700962f9c2278ab511560f2466881a70d6a1acc35781410406156c5f085390b2617a2025c1a700952b0e565867115853dce2b386191ee52f9e0d38ce704062f9a85fcac90c962b02224cab5089232ca019c03323993e7e3168cc29c37188c2f44cd18aaa069c5f28c1d18ed303e1bf83c8979f30341bf8af5034e303c5e783cb15652f3e0d383e107c6305c1018bce998f157c59545819f1e1ad435988a50a72160470d8c48994f1acc3588581052a1a321d0c7ab1e5e0e82647cc8f0b212aa655e8ab50ca62aa210ac6b50d62085485f4c8f978e064c62f43a199ea32841d08c1a98e30d1c37e4b2b8d661abc855866095eb0e6c57a8b2b058e329a606c1a7098612c41fe820307f52cae595839b034e168c6068c7103ce2bd46338c8f17620e945da4c8f87520eb46594c0d834e130c2588c0d173a0ff2606c4c30962177c2004b2b96562bd45dc8ca9075a4722595caf51f3e2ec41d78ca295eb2bd4606414f834e130c258814f225a100257acaf523be331c64981a7073637dc163905d04f2337425f864718692bd666383c3191e2bd434b8b2b19992bd625c8353028212c435a84c305be158457a8cd0a3bb1a5c5958c9a981b477c6068bb8998f477466391df8282155481e4cc7998e2ee28eec3bb076e2ed28edc02d206122d635a86b306a622d2880c6b30d621604345501d8d661ac488043a187421caa606cbb1077a2ed24c4c98912fd069e0d391db165631ec34e8c6e96571acc3578b2a880b0124633901d181a10146374b2b84f22caa8edc1ab034e31ca8ebc2a7173547563388cf6a2173d2c7d6503d8d6a1acc1a9910a9f8700ec0f380e381c63f0a61bcc372079474e01380d700d547361f38f90998f0ee466351c9998e0ebc5da4ca7a3922ed465383a3191d47268e48ba9075a321a8e4c39f07722eb28ddc3bd18dd26262bd8c6692ff1ad4359814106a2158429c4383883a16fc1c1497d92fe26242e3897c92ff170c2e0897ea36715c42be81ae82ef15a40bb4fa5860a133c7d251af891e132c43542b186020cc4158820ca32f0c0c2748f74a2f30bbc2e0838298fb1ac463e4f5787aa3d5a89cc279227145b62438eae9d4b3b346b583ad1d4944f689e916d1d3e0ea4757516d875a0efc74c513d9ab6354c1d28d4687af0f5c200512d83ce2e727d6c56f1f5944262698653210d42f618284eb217a471a6e3c4e71b8e424a872c4e90a1a3dac4ba508389e2412a25ac4b50a2d25de8418977082e25f2841c425083e2d9a823c4e70f6125c6211842912e140fe07383fe97430b942e08ba0a057135c7774e15a1ca17a435a8e149f4b0ba424c886a9f2b3e547fe4f4585d2170484189269e131874780c7170fc530c61ea850302321abc7c487a50bc2173c306835496a7176c37186c890770bcc3788f8681ef2d4c265891523b61abc8ea84c91e02243c41d8907050207fc2f386e70de240a448f891b06c22444249858b19623a9c2b580f7122e19c4756483b899624548ea91db1e02243c5a986af092a071c78485b10bb6246c618856b1076245c24485db1236068c488858b1d4d30c66608001000e1b9c482891f04522fac484483ba3aa476c0e38f091e02243c5a984cb122a1abc264856b122e12242e785db05e62a8c41b883b1d5e1b9c360891f0ce23ab42b98c310b353c268ed8f01121e0bcc5a984cb122a1abc8ea84c920521b3c3688c7506c21b9c378856b1222247c48d8917092619c42c58ead01ee3a9a780d1d51e122d4c265891523b61324780890703fe179c32f902912160d841728911065a124c85387969e130c04181890911ee240a780cb530996245449387970f72143c7888493122e43344884ec99b0e31b60a5800298430b944854b8f8a1e0fbc3874b5398da3084265891523b61abc41b883b23aa13241ea8b8f09fe19945a986130c0e246c7bc842303fe24448d78f7d0bc2442429c8119087245e25c7cc6d0996245441b883b23b64754264891f171e2444211891b0bb6)) (q (ReplayFast.packedGroup 6 0x1e12457c14b1ae922ae07280e1033d22a6784850e914f02a487f48a5802207da1e7c311079d224e86390c490cb0d1c72c442d844610b23fac4e10bd51ede1748c088f430ba47bf474385ca06e60dc8c148e57133c17491968e0b133c33cc2e90cd119de4bb841d12e119be3db87e28cdb19343358f948be313fc30a45e98ca23c122dbc2f90bba1b2a2d9c2f91ffd164626f85818de2177485b45678bba2fb22b2cef921d9158632590868aab1bfc030454584aa19d4145454389fa11e21f3ce8307ce365a2a0c30f079d14f618287ee8a531f7c7758bbe8a33107c28642199ed6141a101c219040512c626d84f50dca145a230c2231e45080e101886483cf079c728444989e211e2216c3151f39101626d83cd89e2145a1a9d0a710490d4627d84c68407080c1a98351079a34d469f839d1a910f361a98351079a0ea41da8e7a879b0d4c1a88e7d07463a421d0d1211521080e101835306a20e821e4c27d0d190e861d08d31074a34ca1d0c3b1073e34f2101c3b904050d7e09e813f0e190a46113906884330d4c1a883ca84070d4c1a883bf075a39e20f3ce6b08da37820d3c2910e8505de29085290bd905d61cd854f1e29059e2a1859082cb0bbc2e084cf0d79053e2c7858b14c5038e0718ad30b162ae2071c58d0b1e2dba037c03906bd01ae2bf87f0809711a4616403398ce31fc2338c6e8023004401980111312012c35a801106a21acc2b08fab002225fc035857118e501ae5d28c4506fe2bd4202405188f21a3a025c0110067053c01981e4806f0e2c1e840338022158401f84b1097e059a008c1a7002200cc02e8dd90022477c6398141002200cc45a855f034e117c63d82950d2e31fa019c04b18c600cc0358af500a200448ef804b18e618648ed8f2f0fea00da025c06b0022477c028803315ea012c649802d0a8a0f847c887a10f8201bc35786b1085610b4282861718e23392037c01123be01440198c0d01aa035c5fe8fc317c1012e035805100662bd40d386b50d62186429e806f1892064c025820101c60f945eb8c1d0a4218543158ca081c700448ef8c0d15ea069c071406f806601ac30c805115ea476c79787f517c6331c62e869d18a101ae00891df06a601440198c0d15ea1ad4359814100de059464b8cd9005a0f8c5f2857b0a72157c673817518b2064c0248c771f86300406a806b0e423cbc3958c1682eb059400881a700ba376463b416580de00cc60681a7040611240b283e317a90596606816480df00448ef83d30022477c0288c0d15ea069c559806f089233640c982c118b101be00891df00a205046398c770326156c45a8c4480233034008806f02ea32b2037c011190e01bc654803300a20f346068af5034e130c25c83e11566064c2b28c4a80df00446438033181a2bd435a86b3028215540378cad07c215c429c83cb11c501be00891df181a11843168cae80a301bc008805080df00440378bac82eb112463341658892318a037c3530d6a1acc0a08bb90af614e42af806f1781038e1e98ab280df1a745da4051a3be2eb2025c193009205da01bcbe3188900ce0088ca323be32dc6638cbd0d3a32ca008c011006632dc01b837f034e130c25c8565189a064c5d8403380220dfc0198627198500ce35a8571098612e43588615082a0864635401182ca30341bf81a70d6a130c35984b90d62050401985550ae214e400890670096014430a841507ee08640658c7705a61ac41f088f5206a224a028c6290c4e3212025c6b50d5e386a019c165034e00cc1f083e3009633641018be0809714640b2803307c20f8c0288c0d15ea069c224862b19b22f9460e8fc30abe30041d0804a80a330341bf84c30972118466c8be500de1462019c165181a01440718c7308c233642a28af5042a31542c08fc300662f82071c051181a0dfc57a80e307922d9a071c0510a3208546068461006e186462c81931779014660681a700a2038c101844917c205d40f38bca81c7038c3158c7301c618ac28cc37f098612e420a81e7834e0fdc62285b3006d038e0288037181a0dfc0d384c3097218d42b280e302ea079c7e18bd103262e420f3cbef03262e520bac37f098612e40ba40e386fe130c25c8be100df00ec0f380e30829014630b8165006e0dfc57a81a7098612e428c80510aca150466c8c550a8a00ce03780328a8312e426181a706fe15940b28f471e5e1fd40b285410ace2bd464740518c2e01440d3862b18e62fcc1fb8ae28b67064c5d245198c4a30342248c8480a30144069851888c31ad4357866e88970c3c26787ee82cb303435a86af08c2324c2aa81651c36325a0b2c46119260dfc35a84c309721ac40b2861718c615c430a8219082905962d88461192615546458c0d034e1ad416e86b3059605042b88539002205942258bd703f60f9431488f28897069c2308c930aaa112a2c0c37f098643ca230c03723ba327c6538ba903263122224c6b50d5e156c0f485f0809701447f84037806e303435a86af0096325c2ad85e90c4a3282025c0371916303457a81a70d6a1acc35786b10282012c64985670a7a18642c887f30b66229455e8ab30b8e2a7423085811f56327c2248c4888c32bd40d384b10d5e12fc2af815d08c22aa464d45b38096303a2b2c3f7082911267c7875d069604ec7aa8fad0cf219ec3828ad70b6e2b2a025c037181a) (ReplayFast.packedGroup 6 0x2fd6267850a916f0b9417388b691ab139c36c4039854e00e240ac6a104db2054199421b899e421a038c6b1064a3c3a01cc31310be050c0a082a1035e01c4067800f003a02742c2853310b2213442a887904362f943c787930e2a09b40438867219e2f245e18887096200e2136c143028235d46bf8d711ae60a14136869e919b36146c5846b1ae522fe42c885510f221cc2a28be480e3050c0a082a1062606bc2c280cf17ea063429781450a6e051c282813706661e3c3c98ee10e2a216471588870d620c94281873d05c20bec038915f0d2221cc33a84891cd501c642a8527028614dc333886d0ca238d46f18dc91cd234ac34f828508d6124c038483f89f61a323dfc5330a4e1efa19fc31310bd0c5e19788150d450c4e152833f062e211c19f831506260c6441f88cd117e23544638c03055222ca601c143028205b40a58dfa907f305c19f831310aa216409886a902260cfc17e825518361d246018c0f107d306e19f82fd0eaa213260bc33f062a2142607c25502261aa43aa8749180604c441b433f867e0d146424c019b120734704433f867e3002606c143028235fc67c818f1ae930060a2814705c204c45fa4bfd8c9a220a5fac00f002e007404e819e97e705140a382f1153e47041704bef8bce0be454f4bed862e0bcc7874be7910617044264be5825e211a44cc303060a22625f1c84d010e219a5f0c00f003a02741408b8697b704d442f48dd91ba233a5ebc887106e40944284567844e159a5eac78f092a3dda5e8c6ff1e6125f632f8eee9293021c4ec494792fa25144a385bf12912f3e25d84c108ed2f36201821e979704144984bc79e2226e25e0c4f9071219925dec4851c652ee618190f718f12ed6357856a975b121c212850e975313341818ba58b8e2bd2387c70f17321e3a5cac73701b92e460b386e0971f139455b4b6f883e143a5b3c43f08f52cd6341867d02a12cae2748c7895eb0ba4842471389ce132c3898bbe958f06ec112821f1e1a2b1c0fa43e986b60fa20f8c4db0e7504463268f9480670ed401940498056063c024811102f107860f081f105c12b8e7818fe895af00b41da804921e1022e03980d10115059e2bc8f310b4e059a569c5a70af6054255fc3ff1736000a55ec2e921d92ade265850a8a1313a470f850894bb15743684203840630c2474c203233d2276101889c9163080c52e48a384063c2a3f9c20319111e761018fe28ec3080c7c4475f840645fa3aec20322ed111e10184468c23080c308475b84063102355c2031c0d1a561018bf48d17080c81d467b840642b2062c203018917e61018c9c8b9b080c63e41c38406070a2bbc2031875100e10184028ad3080c2fc45398406436a25cc2030b990f2610190d88687080c84742dd840641d2156c2031f6908561018faa834b080c7bc416784063dba0a8c2030a71008e101802280df133c27387ef0a160ab48d3406d899e139c458405189721ac425f901d00a1012e2f98fd508b500e62a7862d0bd500ce5e68fa923a5006601c8019009600ca031c7550f2100ce0318c7318d646ec0318c73002230cc62281910d6601b4633806f2216119428d803280df018c63986b30d6209f44148c7f0d3631ba036c011186631140c885690d6a0b7435982d30d6210442bd821f17e61854027861702ce31bc3f9869b0eba31fc1e4817880c71abc35883430c561be2025c0390032012c3158214809731cc637869b194e31fa023c6270b4500e600c86af0d62189c1a286f880330064657803919aa306c0088c3d008e32842a6839f0d561e747c78bc7002230f40c78f3b18be329c67b404784060064657804b19ca00e40c685531fde33dc0088c3d0d6a1acc25c84bf19aa11dc233804711d214e42bb8ad718bd00e601c8047803232bc66a83ad178d00e60258ce50d62011c232803918be069488091d5157d00e60258ce500c6080c0258ce50ae2011c2328019195e004461e86b50d661abc35888a3157a2afc7fa853919ea14ec2a98ca100721d7c7aa827d0cf61a5467b40478032011c036403980723cbc3ad806f0ca60542036c04b19ca2adc031c1ad1909012e0258019195e335467b8467075612fc25c84771451012e0088c3d00c600646578cd507561ac46538c5f00da1a3c13e804b221501b600c8047897212fc23c4019802230f400c804719ca018e0ca8bc6808f00640c6804719ee15d47fa8cf50d32335200cccd5008e33dc25c82d305b212fc00c8ca1185a11ec235881918be0a5c1428b3507722f1a00cc0470032160c2ba8cf719ca317c616846b050a1d8460d4019808e33dc00c869b19c9006602386b50d6612e425f8553003211ec1cc40478d661ac42bf8c2d008e33946538ad30d16317c232805300da018c150904c80c709f466a8011187a32842a6806318352b5e0c78bc680db33545e383bf1985011e5e38c2d19aa004461e802b032a011c1e1806d0e3e1d74653901d18be09f48ad4ad38d661ac48314acf9eba3b9c6014acb8296074a564c2030122466a563c2030ab6100a0f9c20303e6067a561c9d30b862942560c30303ad2ad61728b8e956719c48494aa988522aba54ec4cf0f41298e214850e93131f74287497f89ce2f724bbc42912e30c3c3c248f589ce1462479c2191c55238e33890e4916b34740c781951c8922c638986bc914b0b74452430b8616))) (q (q (ReplayFast.packedGroup 6 0x3b840dc88c1119242cc4e048c989f62cd437048c185a215aa0dcc9b90372305454d89af063e27023a9d19906060b244608753137123065da91988373212c4dc81b9153626bc33d89c0917f13ec44cc2f306322262322c2610c89225621284291575220e26689b5112a22fc44191991076033c357850521ce15aa441c883137122fe44189b9112a033c08f91990d5e14144de84290ad60b44164813709f2225421b9199003a132444c89c1219a2e648da898891331b9c5c84895899626da441c4cd136a132c44189b6911f3c447b58a9a910f1b8c7c34883a332220c2ed883b233244bc00e89b1135a2ccc4e086e30ec1220e8cc801d0992220c1798aa3137a10a478887dd1dca3b8459589ab1536270437386cd0caa1d6a441d1990992220c2f38887160226c2443c4250852306455d4883937a21042148797109b1ee47884841935221144d8475388ca1d4c4e084cb136e454442582e3065e1e5c3dc8bc7012e26f42fa88b70bf6069204bc4cb136e454442584c905960b24214842301ee0f5427f89b3098e3df41b083cb0876025c048838d00451d4e17b8b3313591b161818aa48acf0be42f38f38846b0be411a454b81323f62087c6af021d023619182e0806300c40468f8a867b0b9c426433b8a9a2b5a024c56d050a152c02443138a5e149c2ce427384aa09ca11ac5dd153d072e0a28141117d01c617c8566803b072c06786af003a0be40388f0f21ce2fcc1a382350d8901c6067807106760cf45f0831280e301c4299852f10820c843a9861490b3139c5f54753803a0be40678145028217740fe8a9f0c562f82038c01d05f21abc03883190dce0aa478786c599de212a038c01d05f201c44204637897a101c23b403991922254469854511f90076067800f003a027401c422d8286050486e4039845a13841ea83fd039600e411690fd019e226487386af0a4e003c31b856b06f61b145e04637845a138431b8501019e072c44c90e70d5e0f5426390fd007214bc00b80210a6e110c7be83990cca1b168a5888e8073226442f8899019e221c31b81cb21ce08b435788db11823c3c17182f70d8a233c42c83310f2e1ee443f84290a1e1d4c441803905551d4e2978527028605043a988f905423014128859d20e521660a18537028e0bfc42c87530a360a5a467c1cb1132221c37f48c1910e18dc19083250a6614bc30a4887a1fa08b231bc899108108b606786af0a66149c467822d068e0bcc460833b1e1e12cc85b85ed046218dc5ec422d908208b43008841019e233c441c8f7049921060e58f36845b237446d88cf0d5e0464420822d0642220c78782e310ce133442f8b3b110d2106433884d10820b9c42f4841883e217c2668841230e221a46ec8cf0396033c09b80cf11ee091a46dc1cb10f1233e01c8be3181a212a463c38915c522661a083128397072c0f8488f8286050401c90dd109521061828301118d072e09785130dca1bcc37780cf0a5e14dc44c88df11c2223c1888841119e25d476d883301521d3c0e5868d11ba401480588db0712235c21384911d59072e3578527028605140a3814106360a5c10f81cb0542385c44f82f904260b82467c143028e19ac3398ba5119d2266372812f1132033c5f38bd717c92f9e372888717ca1fac0a1814712ea19ac3398859174b0c6c14b4313828a050417981f50625230608c86af17d922fe2f381fc90832304420888f204a2382441c41f085223c2439d121172521b659580ad1c8d215605690e090a314cc29782168faf04cc37f47bf89de1fac5ee466da16a145a331c58d062d13d6867878e830f220c27a885905d214bc29b866310e61a4433a87110f1e1e447728ee10eea1dfc7758c1512b6211c44380710f4a061c42a8bfd231222fa0c3c4f510b20bfc15382f510961efc0c387d717ce2144301887e8cc7220c27a866310f2133c33684cf10b2051c0a08c030c8e192c436827b05ea213421b885905fe30d45d2886698070ba461591888cc713d4441852f0a4e050c29b814109e2303c26984d5180621b44338663086e412c8029125054e40747fa884b042615aa607c4f510b2220c17f8c0f0c8e421a607d02b0ac221b2336c4f510b2220c174885518561e6a27ac8830a4e14dc27a88730cda211c181829b0cc621545fe8bbd10f2421c601c4d3205621b25dec4cf0acb0ba42b2879a8cdb13d44398883025e1d4c14d8879110e2154267830517fa421a27ac8830286051c27a8847025e0c7414d8879052e215426784890cd913d6441829b10aa2ff45de88790542212c1748143028e2ccc87688870f221e4c27a831f1dd61c5414b86bb0cd6135434f88670b1a21fc374882a977b133c8c4888d9e562a4241fc4831efd103e38d91c6867f0cfc2938537081e0a9c3314071823201c2207c2a1081e223441f4b53820a2ef241fc84710b221cc153854510a9103e19f8527028614dc0a082a1054e199c0d784df086e116c41f90eb0e62103a41fc52f0a6e412c41f847c881f1abc00787a9081e15ac1648f86867f0cfc446c039025620da3a9c31d0286051c3a9433f867e00e415082a7111922de2708b52911b22346018c0f116e21544468859108e151443c887309d20cbc3cb87b9182e21b426f8eee982f123c55b4c039806303e0998836911b0c0c17f888c980722dc441832f0f223bac42a90bb10f1) (ReplayFast.packedGroup 6 0x143c28684e709d2123c5474413899a23d21fac78f1dc20c1446a43e78b7e2f6a0c0c5570b5200ca007c00f03010f96007898887c7003c44c43e1801e22fa1e4c00f0ea50eee0078ad286ab003c59a4167801e059a1a1c00f159101ae007806a8407003c101433f801e40f219ec00f11390cee00788b08627003c1aa42dd801e1e72168c00f0ec10906007875e846b003c3ae422d801e111a10bc00f0c210766007875a839b003c35541cb801e1a520d2c00f0d15068e00781a2818b003c0624187801e17e20bac00f0aed05460078568828f003c29c4145801e12e20a1c00f07910506007834281f7003c16e408b801e1fc2027c00f034900ce00781508047003c011401d801e169c2bc841306a9003e00e818d001e050c0a080330626342a019c00f0282007401981430c4e342a01ac14b114100ce00e800f0459007600785370282212c0278033054e00742a88e751b96382c6f38e6d0063113401a80fa803b212c019804f001e0cfc29785270286050400e82350b360e6c6e58e0b1c6e379c7368d2f006a014c3c080310f52395a027c84b001e4682019c04f001e212c19f803305f22e42019c04f0066003c425833f153e16c4000808b1f823c3a045c00f0282212c19f8a9f0066050c0d7862d0671013e154884a80730b9459d4033801e05040a2884b067e061c17c81f517de04cc5c34031801e212c19f81c7028234bc70581d91c9d00861878ef0802f06cc883400f906e14cc2938bd90fae00e407380e5028e090411b822b001e005c10b85ec802f20dc067814302820ffc0e5802111e2236445d88c505ce0c04198878f0eea00c472480171c5900c60d985bd041200c40e68d1315ae383a018cd7d19fa0cec6c8402187fe05045e38bd7002e0f941f08d90802f37046b38d9d1d1e013c019400f8042003c293801700720df44698bd9106e051c11b824110f204ac19e402190ce005e41b814701ce005c39384e1106e09045c84017906e051c11b85270a662f642f586af07ea0394115817501ce00e4297800f002e00841bd803107322f142b540218d5e05d41ea80210a6e2f047be84430116103426341758a6614bc2f8866481172f04299852f05a212ec16486cd0c2a1b841508fec806320dc0a382370b620f7c018822b04821f5c46188b911ae06cc3fd830105ce0cc4013878f0eea022c1064031906e051c11580e501ce00e45ec85330a5e149c00780170a6e0e6c00c803111d20dec26e87270c2a13fc33283990ad60b446608bc50dc20f040ba8ce2806320dc0a3823701ca039c01c87d717b2033c2998527006240fc10bc7f51ea100c62998527028217b40e582171d1e36c47078d910a8e07341f280730061085e0a083b51a2633f45ea83e31175072e6cb80031b723a0c75d80730a9a07341f38030838743144498eb50776354a0a3c7d7109500e61a3883701ce1d0442384e1106e1f5c5ec87271ea2051c44f822b10a200e20a3c5330a5e085c41b81470456211c3a084e10e4e3d445ec803981ca1abc3638f0f0976130408c86c10a6614bc82286150eae1b943d482a1054e117423d803911f233146658697199d051e42388370e82138439386c703961abc3eb8bd90a5e149c29b81470492226c30982e711660c14198878f10a2070c86781191115072e04c81ca908f2e443eb88370482212a3a0c347172220dc5f086e517b21f5c3a088790256219c19ec4cd10be0cf443f841d232e211a5f0cbd917ca1bfa3a0cbe1106e05140a082f90e812f8641b85330a4e17b411b884a8faf06345ec8be1106e0d1c5f182490c261f5a5f1cbe117b20d1c5f18145028e21440878b9097cb04cc41b4be3831a050c0a0831304252f860c68bd90a5e149c0a181410b3a22d25ebc14317ad2f663158bd90286050431488b497b7135457a4bd9906e090c4254bd79c9238f46c081cd07ca22ea5eaccfd039a359a5e3c0031afa0f9471648b5916a347470181931c512ed62748b52974b133c21485c11dd9061e0c38bda9723061c42f48378682217c41b818696cf19348434b53885245e2571cea3153520de00e8836958f1384368404d81da013438140b5809a01cc05a4abb84be42e207dc0ed01f52ace21c8f56844f089c7864aa5853e1a3a551c27920d900b60168c36936b0bbc8c286bc935f0c0c4938bd51e89262608d834311c9087e82e83fe83030c6c0dd821f03021abc17c89890686046c8a3498985f21abc18d81bb11ca3d8456348fda242142a470c78f238d210627d9174812f454426589b70652025a0f5c2e503d518de1728840896f0c1c66f41e1896e18da008c01103c1237e1848b5291bb139c55948db815233fa2a5c23f0a95072e17c81ca879b135c1e648d389ae1cea467c6231701229627e8b6685971384551426b859622920b8c2eb04d504ee09d817091930c6c5f4453f823614fa460c4f922bd210617f913e8ff70c047dc467ba3161fea29ac1e90a6903ae17280ea84eb0bbc5fd41b9802209d20d1c31f0cf5025e8cc81b910821e3c3cb8ee51dc21ee446089b9233213245e38a9b13821b8c4de8423012e26cc5518f9703452106181884103fe197c64889ac91830c0c24a812523321abc425888301ee02a43a9c56b208a047408d83951592008c1b78f8c8373212c8cc86af09921f9414089ad13520bac3a98f311546173c420878f1dca)) (q (ReplayFast.packedGroup 6 0x3df234ac43d19291a2e1b781a488b71a6435d43c589ba116a05fc3c5017e21ea271c70100c10ad627f82b4842b085487044d19e0e09ca065c0cb0e790f8e7f9873c817f02fc249848f0912218c43788750d1610dc4c1434f82ce11f21a6c6db02cd0d2e1ca8982869317044da42b5a2921b8210ac0a91781041e08387e6817f085443a83c510f602fc26684cb099e21a443788850d5e0d22159c0c1079102fe1598861078a21ec05f84e70d520d3c1a687bd02260d2a159c3c510f602fc27386a9069e0d3418287bd05663dfa05fc21510ea0f1443d834f069a222427d80bf1092044c27482b510c20f8c26888850dce334c3de44d19112085443a84fb056a21841f183c510f602fc42484e90f850f8e1e2887b0992133c1f18884856b222415a860111010ad644480bf10920c0c1e2887b09d2134428787dd0fd23b9438d812501520ad45548838856b02fc42483c510f60c0c27486b1042a21d419882b50f6613342658869079221ba268c889017e212410a887509f60f1443d841d084621a44318bc1015242c426484cb0d2a21ba05fc21510ea13ec1e2887b09a218044408429083a108c41c886910c602fc345866489a304b443083c5155e21ea15dc325014d085615d8861042a0d2e0968848842b08541e2887b09ca044c1a5888909c616aa1a5c1130576218410a83c510f613941a7834b069a142c3de87dd0d4e1f24442901f0dce19ac15d8b2d10c10aee10a83c510f6139415d421589a220e41e2887b069e0d2c10a901f0fa21c6c3f887d30f96218210ac7d310c2085426888390cea216c3d387f1825621223d3c3c510f61f4c43084cd099622044378869099e22143d384c921da1e5c3dc850f0846218c1b0902907a617841508f968fa71344098883889a30f1443d84cf110a134443084cd10d220ec4408429069e0d2c3e9901f0f9a1f8428747d3878a21ec2678885099219c42f8888889a30f1443d834b069e3fec3e4901f042a2aa444042158cd60f1443d84cf110a132c43784cd10d211942688675110e22dc42d82c50586196c32a82970bea08523e5c3c510f6132c43784cd10d2133c44287a721d91f0e35387b3869e0d3408987bc8f4f0b9417388570e1e213a15dc34f069a142c15d87dd056a0acc3e942bd899e22343cd42bb869e0d347bf82bb057a1ef23afc4df07c517c627f83e289c70d3c1a686a909d61f4a1e2c3c50be1134644487cb10e912a62b8859a878b138c1e2886286930d242b543c5825e21241e2886909e6138c26c875f17921bbc00c84d108b621bc24884a889a31d7c5e486e911120c0c26888748ebf1d7c440445b87aa414c21b811d0236116c1ca904a88b7008c1b7845a8693046c08e834906963294646839506de008a3afc75f0f4e1e5419947a7884e162c38b861e8f13433c7c0470f8cbe07fa2fcc56b079202f445544f7807a3bd2207c46b12e90f162fc88810c0217e41e284d7081e13dc3c3890089ef103c1e285f909c60c1427b878911da225c3d384d111fe10dc3d9912f119613c4172870e8f671b0481547a78f12103c1e285f9079a1f9447f8b3311951e2620783c509ae1e1e377873a89ef103c1e284d709ee145c377878889a3122c3d3440f825e0d3c1a688850d4e13544448849022613bc20743c5825e0f1443784e30922218a1e2c86f09c6218c4448133109213443548349069e0d2c1a6811309de1f4c3c387b30f8620b422889750d2e0f1420d8838895312a444247898bf222023adc37706ea002482045f98eb60f7c2fc475b825e21222fcc5f910d21e2444287f109e6135c194875b086e25f45cc88570f1e45923c4c78909de22143f8c4b111111e263c484b111091e26089834f069a21bc44484d10d521e248b147d78ba20d522fcc5f905d2138c1a4834d10c621a460485bf083237123e7c62707a1138e09784e310911f2e18287a68f8f1d7481447a7869e0d2c2758671223e415a3cec3891306402c21e843f0c4e316c0e5836b030d1af61c4854288b3191c35e85b108b11d76360838089c7138c258875d11111e061b08c57009e178461783ba801f08940074761a19e3fea3afc13310711d7627184db0e761bcc3ab875b90ea21847948b3310b60a6c42b475789de0c443a0d129015216a677181248a9b16fc57a44e3910a17c4174813309c616a444284e30be215343a084c90e75153644284e30be214543ab88890a9a22142f88875217a11ac8988ee511c11d5e3a084d509a621a466d886e89c712542f8830309c6158443744e389da138c43a838920951d4e77286aa8e830ba43538113069e0d343e986ab8f1e43b2308c68708f9153644285f1095221bc2a684d70c22138c277869586920d2c44488750d161ac421b8ca51cf611dc263836707b60d52345c38910e9184626b85f10c2213544348cdb10e918463538113069e0d343c488251ffa191c81588748bf3135443444a986920d3c32584d30f8e1e7a207c40f095117ae33a8309020a1fe22a6c4ed02260d3c1a585eb0d5219c423787cb0a7215322f5c4ed110a17ac2f8c13510c117ae44482e9026616a641c8bb90c26214a29cc5390f9e2a6a2bbc4fd209506e60ef81b88ad32da45bd4551860e42922a6c34d069e1e1a29cc497092a19c423745378b9e00ca299c61f100642ca297c4db0da1149e11087a68973139c2748a8e888f) (q (ReplayFast.packedGroup 6 0x375471e8ac900a615b414280050e8a1d8c0bc818d130d2b268d287b1091a2b2452347b19462139c58187b09593139c28687dd1dc21b5c8498562918b23140498022953f0b944274a8587a20f2c2a9837c811b1ac40dd808c94e30c0c64849b592b23ff23e9c3891f6e1f4c1e849898a0a1c04468c6771d5d1d66274875889033c0c24047099b2a35440688db68273000c09c804511a21c224c3c24f1cc526167ee8b230c962c824b6c429083e2d3a4abc41d232d24ae1728668920325ac4b68bbf12ad23fe24791c712d523e6256906a91e325bc4c5879f130d04468d7898480df044429e896d00de255a088c96f131604444ae48ed891e24aa12cc259052d174e2f285d300652316462802291d32e5428748e1887a20a22b1c30f0ac523660c3843f0812260a46bc425083e2daa39bc50f0e6e037a465c48d0a1d01be326806e918b0ab47d748bb884a2d0a45cc48f16e5226638d8abc90e31fa438d8c90844f1774113486784be043a430c4cb099a2a123ddc39107951e6632887199d1a38aa255c729112e037417987190bba16dc3dd829f0956089c89c807089571c643b984ab0f32245a255c89701ba160425587290b6e0c6437085fb053e3fb23ddc2a901b91e66527899f13ce22c488a47198e52225c14088c3122e1dcc43086130ee614143948917112e0a0438c88c3133e1c744f34773825a0372394c89701ba1bcc524889701ba245c37886e714960a7c214868f11620d1c73042a3866e0a8c67547199132219c5c2466f9fae40a22dec6ef03e1037606e8a1b0b7a225c258866f149d1a4e24886510d4919be3b0899e8c7b00541cc45bd825e03722dacf8522f5037606e8a488b0f0f6c027455f8cde0faa06ec0dd0b6a286c2c384e7060a225c2ed84e10bfa17dc36c833b106a09cc3cc432183fe01c42af81bb02320c84087863d02a116d650d8587122e230c2da87a28b0f161c06e45b5883e28d22c3c601149d037606e8a4883a713fc19281190d5e1fdc7ab809b0876069206eca4b01ba225c48b84291436074c4e88a4f060a302c49384cb11861e3c3ca8797147e0f5477087170f7233b4531869b0926188451485b118ad074e42981d284e70b944fc41d38852230c3d18a4e829b16f40a681d281bb335c48b88b91496286c06e8897122e04dc13984e1023227444f38301124e1e5c3dc8a63091e28fc101868b0f8d09ce4e883ed1469037650d8917112e03744f3899f09d2215206ec0dd0fee01fc39e80a90e31037606e8a3481d7368438440dda242298c249848f147e279c26f82f910e21dcc4fc83330f1e1e443ca87930ef61ccc38b8715117616d42c3873d04e602a44dc876901ba02040428da101d60a8450542738b1a413c8ab869e81d703ac25b86930e121ca4076851f04e51dce26f912f0cbe178c22e843904590fb61738429099a021c2e188cb1726127c1f687bb0e361dcc46248cb85ce1f7c3f4876b0e3623160ea82b9124d075604385c303a9230e2668a34917f178c2e8803291771a6c30f45898b1216ec31045b58b6a187244bc0bf149914662e1861c81932cac77287dd09d2133428c40bf817e04d4064488b8a4a3d62444c4c70c86110a064c0bf0192184c50d812f133e224c527474786060f9a064ca1b019202fc48b8601025e222c4f340c9817e286c525874705d2245c097888906621e443ca8eeb0e6613644f3899f0f3e02b406483d5147e16c42008c5700fe28a421380da8e8f04bc44483e7146902fe05f83290e8d02fe09b88f714921d1c05f889705d20cc43c78ee10436180452784e71f4a1a6436b48978602279a05fc1370e8e245c38084cf112e279c3d28301017e086c5ef864b0b62227c51f413b82760a2242fc3810d171ac42818f5708760c9434547478e8e217c50d481ba19e206a42fc6051492245c09682a51172133c4cf8f3f10bd22e62148a4a90c3292c4cf8861149d22de267850d1e561f9a3a3ca1b025a29241528917099e279c4cf874713f122ce22c8a288e8f1d1c59548b196fe293a456c58d0d49225e5258897149d227e26e85790232140c35883d50c0e0c4c1b69028913b0bbc428489b946a021c4e8471d89d21c74595489988522dd244bca4912ee279a094c0a90251224e18182e90f1122361b19028910b1acc7b040bf946a2214525404d817e013205ac0bf01691c2605f87088a3f02fc28f413b817e04ea381c0bf0e051f5605f87d48e0f02fc383488b933e2b3c52740c985d202b4064488986060c04538488585d22032440cbc321123d4a13ac1b304e921fe190811905ea06ec5f88c6502a121ee2ef8cc890eb3bac3538b8910ea3e4a43cc2e906020cac3c886a71e8a17040d98ba110eb12740b8486f860221a60d98bf9124d219e214841f16ed1aee176838288b3116435d48638622133c3c24861885222b242fc79b13f1216e211905a90af0c1478d48538dfe0a021fac3f51eb9214675c8f2b182d213e1808f7490971774280811903fe13841ea8e2f1f0a15740e548498b6e427c32b81ca85070c4435481131dca3b841418462908f36fc65c483989de0c441729122906f41c43c7480387ea471a3fdc6e30b651fe621b86bc8feb104439e47f1863e1a1c15a47d38aa608b23e8c55d06e91d7e27f875e8f97137c02786c88f8701fc2d887268f7b0c1488d8bdc8f670e2c3c047a787aa) (ReplayFast.packedGroup 6 0x1f9406684371fce432c3358989092618ea43fc2bb01861a0e208857682130c1417f8a7c818f0aec0638109013646fc3b14109857646fc0c387f7064a0ad4341867d045a174c08448598aea11f23fcc42910b11fd62478a448fe7123c4ce8b2b13c91af630085438712150c23e843d053620a22d9c9ef21ae15b614d89dc81874484061452d89c20cea061c0c3000a0fee14d856c8187030c2658a27084a464c28740c3a326143c285841f084a13a42d98999000a030c1fd8429084a1af44258a2e87f7143428784e707f608340e681fe841b124c51740c3800a0ba40618429084a1af4513887f1d722e344f040c38d6e046400c800505ea1414286850f09ce0fec47b82bb064a46dc05480c701860ad41808f5d0d0619f410d878f0ba6191c3ba852d041a06c43f943fb94620fec52346bd945a0fec52145b3944a28cc1fdc42511950ece247891483d7133c510410b89962862037c2ed13e1015634383e2800b141409b80050ff2141409b800500aa2c0c0f5810b0fea006408c856b086e141437d80cd1fce19ac03788bb1d5d042e0f58b03000a006408c856b00aa181421b87f507f6453406688bb021507ae00280550fea07aa134c119118107ae0f58b03000a006408c856b086e03347f385b30cd601ba0f5c1190032001421b84f920960e4c46884f9000a412c35e8b03000a235c02a8605076607ac2d8849317be25e20f5c4f920960e4c21b8fe70d1a1494302866b03d608e48a981190032101c2089053014e0b0c16781fb04d20e0246bc00500aa16cc3fac5dd09be0be4368865b0caa072a2d9cb03000a015427c85050df6412c2d986bd882240022d9c4f9209610dc7f3866b003204642b58605159e104411c85699cc636bc06a8d2e87f7124c4b44111892627ca002cf6700aa00142ef83d509f2046408883890bee17f42a1847d095a12fc189836307f5044602a80051096465408887f512e61f7c28584e708ff180448f411180aa001442585f30c0a141458186fb022226142b48a148223141437d85f3022211fc76686510c9a29122b4c4251d7d11fe5008fa513fd04462498a311dfe139c0888b2710a22c92088c2e5232a46dc18083310f223bac088848d177e28ba088c79b148900162828005026d00ee01d8fba800b001402a8601022211fc1c485430f3a12b42d9447f921e25cc8d2891f10d61fa438d916512150446002805508fe16cc25686bd022111fe02a879d0223015430086050222288c5a288bb0a1e1f7c3e289f1168a469450c89df142a285c328816306b6114433584311fcd044602a8601022224dc5574111a34a453c2498a31007227ca002c505026e469402a8601000a1fd448f87910fbe139c08888ff0a15001602a847f162218042b483890736047c2328e9f0a8600146f945698ad2107c2478a328ad30e241cd811f08ca3a642a18df1000b11f421e800504fa20a223fcb110be611fc4c28b451d9911fe02a86051622180423f8b211d5d11fe46b847f0ad12c868d2914f092628c477f8b3a9623141437d8b038c02015256bc8bb142a12347574ad3883e1c724aec30d0eb124f648989031222105c5cb8f4e83d70ecc0f584e7212620d438d8c21065d07ae4ae895512ce07ac49e4acf819a2b3c2739093106620d43dc871b0ad21432567c9ef1402270450981eb82da07aa564c2e914b523d61998f268f63471c48e45698a0a107c2b48f5d162111fe27391950f2e1ee428688f523b101562828055086e1ec423f83890a8604da23fc43709f2141400c90e720960e4c23f88d189be261c263447f8a0a13e400c83c5026e412c4da84371fce19ac47b88d10cee033431d847f0f523c4c1c049b588220aea3d8c5050dfe1c047e087b1026d261e26f83db009e11723d8c4df086e13e408c82bb0817102c263463b8cee1ec223fceb50786354a02ac5050c7611fc09b80550ad9014e1c4805292030c0464847f59dd624044da891c8c7718ec0bc897311a20a042f989591d991e96328890a8dbb0ba448e463b8a0a04dc27c863b08f210f426084bf095a11f401286dd11b215e43d546dd85764004414463b8a0a04dc1ca80250c761d8c4528f6d004a0e5431d8763114a0e4c20882bb20021a3231dc8f707120e4c012847f050218ec33586dd0cfa1e9421284931d5d1e968ca8a310f4a2c0c3f78835168a1c6c77f83308dbb026c1c985d308221b723d5c4ad0ba6026c39347a59462139c58186d68ec7061c46246dd91ee029c16182cf03f607f40ab824e8c77026c27c88f908f610f42e9872688ff00941ea84f90a0a3f0437f870109c21d1431d847f08fa1b740d281368e8b046c88e463b8fea04da23fc1ff211643542f3809b1e4a0dc404586670c7611da0acc84304590096282802502b21d1409b8055871211f43448dfd11ee1d8a002c00500aa11fa3b1cfcf07a20a842ce4745804a15b6865843d071211f4414853ba19610f43e94387883e10a451c4159804a0e2428286ff00a71b6c23e40258a0a19dc0bc813711ee398c12782a10a0a19dc0bc813711ee3abc731824f0032469401280530cd6042e24987b080a719dc757805308f900960c68cc109f2071c23287a50576202430384111c7a0d5423c8e990ade015c29d8159095a0e1c00188d90f56009408541798a0a1bfc09b86db07c5014e2828677026e37c447b811f08ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28744d08ac313a627a44fd884503661e443b591350296301a113c64d05da2b8a04fc4d708b900ee0dd8315047a0bc435786f10b021774113822f0b6e12cc01d826b013e44ec46482a291d70b9c47540638602095403191bc970b44448b24b7f8cd640e25bdd04f211a2b2a4a4c43d1291161e357858708ad2dde0a080e890cf39fc75383b91a9519fe0dd831b10cd190637185f50bf6190230cc2e5062e1a8430c81708b430c7c88c8296846b195432d8234828f19fc0ba81470b412dd617389568ba32aa4507420f83ee083c36842418bc61b042e8824116e7412411a4b6985ca052c89a82bf04dd06862d881a094df256c8088a6e9687256c4ca4b3ba022277a22dc2e9060a3e948e38f810f223b84775845b19d92cd6211850e9663132c7bf4335866a1c42596c2e71399250617382e512812c9e0a08226916f107c45b40b5816e02ec0114089811202d2590c4e7134d2b5e17489a4956721144e2498b85ce263a4b4c717209d255620e8fc6845f0bcc1178315037616dc03885dd12aa44ec0d5863492c3030400749558bba438a3c6c00f01c2089a3b8cf010a0d12062e1841d09021dc484c4481899a1ee43c690a282cf0e241868125015225a40b384809287105c20f894286a710a41a98164893f133424f494b93161f9c4a5494d810e263a0d2cabb034925260a088bf03f607e40df82ad02be00ca49ec909010e270a47fc949123d23ce51c8423144923861ea88fe878b07bc1e2468b82321a2a46bc483171d231e3598ab2818f0b94063410986060422113c2f9044d02fe35b80be8957001425545278376149a0f6c2ff03d922ee1818e1c8407137c1014895a39e27d20c1c1830af2231a414c2e70cd11ff6180830512a90cd619a8e2a8bab1b8c2fa82f70c82050c25686cb0baa051c1aa8c948d030ba451d448189f21202320c2f702861b322d7c4cd13c516b62df8bde893f22dc3f385c7093e366a2d0c2f70cba1b2a2bece2b066a46f2083c2e9020d158e27388f2878b3f3c1dd43b39c7e031c56d40158ce62432002c015000a04b42b186011ba20ecc27c80f7219a00641e2893d123d15a62ba84768ac716b41d9800509f20a7c80290cd00a20f1433b83411cc50ece2d68015000a0d041d98e6c8a8737f40c2410d97ee043423e442d899a235a1dbc6b51fbd060e1c49045071213e44b48f030ac50056002818312c22c8400a8411053e184c4704015862a088c0dd82f1085a15f44a682a5053e16bc22f847d002a190484882e083bf36a406a8d248307150c59089610b5a001417888bb0306177c2b48635210218042fe829f00b6077c0e585a1066f10f486541df89f214942a988290ffa40a20c1cb21030606e61c48ad6830722ec2b480191642168c00282f10b5a150c14f81830c7e398c44a916b1a5e22d483081b903be0cdc1db41b9837222d20bcc6810d1205e2567cacf08f92c961c7859c92c325840028569053e10444704961800a16b42b48543055210443008ad712c12c8e2d385710c4618522b4c5430ad1238623e88e113052c86154800484d709ac62341b9866e06e22b4c5ad0ad12c4647c86d08077088c0dd82f100752c0e3288a8c851f1abc5814179851e05e2581c4df20a50d463588350871f0e3c2b9847c81e30b5407882ac95af0f441e58a7d8aa63e5a2d2c5250b49220e441898c876f0edc53e4acf887a1a3253ec4f908f60d2c3208da693131a1c7f9497d89f20f124bdc4cf041925be27c847b0d02072a322c43d0c890e461c8805e92d30e2440943db89f210540bd83db12d11916340864492d706bc8d98f4892d315e47d9496380961172230c47d087a3efa01dc461007607da4b0c6771cc5257e72c8e4b0772348a4a6c6b30ba609aa47fc5d318ad22ee096800490ff139c27489a68f0b148482146bf89820eda2d6c3450009062e6ea818b08f9158e2d686148ab7400c7e241f583f6156c0fa4543868200121dbc4bf22e60b820bccef30065031e1768a2081873c5c35f402587860edc6994005804a141443f8505026e001445d80258186031c4b5848f01ee0094002829b0c02257c86b896e818f141409b8179018e0a048ca80250186001414d86010ac610942a18b451661158e01281790c0200140618543168a3aba063c505026e00940bc8601000a030c2a18ad71431009646880c3121e05e40128281232a14140028137018e0a6c06188ff1446158c3c248ff8852287a46bc41d12e123462828cd682f3001400f81788f57137c4be46bd895a304a31dc2ff06022532061c505026e23dc31d88d10a0a001443f813701861eac2a1866b01ee25cc35e47ab8c761eac2828005026e46fc47c847d0bbe1c9c1ca809b0ec51eae31d88d10f56001414d90368f57141409b8005237e3f9c23e843d072a0e4c3d5876291a3141409b8005018e18ee28281370c76001445dc8bb0a0a04dc27e8437136a11e235ec53d123d18ee31d8505026e001435e88d10c76030c07b800512e61804757897b21ae0a6c4b0841712c519ee1ba855d0cf5234631d801f000918ee00283fb018625cc33b8aae81871414061887f0a0a04dc00280c30c76180445dc29b086e0bd42a18fe70aee15fc346915304ba3d6a31dc0c30c76141443fc13709ba10dc08c84fd0b5a10dc7f38f41186a01ac2bb463b8a0a335c282813701860014282887f0dfe) (ReplayFast.packedGroup 6 0x54c11f8ae10c0208cc27a878f1dc205bc5c590b3152905be11f89d30c022a5c88486a70466054c11f8ae109ea1e443b5878f0eea00ac30b83df019e052c0c981b3221a21d403f85b10b72171455f816f0386419454541c382260d7c3aa8257085e1f043ea416f82de08220c9c23313d106460c88d111c4a064c700402b8386160401541c38c5208cc1218245047e0f940e1815317ee1bec1e8913d045d070e1198245047e0f942fa8b9b02a61bec0e183d3045d0d5e01283568beb054c11f8245048608cc1f286fb0be917de162870a8beb22d456a8aa115622b140838aa6832b0bec17041918bea06440ca8d1a8beb39040c78d5e8bb709142c043e587ca0d1c1f28245193100962ed802510cd176e1d883bd077e34da1f2c60100550eae6a5918d075634f21abc3571a9108be5b88ae9162a2d940838b4683630254627400f8d5e08940078d7701760f920a9c1530bb61774117813103610ab680b82ac867717748df8141017a0e5440985f70bfa0cea0d8c5db0c0a06c450e45db82a6148c098802a845f026411745cd81321c9a291c0990fed08be270872682a7274c0a9822f107628742ed85cd02a60bdc11791130cae19742fa852302a227a22fac29b0b99176e2e682f702a608bc4438a54845f04c411745cd8b9a274a2eac5db0dc617d42fd87ca84bf097c83745cd82621732291c523141917364fd812b0b9a054c79a8a1d14aa268427782eb22dd173609585cd21f2295450e89a105d61e22117c22f14391736300815281173bec1ff808b0dc116ee1ea8e2e8b6f05dc81941538262054c50e4581868e32620a9ca5102a6274a29fc36f07f914b617b8bd08a3744d43e181ce89eb0cb440e8305163d0d461ea835082a7146c0a984f509de295227ac30314be054c52a4355924e1e3c770905686a31d141a6c4f90cca0f141ca84f4865729542778a5510ae27a211ac4912071054e309815282eb05d42e785e103b20d5432b869482eb1824307852c82a705d4194802b1fee08d40a942d789f6138435783d505461d1405e8343108601d2151c4fb09c21abc1ea86650e8a181c1ca83430802210c1168355087a1cb41a8415389f60c0c27086af13d228340d983d50e8a0cac3c7879502a61c5c0548bc10cca28ac1ca858b0686403c30d423582ea0c0c194802b09c2249c3c787750d0e13ec4f481b31fb61684054826104be05643328395068505d67fb817506060cac3c78ee50b01013e16584ff09c2181c306834d045a013c8b388c682eb184c194802b06063fdc195878f0eea0c7c08f832913d206cc303860d041205ac11a82c5052e19ac0ba86db05421f2c151423589fe0f5418f84e10d5e14fc1a682350b420b5c1309054846b13841a682348b033ba450641758b9e17840ba44f586861c9a238c6cd1e62155c0d14235859608d45b943e9836646f43b79134832f10641f440898112065a0d8c02b045e13d44fd851b1092473c52086e314aa0a6c506867312ea20bc3e6871508e229248e78a41036228ac24886a30b1e0a9c4dd41b187121f3a0ccc77b0e1a06c40cc454da21e3e0227ac02b0a3627a4172860114aa13d440e4543859a097616a825d17990d9e59b810516d908be0158367045e180c52a436786ce27a2291c673237a1e3c77089750a350d9e1b3851b825626821b3c02b0c02274c52a84ef0f790bc62fd85d4828f17d437186411fca1a140a3402b805628da143c0bd004500ae50e802b02561d844d0427f964a168a117c12b060a26844e9820f89ea249a0f0c2f9037607dc0ae860f0c121734259833a837b137c3688607046906e654990a083330be4107419788323cca033c70700cd054e772827e827f08940dd832305f2003c07080bb115607d444281d880572874095802b13422944529830314ca1532015c02b143901d630381cd045a0d5434a4069837a4252015c13f02a6294452a8a0d045e184c4f4802b00d227ec84f82a70a8626ec2c6816d1f2e3912034ca0d06661e4417c812b14f61eb413382e504aa06e42d886cb0c8e18dc0a48069046e0aaa034cc83228a07da015c60d14a22834117861313d20ccc3ca87170ece1e3c3bf8775038e21dc09589a114f6033c0f089fb054e26ec2c6816d0332065c104820b00560afc03a8069050d078627c81e104d71b6c80241e1941a2904328826b046e07b4335823705f213e435781e108fa23e423d83950e8a2522135c267055508be5288ac3045e274a0dcc1b90e2108be09589a1108a06e63ca87171fd628ac1c483d10b0a186a0a9ca1d025626845288a550606210414d8a4113f60b9419887930e2a0a844dd858d0d2606e4515413f827e054c50e812b13422924506874313f61f9446f8a4082a7287409f8a55149213fc30981a3063e149429085230dc208bc45f866b05f21b2c3e586471482121440a413f943a04fc095826a80d303f408187070e061c843a8806902a616ec7f5426b9342292450684ed020a19d414582af117504fe37f8a1d054204ac4d08a51149226ec18184ed066616343c787931dca1c54091813f04d60bc4520426b985202a4135413f8d4a11ac34f413d827a04fc23142f18ca20a6c4fd42a3943a26845288a4913a629044dd8303090a0b9c331422f853608ba135c607046a137c18f845d070210e4781822d0a360d9c2ac88190da20b1414b422f8256)) (q (ReplayFast.packedGroup 6 0xd3c3d582148c13026407445fd891e27922fdc2e7232d08562748493091e2c1c10a8b12869f27ac16b829b0f5613a4002834f129e24fc31d895105ce2cc21a7c0050852143c3f4871b13be21141a7455185ce132c3344219908a270a03dc21900f604b44ef42658c86099210cc12d043201ec4f843e593fe27145a989fc80db170403642598c9627da10cc12b025a01ec10c85510536202412c80dd09120a9c1278a0307ca26c22a8c6010431130e37187e484b30aec3418005025a180412c82bb0152243c50f89c91432280c21481b3091e143c3ee8775054e15444d84219825608621afc67512cd086e244821a843301ec096890f1446139c1af8a17099a107c26180050432286a261c41f099a27244058a210536280c2b18489091e286c225c7ab14310d7e28284c3000a0d7c5118a1b0ce212242258a208987288c48785051392130c51084e104ea17ec29644c38a02046426182ef143e17f42c08a188bf717ec50f45fd89ce21422fdc5b10ff1086624482192021130e2e087f8838b130c0e2456b8ad6433400c407b825601ea2fac9f9090627da2edc4e70b8642ba2e2c0990bbe47142a545b98652141410f8c1713ca070e17b81c28b0317f41ea88c7039605142bec36d220913d62448493231e3dc451444b7891a2cd212cc32520021a1c12c829907ed12be27085e70a590d263b8861c82530b9c886407b80f604a44ed41c38cbe1f9488986fe825301ec484807b02520d242558489095e18040e144af865214141af85af15221f7477088dd13dd0d7e27085e7109614b21a4c35f06910d3e3d5834f15b10d7e194860113d610a41af83ed960203721afc7ab13ca0d3e2478aa886930ca44e189ef05ce0c14198878f0f2e3b843dc9057235e0374115c7ab13c904a603d8129043e1804255848903872aa44f54129843e180471f89c313da2e944f5407b80f6070c485407b80f6070c11584ab091204a44fa841f160104a6280850510960a043fb89fd219201fc214812921a508ae19489c5237a1e3c3cb8ee10f720d244fb834f01ba122446e822a869f1abc08c82690ad60aec4fa841314010d2624791af0457298c500860113f901ee0e1807b1215073626789fe80f7070c03d84ab09ca0c042448a9d13fd01ee0e1832915b620743cb87b9039a08ac03d8a6313f901ee19282fb0a0a122406e87f1057601ec20886bf130508ae30081cd93fe200c50041c3839a070c115800506920ca400280dd09ca03dc47e434986520d22115c329045609341af834f05362024153890d120a0f960b68e30869f0c041a7435f8652122424780dd0f562452115c3010c020ca4115834f869e139c48f434f81ee3dfc1738906845708ac1a4c48901b908ae17b87ab12e6432c1c4879d095a0d3a10dc6710fdd073610d81c3045614140e6835f0955073619484e10bce07fc0e6852c845712ac8e7884b234a0e8210dc1c304360d241158601070e0f942478aae87cb28cc4e783ed148508ae8d2822b091e0f944ec90d7085f0a6c4e343e586020b9c8de8f7f0f2e139c3dc8b6f147908ae8d28a33148e08ac4e7434986520a6c3d5865f0fca44bc06e834906bf0e1c58043498c0218c4316868f1f36107c4e68a3d0afa281a10dc1c305ee1abc1808329023209d410d8349092a126c24e84cb1486273c21482e7036646f442b878f0f2e291c23187b9064a094c78882e101ba01ec15d43498386046428082750652093410d86af09c20f5426382f706be208c1f28aa9065212241a443e59486123c4ea832506020ca408c82e7036646f47bf878f0942128c272846301ba094c15d807b05c10d7e19485050dfe0d7c2148e6286bf290c2478e6c84370ca408c85050cbe086c3f2434981ba0a6c21e8fbf07c509d617b801f1f0d086e42f86fe8387070c48e8301043612ac27282e901ee0caa10dc91d05d203dc19483010a0a0cc410d8bdf0f1e1e443cb86471dd61ee42b0845b1522037413a86b1064a180415d829b056a251c054866b054e25f449c84b712c909d6478894b086e30d44c041c3838612ac13a8301099e1394174832b89123dfa13ac2750912296c3008aa914ad09d619982438f1e3b8446e41c3860238fc19887970f72090c26781c31522225a0e1c3010486086c32384cf1c7e0cc43c787750652141440181c30ac2291c15d860101521c041268e631fb610a457841c3886e30d42bb89b50385090e1808e3f06621e5c3dc878f1dc2090c44b88dd0912296c53182578c02295a121c3011c7e0cc43c78775065214141218a5b057618040548701049a398c7ed842915f1090e1808e3f066208be3c78ee111a908ae20f8c0a843f27b440189ee839338fc8ca8f7e838738fc40e87910ed6296c4ec8275147906d604c85df043e152a0c9c255060e1d5425740f984aa0bac3c880f90ef645c20b7c25f068503e6353878f0f22118c77581c88057176c0158a1c805f401c46385d2805727ec0a98a53025605bc0158237045629444e9887913d100ae015802f044a0b9419589a0805f05bc0158a51152e268401789d28057064c1128cab032600ac155816f02a61c0404c81a3108613245b3402f85ca1a9c198879102260d7c7758bbf0ef61dac3c78ee5069226bc2e08495137621d45b48acb024a06d4017804d01da1ce407c419382de184c124416f93f604ac50e82431376) (ReplayFast.packedGroup 6 0x1f920b3c155039228d20aac2750cba126403a81b102ce180426681550926123c156845b1462433452342ad841a433452241558c020a6c274830d0f4205520b3d1bf05ee059c15684aa82cf1eac17882f709d2123c8c9801f02ce1d4c17389ce85e3133422541b184ea197424c81c900ea06c417880cd0d0212641868f81219a18045cb8b6b092619a2178c4e909320c3430086a311721d0417846a3819a1a0433442f1891e1b2a0d8d1bf0d4606c43d591a5165a0bc48dc86688d97124c5b142f185e20bdc18684e9003e059c772874f0f1e20cc8de86d915dd1a8e2748005165a2ee4489465d839219743d58b5104ea01d435190cd0d7f124c50a46a389d2142c3ee8b970c02288a32ec1c9093209d403a865d1692285c35f84ab03861adc18690ef015208fc28291290c021a8c50a46bf838613a428587df1dd6239a32ecb490cb91a8e37d84171cc5197651081c305e2288c2d9d0d706770a6c501427580f6126403a81c90b660cec13a8a8708b6177630089a68677269413ac7ab233a09d20d8c5dd047e06c419d8069202e008a13ac2f10f5609d417b91bf0cba0ab62ee823f067606c415681fa8cbb0bc459087ab10c212e6180868484eb21841808005134e139c8ce86848393072403a84b904ea19e4296c601149a116c52744b99436072625c80750932197413a91bf0d0e14b418684e903921a8c09280a91782464a0e4c30d09d20722351ce3f061a43da32ec499097201d427c865d04ea0c3430084e916ae1a8c2858b45178202a4092874f106642cc60b8b588d471f747708695a166288a03bc077004512e603d8499097201d2349c5c5095512e64cf84b90d0f13e432ec65d0b01158626789a48973265c8df852d09721a1c8de878f1dca1fcc4768351232514b625583510b8912e613a852d132e0c04300869309ce12e42b08a988d270c040e44687891e29aa342c98b1efd1a0e265899c8cf3133c5264657949e1ef44e8461d9486123451645b9931e05944d2452d899e132c546439188521c720e1c48f143101d603a8a4b0932187403a8a1b061a13a40e1839123220cc43c887971dd61ee45c9918f149a28d424984cf11650e463828a4c8387187403a8a1b09d2070c27a88731469070e17b8a1b09d214140e18a3f0fca1bfc47e804f1185070e2749121156d01d624c861d0b7201d40e183910a5a13a452b82e910a215b62498a43219a28b2296c30d09d22a7452b439187220c34296848f092615b4866820d0b5a28922b6ca330b5a2912296c4e90a5a00642fc91928a5b0c345e080a9024a0ac63a68ee50ef21e3c158439189d20e4406688fc87230e4416f919487231c1427490b10a1602a43f191290e2e216c51741c3943e0b5c0e142df8ad60b7c2fc435187122f041e580bd01720e4216bc48f092628648668a14838712642828701061a288426790ef015244a450a84231d5d01d630e85b906a201d40e1848f0f56290a0e1c4e903861eac8d288fc8387141415182d70152070c85881438996290a03ac499028614b43d5919307120f441e58553091e1eac8d28a33083a25c403a8a468a5b1eac8d2844b89d223f20a1c2f70d5e126418684e90a0a138427c82a305ae0f542b680a9017a02e437f852d0e8a04941a180230d9a173c772874f1ea2050c3c7883306ca0e4c8de897f227a2baa1a8c44b143d0a8e27c86af09c20a8c1a8444b8c3a16e422584990f56042c18684e9142e10745c987590fc602a438b912920b62852225c657091e112a32bc50505ae070c511810b079d187603d899f00f612642dc861d132e195c4d146638ad6197616f897c8caf0c0432b899b0b5a269232bc301134a133c7a28bdf0ac2263c2d88641a00e267230ec07b093216e42d989a30f564674314852313461eac30e919d0c530ccc3cb87b90a1e10744cd461d86021eac8df850509c20b5c296834d0b6202a405e80b90686008c7a883650c3a21a4533461d9152108c4cc45b380f6265a2b6c2d7095d12660a389da87df0ba426784830cd10e461b2802284570c0c24c4215899e05942118fa0828f0a9403d8147042a264427489df06060ba47c088511dca049405483910912124c4f285b905360fbc8db89e7047e096c153810d04550fbe26784e905d2214418189e507de41dc4e143918e0a051a115c39116ed08564f5807b028e264427484cf042a1224249848f13be0c0c1748e71024a0e0c054822b05360fbe4f189e7086e449c61a8afd0c8e46a2115cb1b22522c4a10ac4cf0cf2277a0a3c2a5028e27b42b6848f0455051e10a807b0b6626444f68505028e0fbc2d781c304310fbe17b84c3110e2c5a0a3c61d0606051c4f3821b13dd051e0a384c307de279a30ec505161218743ee8a9111ae13345838b050986070a30ecee51dc2305454d8afb028e2c3a307c887038516ce10a89ed05e21eac2d982198996279210ac215043215b624489e6843301ec10a899113da277c10c85af1582279c082856c843308644f3870f13ca17f689088d68433279c14d82190f1e3b9460a89dc8b7301ec7b343ef93ca237c4ee434f87de211210ac07b132227b43d585fd042a0d3c27487ab162e142c3f4871b06662c3c86b829b15f50d3e28282150f5612bc1a784e90b721fa438d8218869f042c1e78b0e842b1eac2fe87ab042a13a458b850b0fd21c6c19989de842b))) (q (q (ReplayFast.packedGroup 6 0x23dc03d812b06520b942e88685063a071406e83310f221e4c38a865f0942128c27389d913de1d54150810d04a60a5c2478b7e838b132c0e2468591ee01ec32f84a10946139c4ec8a1300c627ba32fc8f700f6174417283310f2e1ee460b45d186020c144f745b39446256c50145638fd6256a283ca570852247225cc425082e24a2225c429132a158c4d3442f8a7e0fa608d843b0a59025e2e1841d012e141a17bc9970f7a269a0e2c4e5107d02de5108165143d0226133808900ea051c03d80b705ee158454887dd1dc240443ef8eeb134e18040b340b787d213340e2912f0b620bdc133808900ea01ec282899b1ee202dc4cc89a30846162c7888f010c410fa6133808900ea1224217826705ee022403a84e500f6051c28587e90e360fa42e8442f84ce0bdc044807b131d0fa6133808900f60bdc0e2829b00ea139428587dd1dc229bc22589a685ef099c0448075091210bc26782f704ce022403a8465053605d217bc267011201d417b8489085d0bde13381c5054a44bc2d8829b0cbe0bdc0448147061a044c03a846509360ab425c81b3237a0b9c1f4878f08c6052480a44b983ea271a217c267054a0a6c0448147061a01d4272850b03ae1fa4082871b085e46f450141c584ce022403d807509ca12e40e2899d131e22744d244b984ce022403a84e508ca01ec0a381c5151216cc34184b9132d17ae3f4871b0ba346f44cb45b384ce022403a807b038a051c4ce898f11ae1f743f18ee10e2e40444d38131120618044d18429066b17c4270851913350716133808900ea071426581f50e590716133808900ea11948c781c5028e0c3427281d70a1604143f4871b066a46f419d433584ce022403a8465231e051c18681d7020a10ba094d1bd0ede04a20e2c131038907ee0eb81050436284a0e2c2670112051c03a829b08ca463c0e28497099617ac50441c5861a075c71d81051219029626281c48113029404488f703f6263c1738335098715844d2845b0e150cd614d87ab132a267c17f8335091219d44d3831709860a9c4d1849f8b1a26320fdc0a511ee07ec098899687b326944d18b53120507664d289031336174424f4175942207d452640a58c0a0a6c2d98303014a07641ec89270f1e1e447728eeb0d4605d42678f45182a292a1ecc5b3014a0f620ecc08903f604c428284df0cbe1f9489781d90dfd0f664e383d913a107661c0845d0ab210e40ec45b3853602940fd8131055b280c0fa8a1a814b0a9c04484e90f56029418185b3055a133c7a2868517ea124c5168ba9224e28e2342c7e90e36468a156c303086e249c3c987970e2a1ee415684c9019a466422e8a57224e1634323897b0d490ab622284e9055a142a2d9ce3f0d96275c2d989d509d2143421b838308462af43c88eeb2312191c61a860e8b6722643f440a5811207ec09887ab03d610dc4e48a2105de029441287b9143e04c40f584e90a160e0c35f8681142d029605287e702ca191c61a8b4e83eb12240fa417594220594507408991ee02244c7817501121c1a27ac311043505d62748089139e2adc3f4871b0e420ccc4e4408991ee02243418175233a23dc15289970c0209d634289a682eb23dc044868304ea0a944cb919d11ee268c34289a702ea0e844cf417582ea18a2044c08909ea0b9c2d98603091e1cba2d9c08909ea0b9c2d986030e5f291c19a872c8b6702242a884f5854a042c30184f48113022439785b28e73293c8948a308e5f0c0c3868a47124e1e3c7708e2b0e5b0a6c50445b38b660a9450c45b38996022415284f59446070c2d9408989d209d404483030e1a290c49387970f722e4c5198175053613d451f81f514111c36265848f105102263908a190e1a09d424781fb0262287c0448a1b11be0cea044c13110ba13a4265850b0fbe1ed4100829b02ea280c50b830921de075c05480fd011244a450a40898b86022213ac2750e1a46543968613120e2764098845b13911cb64eb82758e1a23dc3968275134a240c09889970c263e944d3468589ce0c1434242758e5a1c348ca872f04ea04c417784e90e721d2e4288a188e730bbc334427589d21c3413a472f923a04c44148a208e5b23dc8ce861309d21c348ca82750fea04c417781c310a2116c5234721826207ea387ca4316a62912386c0cf03f5042608483308e17184c4d34707891e273a371c50f0a1610a40a146cb899e275a307d0cd144917464a68d1914d1127e20f849e87b330543a587cd107909762e8890c83f70a9446841f5861204142f5849703ad070608288ba8177220c07b408d8996235c2198e1880fb1ac41918da505ea089404c807d11ca023203ec2f50376089404c807d0b7207ec0fa80bb004502de17b883b0c1d025e4b487e28123025c4d8407d838202dc1ec809100f902ee05d825c8d47293460a8a108d0303045e0465d87523a6a0efc1df1cb117e66978aff1cdd11b66f5846d1d21176e56784788b7308940dd82f51fa114fe26e83d5017a02e41a1853f004514b635884ff0e5d112e37387e486a7026443d42f1931e269c4d1830f0bb509d648e8915113a241a0e4c91d0722295a03ac2a500e906c64d183531205059e2dc89a282ab1ac42fc407582aa01d424c807b02ce07244cf84cd0a5a13340d891cf09d2463c47e41b193a213a418084cd05ce3dfc0d8918e8393055450d41b1803e) (ReplayFast.packedGroup 6 0xe413a86b122420f2428584e5133d0236041808d02e207442678a570d5e02244fe8613056629645998a4a83a30744107822b0a1e108c4e590cd0c260c964e882bb96662762115c2e50455083e0e8834f0a1e108c10786130431083e181820e84331ce4518874306c21e9c509820387960e340b741d186060224559878f0f2e3b843dc850f084627cc866861313f2415c50041c3925602241a78ade82e313a428587e90e3624ac10c408d810600e4044808d1326266430990cd134e02de599899e811b00e455784231345020e05b808d010604e4274810b0a161f7477086010d2904e601c89968107023450c8083016f02340e14083816e080c046810b007202244cb811309d2142c3ef876b13e2272450f8a1713be0bac2e1841d090206cc18681d10a121d6404181710292052c50a91291436352407f8138816f080c0468039143202dc246848304c328545e08a1a816f042c4cb8a1909d2142c3ef8eeb0f8a1f743e48775011227c44e489df016e06cc186854114460f5415184ff082a286c156837f08661944228901f06b219ac2dd85a10bc209841dd4203811a080c50c8483091a28548948a1a840702341018a170c26023450f841d0a0a1bfc7574203811a080c50c42b59dca3b8412ec40f2261080e101808d0906123450a86811435080e046810b0072265c30983cf1445058e4e4820313e102360b1825d01190a3e247866884bb022412e89c505ca1aac77086012166276212ec70d1ff63b8430090b3148d02360b1808d234a078c172825d139a255c4ea425da34a078c495834f04ba290c30e84832252292a12ed1a509d214345c98891225223ca0f1c08913fa27d45ba89c4811b058c04681e3139e120c24689d11782272a0f1c163011a078c12e8a43108a1e447758165148a184c151918e84bb123c04641e382c60c0c27481e304ba291a0f1c70d02c5023618184e90072023449581e30996291c4e7825d906e21120b1c039233a00e40b186830c0207120b1c163007246720b1c163032f00e431489a282c700e412e81970c02058a0cbc99d090612340cb425d807226744d19121096e235c0cbc9991782267a0b8c5c30f8a1ed40cb835b094a129c0b8845084330c0c044892713890826044899284073b244d841e38606044c495849b092e132c8ca89cf124e1e3c3c887750f92184c27f8665054608641bf8a3f0366018c3aa8209203e2824129816b0cd60c7c14b41c5807209d20b1c0390d0609d2046c08913ee27142a88992807304b401c8601011a0714095850511ee093405181e302c617bc3808e731cda36342088947091215dc44d416383c602340e281630256028c33b80890072140c358811909be080c0c3843b0815080e1b4825d008206ac1e941e38e7a00e20b1c12b0a0a023447b824d02c6080c13481e30ee5058e0e2812b014600e447b824d20020aec3b984e502c61224816416381ee058a12ec369070236fc020416382c6243a121c46b1bbd078e2448e58838b04b404681190ad6023426e8039064a140c35881190112141447b868b118e071417d82b50c1a227c7a8869103c63f4a101c7011cc5071601c808d0406137434587c682c702244a0863b1ee900e60968163038a00e4095808d0232037427e843708f240142bf88f7219a081c03d8243126e033433584e70a1a371c82387df061e3bac85d8b0c8487058c04680390256037408c843709fa11e4802857f040e0334866866b038a243c29e845b092625e20e2c12d13b2058c08c808d007204ac06e843709fa11e4802857f040e23dc0e28a5b13de202c51e4207886e261c1474163807204ac04681190ad61dca01cc12d0256058c01c82430112081c20f89f51666285a121c91f083e28f201cc24302c627344ec84cd025a02244e280391391090e096824282c7058c04681190a021602121c1630112090c12e8b331e221f747708605167509765808a22848728044f883050486249a103c089025608ba0e2c12b123d058e096812b023e02241178163040e10a40e288f71e223dac59d41c581120714182835482c729642148162845f247c5a5890a840f27f45998a1e838b2ccc4e2416396023c9a0accdef1d5a11a474b408d811a071447b808d02c6056415d80a9139e21bc4f24159811a058c0958773122a139489084890c021b8a046c08d025604b42828163064a022410389f1038619440ac8a21177e0ad4410866b102105660e1890f13920aec05481190c02287c21490d300fe021c50b84e10a5a10f40ac4207825602340b182bb015223dc1039121045e1c1c3008a6313a908be47b807b0256058c04682bb0152081c890860113120ccc3c8848f182e298c12e84a1094627ac12a82ff0ea9081e483886f12110236117808d025a27220eac52913ad023609688f700f60bac117820702c604ac06e89df0906235c0d987df0fc61dac7758733177e2884328808d06b21cf40548601143e10a40ea80db142e01fc2708f508bfb19448c1422f82560ca42fe80dc840f04ac103812d121d081e09585fd122d058e0b189cf148e04b450c8305045e249a0e2c12d1431058e47b807b038a197c096831d2002277c51189c9015206cc17581c309ce0c3c265850b02c61f743ef87e10cd61dd43bd8715040e05ac14b82a104a6194435291411361197e0e2812d1446280c0e191b0838b)) (q (ReplayFast.packedGroup 6 0xab200bc0a921fe1d343bc80c1002e277a010c0390a0a04dc03681390c02008401c899b012202244c9804f134e07148ce80c11666083c866899e827300e4010804f1346065c06081e32339008601c8f6700da0082046c9bf177e26da041ca11177e2822036c4e9009e02a418181251dca1e3c0448c9115650086027803900da008427385dc804300e40448993131e00843018991237a1e443cb8eeb0f72305c85d899d0baa2692010c039131e02a44d380c1132206cc010406d807202244c9898f009e01b425084a309ce13944d3899f018226440318989132901b601c898f009e020c89080c1132246f43c88eeb02ce138460b806c8107263c17b80c1132101b6217899c80bf20b43a487df04ba142a027c0390a0a04dc0278601011a020c02f806d027200e454089df142e288c18684cd0436286c8668b970d7e16aa02fc0390106013c046806d132e27244ef8a23061a1a1c50d8f2914062cec10d8489106207ac29c877921fa0dfc0b7805f02d63bda05bcbbd147502360468601009d0236036808d010605c405b8219219a0e6c044822b04e60c944e24273899a46f43c787971dc21ee48598a910e7108ae0b289ee8433433404489f5043228f205bd0cd007202244d380b7132505c6036808d010605c411584cd05460acc1728273237a465c334878f0912105c0e88b97145109ce15982e5099a09cc4e542b3899a02244f989c5082e17ea151c4cd093227841728273882e465a115c089139a278c4fa8a3d237a1e3c7708ced0cd6450c10ccb33146905c60368039011a05c4107c0911332263c4c889a7082e17ac8e541718072266a094c0cd1476116c51e408d809e18040278083011a0d8461c862307a50236027808300da023434384e9011204a40b2817104e645ba0b8c08902e20aec4e24171a37a1e3c770901082cb0da424c41298d0e02244ec89ef1402293c0b2854521fa284c03f81290542052c4e041659462293c52d84870e090236036804f010600e44c78991134e46f43c78ee10d0e33b4338899e80db1814027c08d143e02340b8804f09d2272450b841d17261f8c38b8518809f02344e4804f00da05c40468083011227c40b284ff0c0e05543328a1b0c1a121c1078a1482cb277c26e8a230eee280c12f834d02c9080e1e28f02809f01b40b8808d010602244f889c9143e277c1018a230c0e13fc332860d041e0554027420f87aa13741b08c3907a61e04467404f89fe19942748a151032108c10a88a9144216c402782d1055a1b6c2fb420392fe1ddc4198a030f72143c2118a1506c2080a036c08d010601b435f8489219a286a0b2c489143501b6309808d143e05c4274806d142e272451184cd012e435c4d881638542280a036c613011202344f889c905d6287c511816300da28820b1c08309ba023450f86af02c6108c50a83d506c230e47e581650795058e04680830112143c3ee8ee10566058c50d82a10b6505c6046813882cb173c3c0408d810602340b8820f02ca27ac4ea91bd05ce1e3c10c8a59045628e42668433232d08ae0aa840e84333b942888ee1172e33b42358a4a82cb083c0b8808d010613a40448165138a270c172822b10ae2e4c4ec89cd02aa08620b2c4e9108a1e5c3dc8b9305e221143c787911dd6059417384e909120a8c0aa84dd149a124c1ea84ff0c0e28a43d9866485470d6c32b88570546296a1adc9ef172e279a1a7cb970f1d083e1ad820f02e213a4046808313aa28e41a784cd0a1a10ce20b8a2d219a103e2448a4a86b7083c04680830912198c525420f82e20234041820f06b50f264388b9286b713a4044835b139a27141158b9286b713a442287970f722e4c178c489146a43348dc420384061e9a107c171011a020c044820f05e22714309883913b10bc6422878f0f223b947708eeb0a2205943098a5b172e33b42358a4c841f023404186af041e0acc10cc48913a1083e3578171011a020c422878f1dc2184c15984892166293a0e8c493146105c60468083007205c44d181d103c7022401c899305ca02444c7899b13221074178884f0942128c2728063133e21044ca41d18072263c4c891bd0f223bac0b386af091225f44cf41c3892643344cc4171807205c4182870a82e300e4044899305ca0cc43c78ee111aa1c2a046c08d0386065c0b881d1099a28e20b8c30309d2044c0448171093613342d78b2d13ea27340d991bd10ae018c115878f0f221e4c51e8a070a1e1dd4231871504a616843358618838702340cb81c3099a2734422878f1dc242cc3098a3c83a324ac0f141c382e2065a048c4cd13350236041808909ba02340e881130606083c0e1849b13d627544fe81b300c60b9c4938a0f0f221dac28d814b054202420e1c083011a074410784e90386142a107c30309d2044c26e817106b60b9411583310a1e1e3c2118ee1216608641e486cb041e272a1e4c2e506621e3c3e4842309ba0f5427f81550c0e199430683c906c230e41e9878117010f261bf8497093627847a688191452018c027846f140a19ac2fb43699666279a1adc171099e13a426e80891566271424c89ff0f2e0b9c42b87b91402143c1ea84ff0c0e1994211860d0f0227ca0e8c03903a2268a13ac6b112f9074601c808d010613740e884950ac2263c4c882f72242143c2118999041f0d841ea84ff0c0e19947e5878083a3) (q (ReplayFast.packedGroup 6 0x37c01680f71226107447190cd122d00b6274891f1402296451e8b930fbe1f8c3b587330e2e00b206fc215002e025c05580bf01120d8486687a7187201fc2d880df0622050c525821b091214e41bf83ca82870c44274814308523c620a1c31101ee086c48b40df923e280452c8a4f08522dec244886d1382396411489ee81771aec48940ab842a02fc2748097011202ac05d86b701be24444f988b7144a0af406d40df8176133c35b80ab042a02fc27480970072022406f87df1dd61e6c30082a281bf14342858425082e121c06d8912817702ac10a80bf002e02ec4888a2f0de220ec0518a25099a021c15982311b1902ee00b82a90112085405d89ff123a08344df84250a1e052c3f18767033502ee05582150176109404b84df002e0bcc37886cd0c8e02fc249850f06561f743f08ee50e2a2cac8be89aa8177005c378808905e6242c24982728157005c1548215017e13a405d80ab145a2d4c48840bb802e025c04480ab13e626cc5168a2f05e6137c2d1909b029902ae10a80bf09d2005c04b8039011202ac2d188470926050c05d890501be26f4285842905e6137c2c587e30e2e18842d883451e61050e0a5858f068a38a2055c215003202fc2748017012e111404489fd0432242c21184df022202ac28789f50fba3b842f8897d14022a6c4fc40bf817e180400b82a90112025c0a1884703aa005c01c898d219a06c20eac0390411050e05f8601007226640448039042a264c05f84930286005c05f821500721bc441d80a31bfe36620a1c561134a1e6c4128097007215843dc8b210a1a142c25c848701b71a1c44b40bf8286085404b8039134a036c1ec81d90d6213944be80be828700e44d1809709be005c2f88039002e025c10a89030112264c3578143073611144d384e703aa0aec4cf829d105a20c43b587330e2e00b44be899a853b38ac14e89948577139c481842909123c443ee8ee117ba26441148e5883ab025c01c8215120610a40448993108e31b44c641b18296269c4cf867109122a9471041438286085401c8999134a124c0d841438286053e00b875f012d050e00b803913460aa401c821501b6005c04b803901120bcc26f85a3213607540a78993028626320eaca7514c205362c6814382963c7471440978286025c4e74143812e050c0a684e9011227140ea8c16829b053400b82150286025c247832b0996241c71d89c2829b050c04b814d13aa1c1c00b84e90996142c3f087150ca222b415489a8829b025c04489c4828700e44c78097812e005c01c8089133a05340a182bb0c0246544fb8a47148a0c9640d879a8577180441d91a5148e28cc188841f208e19cc14f8a08828700e404b899d029a13a43878097029a005c35782f302861b9c5218429057613241f08f31231e16c445442bb8072025c4ce814d0722184c4f241438072025c4ce814d148e0aec2648143234a10a4828888f13ca28fc1ea84f90e8a0c945e080c506ca3eda192c4e9232623bc37142bb948e290c21488ef088d053604b82151229025e15d8097064a0bac0a683350ca602242f980170072467476686eb0e26269a0a6c09705760c9404485f3002e123c0a643258072022419282ef13260cd62748850864b02244ff42bb842a025c15d84e9064a0bac04485f30996005c428850714ae07243fa850d13da19443f08715115a26fc1148e68864b022410c42bb812e085401c89a5233a06c206dc87f07b1025e04b8215064a0aec24780171076028c37884cb1c760cac4f1893d01b50cae37882311cd90aee10a8097091e0aea192c215012e005c41d80a30de200e41928d19091e366206dc41f1b2d025e06d84cb0072025c4d184e9091e305c71d87dd13d6433c17bc61314b1025e0448039002e036c04b84cb08520bdc27483910a1a1f8438a848f0ca222b41e7832b0c260aa44d5432b802e0aa44e042f781b610a40448039002e025c265848f05ee2644195850f0fc61c5c19a432b92ee269a17bc613099610a42478651134e139c84e844b0fc21c54456829d1319025e4fe84cb1326123c04b82a91359025e21484e90a1a1f8c38b82f3012e413c4fa85b1068a1b3a06dc2151236085419284e9002e132c24782f70be2138406d891285ef13a417b8c16864b085401c890285ef1f74867891e84e72414861827285e3132c2728f2d0bd10536328814d0dd63b320a6c29f02990b463098a30857718040448017123e1e9438c829f12190ace4f089370e390a8e4ff890b13e6264c500842510c509ce0a58e2284bb3c9c5a1899e8457242c4c98ad313e908661f2890a842b04c400b41c5948a120c526414d94b629143cc8a1081bf26f44df82151365036e2e1841d069102ae20f850f0fc61c5c3ef87b5010e170c4aa83eb21a61cdc2c48feb015500b620f80870b8625540e280df01b60534022802c81e7194421a80f308a502ae055802c841f0e3420a41e38ca22bca0e2c41d0abe2e4a0cbc417119505c627391aa82df1344388416789ca0caa09cc651115901b629488d6809f0c441868b0e804314fc1b0843b1e81005e00b80391ecd005e00b8601004200e44cb84e9009e02a451183110b51005e0108017142e287c20e8039132e133402780a9018225744ef4017807200844cb84e91392013c054801714461ac406089df061a049477287dd182e286429f897d04be) (ReplayFast.packedGroup 6 0x8940dd856700e901f6007812b132e13a450f89f1011e01f450b8b930fba3b9430980bb01b7305419d407d93e2005c04c807d093202ec186852303d602d40eb8105067502d62438483142a1e9c50c408f801e04ac4cb84e9143e288c03a800f13e204ac4cb8a230622023c0f580b5144627c410d80ba816f08940d8408f801e288c095899709d2287c00b8505095e01d650b88ef1725003e00780750256268c0478bbd14ad02d600b82250369023e03a812b1346003c00b808f099a148c51c408f860613a41728167051e3dfc2b68a4a80eb003c17280170a0a01d42748303011e132426780b5232a033404c80b713da215c1988a5b0f1e055477288430d461c040d140b78c26005c0078075011e02d40668099044a23948ca84cf0a0a1bf43d3856b145e04a48b68678816b003c03a808f099a0c0c27482e5002e02dc05a80db234a0cc43ca819b0e2e281c0e088c310b6183a06dc523002d02d626684e90a4602d205bc017099a126c264830309d2044c17282250376159c8d280b7147a04fc5038c9104aa07043c888c3033213ec80285e30fad02de00b82250376159c8d284cd09d20b944b08a0703820ccc1a788c2811f13a4172808f0276036c092884f083a02da092c9ed0d76278a06dc08f060613a417280170132036c21183310cd21e3c772812501522ef451787a72252071209dc08f0c260c0c27482e50276087c42b884f0662296c0948791210e3bac3298a470b5a116451e413b802e089406d841d037904a62118a31100628ba06dc2e5232d023e18184e905ca005c04786130a46036c427841d11e6059c1478a35219a28ca06dc3c913c5023e00b84e905ca023c2918957016b278c42b8a3c811f005c17282250376159c4ab814e80eb01d4047812b0ac1023e03a80170256148c0484075801e01d400b808f025626444d283010b5a2f7c843899b0b62194c320408f801e01d4172808f083a04ac4c883011202059c3cb899f0f7204ec287408f802e148c095899a80eb005c09584c30e1606ec11285671336139c439400f811e01d44fe80b500ea023c0078a57099e116c17b400f93fa005c2918a39001e02d605d81f50536283a007c01701b6051c0078a59141e3ca452591bf0f5602d45218a0f1e52292c86787dd032e44a45164075811e13a40bc812917261f743ef8ee51dd61edc4ff817500ea0a6c351417589d22e4c3ef8eeb0f6e133420e86130f46296a094c179011e0c0c2748017025227fc4fa84cf05d239c409280a902ea12644278bdf0e0a108c2d889f3200e44a42fa417590060692094c179011e005c28281c3093202ec03a81290e0207548ca80cd099e401c0ba85e50345075600b829b02ea0754211872a83ab0c0c0ea8e7117be1c1460a85b10906281c8038a0883ab28ec5178a1101321e9c08281c503ad04a60e180bb002e0c0c0ea8129200e16c45ef87bf14b507568ca81d507ea07142a041d594b60fbc52341c38c26005c11281bd825206d604c81b1818203a20cdc2f909be11c412082f9037905e6047819b02f106963098a00833713a44394179802e148c4fa8179017607d414d8a0682f3005c0a3814f8ec228f2047c12b1346264c0a780bb011e01d4272830102f215844d282e90706421c4278f7f1336191c2118a89180a26620bcc14f0176139400b852310e6266a0a7c017029e2694174817913360e0c273870a82f301f440189a6829f005c0dd82250ace051c007899b0122269c4ca841d0615053617c88ad209e19442d881bd1431051e35882250646036c6d281e1016a16c42f1854300023bf209dc1c3233903be0da8d8681d70c740d240df89ba0fa2027c303009d036e04a85b880eb119403a403b907600ea05fc11b0cfd02ee1338074812f03bc132408f84ce051a034c08f00d10226183813a8073046446c4037804e03aa016c29302f1005e01680390156085401b898f09d202ec00b89d701122714483841f0a1a3b4c3ef4037805a02ac4e64017805a005c04b80ab017600e426f85f1042a263c4ec8311006e02fc4a18945084a2b9a05fd0cd0436274201bc02d002e025c26f85f1015600e44c784e913b202ec28687dd172e00da05dc4cd139902ae0168097007202244c789c509d202ac36589d7057a42ec4e888250f72142c24990cd139502ae0168017012e00e44c784dd0d5e20ec4ea8215120e10a42f8897d006f276444789d0805b02ac05f8097011200b410a80370176180426784e901b622dc51e832513e9036e26786b7123e242c11380de8177025c055802d006e0bbc2678459104a1ee410a86b71522036a01bc215005a025c05f80bb006e033451d891d15a6107c4f6814d0c06296a0a6c4e90a1a1f745cb88e3112d00de055802d002e025c26f86f1216e172c17986cd0cb619540198593006d050e51e80c913dd02ee0168097017e005c41d8687053e05d2016c0bf09d200b410a814d0286053410a802d017e13a40448bb50176242a0a6c0ab012e00b435b8089187230446024143923622dc51c402d802e025c016814f042a141c05590cd112e12244328eae81bf433444b402d81560e6c05f8097088a022410a80df005a050c48d8387219a223c52541438112025c2228017017e02ac1cd821501be00b40a18429219a223c4fc8a351136170c1548b7b1371050e0448097088a02fc055839b042a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c0588a5b0652017c01b85050502212c37f401f80be01ec007808f002e12ac05882e5003d03ce00780c8819b04b402f40b180be04b4088408f806e133451e405f801e023c02f8990811f005c255805f01fe02c406680f30ac216448e7808f132503ce187821a819b0c3c341821a8163048c02fc12501e6005c25580b102521264066831113da133c176805f027e3bac2098bad13c611644f041298162005c25580f301fe2cac3a7883315362cac77287dd175a005c01b81290bbe02420a1c5df187102c600b84ab024a02c424c82bd12a5017e274805e827f13a4686412581e603fc09280b7027e164400b413f88ca01f40664125802e03cc07f84ab0b22473c092813f015a425a09fc4ab0b22473c09dc037045d04962748037019204445dc82e51401044601b8a2281e704440798125016d03ce0798111232a38ec00b8489095503ce48481110192005c8ca80f30955044607f8505022220ec09b4139806e132c5234111a34a005c255811109ea04a601b81428223242400b84ab234a03cc06440ff822203fc4d14111816e04a408880ff132210a44bf884d106504a601b80ff134d048e01b89a68223240c07fc11113d602dc09180ff0852223a092c49913da01b44f24123819a044607f8b2b0e9e20cc0888017202212aa088c111006e2962088c0ff16563b943ee84291e2202da085c037148d03fe058890881e70c3410d40cd806e27ba064c037123d02c607b830d0176245c01b821b123d00de01b88f7019900de007803700f60322055c0a9184d00de0078037019a02c407f801701e602c401b84df0ff6042c1c380ab01760fb2085c0b1006e02ac05d80dd01e60b9406680f702ce066c47b863a81e700dc06680b101e603fe0e9801681e702c401b84df01e61fec00b40f3815600dc05880f3143e02ac05d80dd12da02ac00b82f909be03fc0cd8a0281ff3c443f187170fc21c5424486750d42191c8ac86d081e702ac4874037801e02dc300848909ca00dc46b86e3122900de89080370156243c2148601143d00de05b8601016202ac788890f002e1f8c39980cd006e33c43fb40378156122478887df121e1f8438a87e30e661f140858a19143e217450b865103c603cc456873d01521da44748081006d033600780c981563d9a05dc005002d02c605880ab001e005c00282bd01b902c600b80ab001e001406e8489016202ec07b9195019a2aa452b8b010bbe109461c8a2e817702ac007800501ba0e84058ca210157184c00780bb00f602c424c80ab0be21324152822a817704b400780b70156139405886e70c020c6415480bb0be213fc26484df0dc21224335850b0fbe1f8c3f087c50e2e1c5407f838701921c7424f861e819303244f290e90bd103fe48a8139120903262c689aa817728e448d89eb0192268a05bc4ab002d02ae05886e7050202aa05ac8c70c1a2382058c12d002e02c405a8499001e001415e8896816b02c400b80b5001e001444b80b7057a0a944c940b7899e122471d40b58162005c0078005112e0af4152890a816327b40078017000a225c3008257016210a44d281c9165621b406691951dca01fc3d387dd175a28ba058c00f123902be45886710cea284a048cc391461023e599899680fb05944ef407180ce0d4200fc30102cd003e00f8601001d007e098812b002e007c5408a23132e0c44038821b1436433c16b85aa80e3133404781ea803f003c00b823f00e2007c26484cd099e02dc03e80c70bbe173203ec30309d2005c1728c91166645543c780a90c1202c200fc071060613a4048839b001e005c03e80af1402007c4248a5b05d22a748aa848901521ce2057c00f043602bc30280ba815f13a44fc90cd219e27dc3ee8c1680fb01c418184e901220e6c1728c9102ce45543c780a91dc2235439c4071812204ac0078017134e01f42738305043601c44cf82e5219a46747bf40918256003c00b8091015e133426780b7016a031c077c5df200e1712063c4cd019a22548d240b7947a148c52d40b5860632443c78017166602c42ef90070d2502c68d28b97118502be0078605002e003c0958091015e0c0c05881d1140202ec14d81fa81630c0c10d80bb0222448443540af860613a41728c9101623dfc3c780af03a102464cc89a709260c147d289a50a4602444cd821b21ae105c4ca8ab50f1a02ec4c9407d816a0242038c9a713260c1410d845b054e02ec4cf89a500fa01c43d591bf03ca1eec59340b586a61a0a058cc910f2e1ee41728a91126a3dfa057cb97232501f62ef854b01de0264148400f8262003a03ac069050d019e21f90ca801f005c0078a1f0256265c274807d00ea019c0f58a21018e1aec50b80af143605543a540af813201b405a8a190a160684803406780ea01f4007812b132e13a450f801705f2184c4ef830d0a46285c266841d17261d643f187e101521c5c38a806714360b5c8948a150b163fac2d886a50c8e194436884df1431019e18684e9002e148c50b8b930fba3b9409187e10e2a1f8c38b84cd083a1d6405880af10ba033c23280ff09120ab40cd814d143226c4178823701ea019c691407580fa003c095899709d2287c00b8a2300ea07ac51086bb142e026405b89df12fe15044b88833016a108c3a788a704c102de05b801680eb288c00b807513be10b4047c523142d01d600b8a2309d2) (ReplayFast.packedGroup 6 0x89411f82370132054c332881309fe3bec42186fd03de2c8c0f48403034b22d40a741a38346069438088b50c96163413c8ed4843302642ef83fe800b00146554215800a0d9a015c0050055054e0028152841b00145494209800a2b0a0fdc0050aa9038e00280e283eb001464c4061800a01820f5c005152d078e00287ac83c300143b241d9800a17220ebc00514f507560028c6883a3001453941cd800a10aa0e4c00514a507160028a0c8387001459c41c1800a2d520dec005149106e60028a82836b00144d041b1800a29fa0d2c00516b9068e0028b5a8343001456e419b800a2ca20ccc00514d9065e0028aec832700145724179800a2ac20bac00515a905c600289d282df001450e4167800a21da0b2c00514810556002891882a30014566414f800a26ea0a6c0051571051e0028b1882870014528413f800a2df209dc005171504e60028af68253001409c8129140504e60028437141a13c41e6812f02462654508830305d20f9c1988a070f1e2e6413a8a12825304d45064123800a283437286f31426280c0948139024626544868005141a0c1427884db0a2e04ec3778a05141e109c2c58532827713bc3a04139800a04bc5064129800a2834094812f132904a60028a0b1426283409a8a03024b1fac54d4123800a04cc50641118bb221f2085c54f1b4503fe35986b5006503e60028a5481ef00144f440f3800a00d450e40ab800a28aa052c005146d00d600280f7015604cc079812b019a00d4002815314a626841818f990c06294201ac00502a6029401a80050f5a294c4d08a0d13d21a9c33a8105032502960028cab000a294c8848a40806b001418f8cab0f5a071c0a982fb000a054c17381c714a627a4353864d020e06cc8de8a37174e1e3c3c885b108c61dac3bd8253014a3d7c150807f006a26ea079c133015604ac00280f316662952079c005152e0d5459740ab800a03dc00280c9015604cc52940ab81e604cc09580050056274c4d084ed0aca29c4532878f01323b9405580e881ef04cc52440f3800a04cc4fd40cd800a27ea064c0050266054a063c0c714ee192c53c40c78c9a2c0a061c00515ca2d745a6880b161502ee05d80c31abe0ef46a740c387860efc75940bb9ab23b0c1e08eaa804b0d5c01280bb10ce0ed474240bb8782474205bc0b715a2193455540b78c96194455640b1800a06e2048c2e502dd023e00284e280f70bfc03d408384da17f203ec4f3098d01ee176832d210e127407c406d860a415a02fc2ed09aa171c5dd82bf018500de0028c52803f19c41af4017800a2cfa007c4ed1771001600f88f7000a003c1528f66800b003c02f801f002e02c40028037140201b401d812d039a13d44c9406d800a00dc500805f016227c4182806d039a086a036c037000a28044f883050162005c00f821b0996031c03e89f680bf017c002807b121627f4214850f0fba3b840028037140202c454d806c80f7017c00289f112162aa44fe406d825a264a002c00500bf12240584005801e017c00280cd0162139403d808300da133c28587dd1dc2433c4ad812d132901b600b80b1025a01b2041c07b0162139401b8083099e024428540839442158c508407b8162139401b8a1314b6133c28587dd0fd23b9438d8c1511e901b648e89a5219e1f74209850f175a28ec2838143145d001602f806d011e01ec00b80050b2202c4194812d010602dc3ee850f175a0e1c2148a2d0bce30e205bc0371dc2433c12e40918fba1fa4770871b22ca16ca03ec2f900f9023e14f807a810703dc27a890280f7005c17c805f003e01ec03ec1ff01fe0b2c32a815080f701ec058806d166602c400f8a1708261f7477088f71536265a03dc06d09ce03dc48782e5235501b602f8037123e02c403d87dd0fd201b47728ee10e36284c1998c151e7a16ca03dc0b109ca005c01b850b175a023c2f3809080db448401b829f1445017e02f919500da139c28587df1dd61f74770807b1c56020a03dc06d00be465405d807b053e286203dc713053e2882036c05f006e291c52d806d0161017e02f807b00fa02c459984e7019202dc3ee40c991ae286448a883b0dc502de23280371dc216cc86780f280fb007c02f810b00f901ee05b80c900f6017c00b813909ca142c3f4871b003e00dc088832114e2269a088c0371552296203dc111016204e401b84e500f6142c3ee87e11dca1c5460a8a23006e17f40968a8e8223017c00f80371446042e1798017037607fc2f38223054244ea05dc2e502e1017e8d2805f09ce142c3f4871b22ca02c48d2805f09ce142c3ee8ee112b6033450191a509ce142c3ee90cf1dc202ec01b80f3825a0972066c29f00fb234400f405fa34a02c4272850b0fd21c6c02f8333022101ee01b8a1280bf00dc79e91a50162139428587dd1dca00dc60a829f1425007e058805f025a01ec232801f00f902c600780b680f700dc4f7801f819a02c402f807b019e005c25582bd019e005c255805f003e01ec59980f3002e017c00f810b10962882085c01701fe07ac4bb8b6081ff00dc282885281e7033c00b84ab003e017c03d8b33019e005c255801f061e285c266821a8163017c03d800f002e12ac133813a803f017c096800f002e12ac272801f00be01ec05884cf006e044418080f3153e2bd421285b10122003c00b84ab00da042a058c01f006e)) (q (ReplayFast.packedGroup 6 0x2b2c0e785b104120ae415f8c910f221dec13788a100ce059426f88471aea01946bc4067889e11346bc8b9d1b1d0196323869d0d9218cc6bd406382aa021c052404186ea462c52e403f89ae414a01cc5d7039500be0438098802304bc0088039005e23dc80080a705fa00b406680f701f20714172854c805b04b40b74011825a05bc09380a9025a04ac01c802f002223dc08c8155019a174407b80f903f645943c787910f2a443c3bd8733038a03ac150814f021a00fc03f8041005a211c21b815f12dd00b60a4807f05ca059439a8651039243f4052808704e2026412982f902be00b414b403f81b201947db80aa807304ac003402f8256001c0088039005e00fc0d6858500720f8c335812d02de1cf44c48011025623dc0ea8155015202ac4af806301ae44da031c3330f2a1ccc06c80cd077e0b9418b403f8e7a262409682aa80733edc008c12b00220f8c33e812f000e1f4c01c80110e7a04bc09683e30cfa04ac0aa803f04d20dcc0e5808e807f0044097812d02de0f8c33583330f261c540668165046a02aa01cc0110e7a1ac401c84ad0822260a008c12f0256055427e812d11ee04ac03180b1007e40040338393014e0b0c01e811903f600dc15580bb200a0dbc103866b0df635b411c8010817707ec05d86fb041a17cc6e18d6b01a2367a05dd0fd23160dd42ae85a5162102c6865836b087a05540e581fa807f13f401f841100cf11f42bc85da807f018c01f812b11ee04b427e82a1053604342088983209611f4256843d0d1202ec8c583750aba019c36882f9048e384468580b1029902ee01e83710cce019c00b90fd0dfe1b22033c6fb041a3a9405540638176061c21f806713060e4c07588a520be018a05dc4fd2002029c16682c305a644a40618ef506f637dc060827b0aa6083405d80aa818740144be85a506f1018e452906f0b4a0dea00bc5e10a6d004601b83b301860754198878f1dc200440cd81c3032e051c00b86a90dae128c03141418256055209fc139074e355209dc0030d86437c68b413981e6041c1de83a51a81041e1e083bf0cb903ce1d5918d07860eb474940f18d8a1cd2077c3811f963d8c1e940e182660012060d08906ee3bd456340bd8266246a058cb41016239441e18e5281630eb41d78e64813302644c7812f02e102660b880990182241c05e89d90d621bb437486e5016227244ea89d706060f9c39a8331139a273c3c78ee512fa27446b286131385037e3399132817b05c409a8761139102c60b886ed0dca38fc4e4409982e202f44ea809913920c0c05881f102e102c64eb83e7016103060998170817b05c405e88d302e213c404c89c90606273c28b84db0e6a275a05ec17113a202f40998906817b13b404c89c9060602f44ec87eb20ad02f604c89c90c0621544e140b19792273204cc13502e1025607b8347046207d2045c3c5103d01d626c866f178501c626c902880d323fc51e405b939a170451d4001833e07cc16d82c9000216c40fb819c8043046c25d84c1023a008c02d8478802f04fc09c880b027500460e4817101ee041c0b74007806e0552002c131000a1804002823f000e03cc14d81530df6005a002c007002200140a982a7054a1c040a780210bf243740ae8f9680430a9414d82a7000a001c0a98701030a184c00bc0170d1e39da002c02b0536089411b81850256054c11d8701000e001403480211f2e057407382f520f9008601083d107a60e3419e81e5034900862d180e31d6a3b146fa8d63077e08540dc400782a604c40038237047e039489487010156168c0718eb51d8a0efc6b1400789f201c4003802107260e54300841101d2050421f90b9157611ec131868c804313e48058479087e10f403a815f0395001e0388131000a001c31181f901c20254805839500420502003d16102a6001c31a86010df5001e0038211005d001e27c806901d2001c80b90b9004601048c58411209501c6002815300e2022c055809900d203a4805809507260e540118021042200942a7859a8133054c002807101c207e400390b900ea01042ac8da281170e2489483d101c2042c0fc407180e2022c03380752251022e00282c7015600940d585a280e3055c01f8fb70b4600be01280aa804310fc85c80f1058a07da003c2c5201100160108005000e04c407980ef02a61c0416f80b0804300140388011826203ca002c099054e001400883ff043217941e98fcb0b3900460348099000e03a40028021026202f406082f511ca04ac0a9836506c6228c011802f05363f8425684410e4e174c008860d064d00be13d866108823f82002c12b0132001c07480c1026205bc00282a702a603bc01780df007e0dbc14d808b0b46061468540df826201a404c80e9017a030447288a30046037c0fc825b2111037e0958df7200e097c06f8327002100be0348099000e03a405e83d507fa12b40ad802e800f001c072821a811705d439a8150800f089401582f5047608fc04c81530af6001c0bc81fd05aa0b3c0df861504f61c04045417980d200ac04c80070e4e12b41ff90070a6a00fc1c6802f9fc2008a003c40d0af6089411b8bf7047608fc01581530b6217940f481dd077640bc10f8179000e00bc0d181c0843f04ac112800500560bd411f823702a6087c0ba8007116a0ce4632421f846e2bd4269814f02ca001c017421b8476) (ReplayFast.packedGroup 6 0x3e459981bd002200a203dc0a70c2e032c0aa807b03f5032e053816f02a604ac0e48c81036901ee053816f00521cf405483330f1e1dd403d80f706023f6a03dc0cb0053029c09b400780f6029c0e48153026e23dc13e807b005a185c05381c902a605540fd816f000e0334199878f04aa0bfc17381c701ee09340d98113036a20240768e0d022a045c61f82ab183e0bfc199878f04aa2e7c3bf87750f220a1439e80a903da2d7c7d1864f0c9200a404440ed814e05bc06683330f22095417f827d02ce1ab4621817305562e8c611828503da2d7c328851f005203b439f411382262ee4250846280f7029c0b78141036a01ec0aa802705fe0b9c0e387110e6a1e3c3c881651dca3bac60a87e7037a05640524141828201ee01b80cd014e05bc326807a82b30b7c0ac856a8333163430f4159a38231d20a2c63922f504f60548fb0826329945b3410d82b211b423584671bd103be062814500c9039e1c9810c81cb11ac69640e38542168a070c1cd17910346068819b02a2347a068cd2300aa392a067cf4b0355025687a87230f8206e202bc56f00ad01ce0758448809b1cf4281811909be1abc205403b834200ea015c5c3005501163228016805704b401d402782a607240158143046603dc0158143048a009c0b783010e6900ae02281310402185c01582a702990116095802709a6038404a804503a204ac0cc85c103622bd430981ea808b038401384d3008a0c0c7a28098808b02540b74027804e0a9c015403b82ba1882013c1650256009c11982450056038414d8617005a03dc01d816f103a1e3c04c81c5036a06cc14180d0804f00ac0a980e1019e04ac0ea80950e02053c14d80e701ca009c07785a301c6078475a402783c605bc0ec85ef1c7e0ccc0eb8cf31b3a37046e98d671d963aec6fc878f027a009c03980450336013438f851c83c3358c0ce81931d163a845ce845f116903be1b080ee83ab0804098814c839f057475341cd8aa61cc20e5c647205602da0e1c15d1235070617c88bf17fd06fe1c4861083730e6c0e641ab87360e1202ac3b900a9069620d80548347124402a41a1884e01520cec3b500a9066e1df8054832f122c02a4195875a01520c9c3a900a906161d3805482f30e9402a4175874601520b8c39f00a905b61ce805482d70f0c02a4161878201520afc3bd00a905762c58054816b13fc05a4035865200d20adc26322d1042e311810a822308e4088406780ce3ef20abc0ff062505461d88054829b0924070824e829701840aa414983ce11a42338de4828f37740f3846b1ca905162208216817b02f40a1413f9b56349c06a8e5a80af015c3d74025804a0f4c02a413980aa168c012412d88320152093c2170405001e0a9800680cf019c26d8006803f007c48b410d8bae051407f8b78810f0f4404380548177033405d816e820f10dc70a40fb87aa1abc0ff85e705f21c9c814809b08ae0302079c0fb1daa03cc76e40fb81f61a5c34e8ece81f73b5c34c8ec481e71a6c76640eb895a12d2055c4f10cd9025e04b819480ab02ac02a8a2f01e602ac09a8a150fd602ac097899909de04d450a80eb212619cc14d8a0481d702ac02a8a2f09b603ac3c38a2c81d702ac09a8a1513e604bc4cc8055145e03ac5028b8501e712c451840eb854202ac099861700aa28bc4d985a30b1a03ac51886e50c2603ec1258e6e81d702ac09a8a15025e266441c89f280ab015450a81350155015607580f31462041c17f8303140a01544cc4107821a041c4f0410d81e628c40758603145a0f9c39a8a250cc6289a083c0eb020e244435b8eff01560c047ae87350f22289c775810d13322ee424a8ffd0c8e40aa086c0eb06021cd451384370156135c08c80f3146218042968a2d07ce2892079c0ab112603ca075ca290156041c07580f2820f04cc05540f3825e2662075c30305d22444007833113c21e3c86782d0814f0d1405340c3818a2312053c0c300c2030c05380d18c0203e2053c6d3053e04b405340c382620552053c037036a071407c80cd018607845c2825512ea3b6c0b7882f015a1e0c07b809505120c543c5816b05d640d404c40638dde101202fc1c502da03da01dc2e905de064a016c1c9014e050c01680d100be018c378823d007606140e2814f18c203da06cc0cd05ca05ba031c02d014e00dc155405f806e033c02f814f01d603640518063013222bc6748161163903ae04c803700be018c06780a30de20bcc861814f115e033202fc341006e026402f80a481b3066c02f81a081a3050c05381c9005a00dc41d82aa8187071433980f8805b00b405380cf055204da031c0cf00c500b605380cf028604b400880dd0c0200dc01680cd01772ccc07c40a7814e0722058c7eb12e9029e0a9815480c700bc0318196811f004409b408781e604e4083813f1a7d01f63288a4480cf136c0a9406589b20f5403e405f819a017c0a7814b00ca445c04781c880cb05bc0a7814b05d61db43b580650efa1e440b28067014e09ba033c14f02960f7c0e380cf0146021c033405f82de053c0a582eb00be0724047876d0ed61df43c880b080cb1dac3c8876d0efa05bc0a7814b05d60194058c271014f0adc4934065819e0f7c0e380a3010e033c0a7814b038e19340e484df108e35d46bc825100ca1c946be408f819e05bc0a7814b05d60f7c0e380a3010e))) (q (q (ReplayFast.packedGroup 6 0x45840d98155008204cc0a1854f04fe0a841c4847d0db6176a020c155020e04dc0a186c10d8e05bc02081b301060cdc45f408381ea04bc08381b1036a055409b81430d8e1b040b78041010645820dac155026e050c36386c102de01042ac81b50b4e17b20dac55906fa00240aa813702861b1c0b890c103763e0c0c141b3871e44aa0d8c10702aa04dc0a186c70d8205bc7db8041826e0104012810b8112033442c410782aa1e140858089010200948c58151020d042e08591608157009c128400581560012038c071000901ce039800481c3038400241ada02600120d5d021000903be0778004834f16f400241a5a01a001204fc09f000903ae075800480c7018c002403f807e0012032c065000901d603a80048117022c00241998a5e00120c8c81f000905d61e6800482e7234c0024171896200120b7d02b000905a6415800482cf2f240024165978600120acc7db00090556278800482a713cc002415189ae00120a7c6e90009052e372800482931bd40024135826a00120a3c6f3000904be09780048287145c00241418a2a001209cc513000904de26d80048267136400240c981921e12098c18d022904b60cd8ec0825700141ea84f309b20db416e41219a5239740cd8e66823b110411640d19bde373c0688ebc8233001426c85e11119011605380451225045e39d80048113168c044859a822b00945ce8d0a822706bc6ea808681fb205c0048ff881f336b406a8e5e81ef3e141c6859881572f0c7e48f528097012c05580b7026a1be2071c29f0df102de0df8028815700a40df86f7009703d4014814b01d6432a022c12d014e246a014c04b000a04d407a84f9008a2f2428b80ab09b60a6c01480f91faa37dc150829501fa22d405b4045800a13e428a8019008a11240238081080e131a046c05f011a36cc0b58eb2811b066c06a8dbc80bf35646af815f1a9d011602380050a2a0234025813501ea0a6c150843d004a45ec01e8df7010e104402286ef0c56189467f81f912b20264600805e808b021c208843d004a45ec01e8473001201142fb8dd919fe070c0804045882200f42398393087a011437c8613045a05341b88cff1226246c0968f9a808b37dc0e08041008a1b42046c00501ee03ac04683950183011c043408d8536001407b80eb009604d407a808d0dde038c1508139018242241bb82f900ea094408081c30213077c081c16b02be348a080cd271cb6066c732408d81ee0014075804b011a038c8d68006811b012c07b84ad097e12f421f8023000a03ac26081011102024c03c8169011a03d4002813505f60a840d381cb1a1618ac128408d826a0bec2f982a1034e06444d883330f223bac04689ac8203012c1bb802481ef0d2c08080f7023a046c0114101800a13e4025813501ea2f2428b837701f103f676a8ecd02be3afa07cc029004903de00284f908f611241a58515003211d41ee8abb0045001e31980068097001414d91430d12135c841843709f240ac809804b0b0e0a8483d808081eb04cc00240459eca0112076c19b02f2054469840d98dde0012068c031000503362d180891e29020604080cd196a05ac5d740cd8336057c5db408181022eca033c01700cd032e17f8734817b12a404485a2808f011c0448730817705240a340a78342069451c40a58e8e2912048c0911cfa34cc0ca8e788123024402a81751d21024669e81711a9102260d680890aa6165c0688e58811302242ca8597012228e40d280bc8123153c2a98595011201c40a1408f82a206746ab4089800a165c09681a10266244c2a9854f00e102160b080371c223b02041c1ad0b6d02066588161198901f66ab81931d39009e099802680f7375c684818f1bb5018603e89fe80bf3adc768815f1d8d01367028108806f06740cd8e86806b0b9c04c402d9d8a0584757402980523844008402989ae023a008c0111d123abc0ce8d5a80230044741819b1a7500460a880551aa5001e0688e4d1cb2067469240058022001c0028098802300a40538155006e00b40da8011017606f2016c0a7204500a60148035005a0a840e240358232055401b80cd000e0264053816f0c02050c02f8035009a06842f2836311ee0f5405a80f71c5e059418091090391017e3008143014e05bc0aa814f06661e5438b80a508420662026c6010286055401b80cd014e05bc2818119000e026401a81a111ee0f5405a80f702ca0c0488481c903fe138476c40358c02050c053816f029e0ccc3ca8717033100b6016861301ed00b6053816f06661e3c3ba804d005a00d40a7404d82aa02a4056873d036900b60c680a702de055401b80cd06661e5438b878f1dca095417f827d01b2001c0b3804d036a1d0c42a8113024206f424a81b7020603f42b2802d0c2e018402f81650ca2024431b80f50e061d447c587ed0a8e186a02fc4ff04d5013627f80a702de055401b80cd05fe09f408c804d0c2e00b488481310b020592026c0a702de055401b80cd066600440de87950e2e1ccc3c8878f0efe1dd412a82ff000e02640a180611f461c0433a9079010604040b281d3014a013421087690b1202142188081011219243ec4035840209f402f820a800f00d406680070536071201ac03500f618040a14035814e05bc13380cb006a054c0e480f9060a0b9c19788eb0f2202947758bbf0cc60592065c0a702de) (ReplayFast.packedGroup 6 0x17fc23e839302ce352401380410349009e01380011bee13dc0018d4f0062340a013cbb1175e019421e83d5000204cc20083fd1086009c01c8df71a06000c0188f651a9d005607a8015123d003607a8921127624cc078893880130034004836f0a5502ce755816b1a9d01de01e8076813b03640e38a59013a03d42108a3d1782010403a409d825e036452c81471446269c42287950e2e45842c2861e811f04cc08e852c805b15bc0674011829e0044047802d013a3ad40cd8d62813b05ac0af8d52805b053c008808f005a356a047c08f02aa05d40a181331c21023e0b380fc810704d406e405780ae3d5202ec709011e35bc06a8cfa80ab0d1c0554027826600cc2e983d6802f0ba45084001831a017404e904d000200241c6802700aa03d400b807a80ab15641dd4017813a059c02e8001072e02241c68395031a413400b81330e4e44b410981770256409a013c1530a4a0dec009c081118d00060c6815300ba02740b383d50266004c1c5836306ca001c0008027068e053412880550a6216640ab8f8511f6030a02ac60b0065000604e818d00ba413400983630716059c044800100ca01542208033002e0d1400383651a1604c455181ff0c0e1be202ac05d013a06348268013002e0d9401180550126045202ac001013a059c02e818d209a004c1c5808900ca0d841c48365004642a400b834500aa1ca409887f70ec6342c82e829b010602cc46680d71a4a039468240b39cb2090c73040838106032202ac0b900a901ee07481008027017409980130e4e01047b4401382a602740c6805d000e081400c8017007a01ec68580131bee024c09c802280f7027401e805d02ce00640c68007040a020403288bd01ea04d400b912d04a2343c09d809302be008c03d8bd30e510276012818d02da01760c68091010e001c53e401782a604cc0c680f300ba03e400080170285000608d819f0686000200bc18d01e6160c081808901ea005a044c0ff06c6006200bc18d01e62fdc302818d01e62fdc309845f051a0c6c00b81bb021e038a00bc18d01e602241c4872917ee160c0b6810306ca0d84032813302a60424309845f01f20f5414d80e3002e110c0628f85045e02cc0ef869d027d005e099801b02b6027400b8726811306340798bf708be00a4044410982a604cc1a2814282070634079816d004903e616080f387ee0642048c3cb012103ae0058a8481d3040c69281611cb1022640c821d032101ee687807b08d63584721818f1c4d01b62ba808880c30184326825880c715c40448f970aa63eda003c60100da04bc09a800700c6265c51186711db602b430289de80db069c00380e90fd601b2074cac901d2001c031800f0c0a27ba074c007025e2b5c76f89a6800f001c073c13501a703d406e406381ea069c48e803705d23b7c23f4037826a243a009d1d71739001e0aa8063000e00dc099801900a2004c069803d07e6024c070d1ad0e8a021c1ca802281a700dc02081648027001c031803700a204cc02080290e4e37dc0aa816901ea3f5c01e8013235a18140c5862b12d6342c0808109120900de3008063000e01441ba859f0fa2384401485a501e6052401b867b02220aaa01bc00700c601443e88e1100520dd42d280f301b2462c01b859f01ea021c069862b01d5034e48980990b8e2472003c063002205040318117000e0092031d0cb00c64582064c99d125a039c49240b381f234aa047c70901a6035c68040858032019203ec1770eb5015601380e8807f131425991ad2386384201bc037007e064c0ca8ea8806f00dc01f8e95033601f201fc0371a8635340bc807c806f00dc1ac808f019201546a640378302048401b807101c204b201bc181006e336464b8553067d00de090803f006e3a0201fc121030202cc2038151007e3844758819b0109054607e812d825a3ac2090c1811a7235742a980e106ea0de40a88009102e05543d481430c6604820c0c1811aae057c6a6418182c205ac754417782ca019401e837b0a4a148431e844282db15d40b383d50a9241340d24035806a45ba0a7c14f02da351c0bc8d5282db066c0ca8e98829f3abc6ad81931d3d04e608d843b20b10326743808f1d510126060804110320124360814f0272050400c8081004a0b1c8c5821108aa3854204863101d233fc0d78d0b12090126312814f02820094163918b1e3e11740b78009117a20641cc80c902ee011439481c70276000c06881971d5637ac71c80491a9103460688eac829f15d4316808881db11ac3944091812203b4048814f1a6a05b469f414f8122064c0ce8e7a820f11844c140978df21b7c04b40eb882233fa039c155053603ac2908553079601cc2ed814f011103ae075847d0ae60a9c2ce40eb81d6053c03940eb8536055407585730bb503ae0aa847700c7189c075405180a205bc21b898302ea01ac0a7806302aa40142bf915305363f52035c437219610dc0d6816f02a203344c18081076e01ac8a14083921e24740418914819b055404480cd0ad1039e065892281070c0c39a4051886e06b2020c0410c464584020802901060204043802500c605540738151228610dc0b7805112c615fc32c818108ad039e0128081010e05548c58e1307e2039a041c6230083020c085808300320554020802501020fe4317843d020e005c002c5d30009041e1c980868107)) (q (ReplayFast.packedGroup 6 0x34c3c8817102523bac5088eb91411005e0b88016802b04d401c801501a613b40138089006d009e09a801501a600e43098125004d005600a803f009a00a4309803c807f005409a80390606184c013802389de037a00ac13500720c0c01b806d002a013483f90e10666009c24a879102e23bac011879f210e00fc323816e802b00a40218015007b1d5c013403186c244941c086bd0c8e16c47c9401985f20262001c16700320f54000813300a200140498035010200a40208025010e01940b280751bee0e4c23a843d09ee019c001808b00aa00f402f86511432011c5c280588007000c06880310d2e02ca018cdcd1bda3acc0188ea680ab066c02a81611b7501160698671212e02a4042805d008a0a84347407180e2233c0124091812236d204ec00b06ee024c01240838116073a039c0b506c201ca019c2e90105002601980088137054c2da4097813a0022003c0070199025600380bc8127001c085408d811a0022048c007014e002201dc03b0011023e0a980fa80d303d4034408b83420022017c02f001101d607a8074801f003c004408990aa002202ec05d001101260038048801703d4005408591b60022041c80d001101f6828800880f7359400440799002002203bc00703dd01c60038fcc80db02b4004406b8842002202cc0071705015e07a80a280ab0354004404d800e283a023c007167900fe0038a42807b001c4fe4039800e287a01bc00713d500d600386f8804f001c52c4023800e295a00fc0071345007619480391b05006e0038a5907ce296a004c13501ea0024487400d8b62003200ac14b1bf900260978008801b191c0cc400981ea005448184ef0012242c172916e801303d448180090536003200ac0f50012247a009c00701ea060c1c4806b01d5002600380f512360024489890306060f9c0b8891c801b03d448f80150161002607a801f006e0ca41ef800102ce004c002803500e205941b18365001a024c00d804700460e340c8801d018a1b6c04a855b0011006e023815307aa1d8c0c3820e801b04bc07a8153000e007c01a8c75007e00dc099832900260014038816502e2059c1ea80010d6201d401384151782006c03c86130dbe0f1c026824d001a015c170809704ee044a01ac12f007a00dc00f80130b6205c402a80f5123a03d44ac80350d72209c38d80f5120629c44854055806e0ca400f8013000a0e240b8803500020a6c07a89170652032427682a7179622ea01ec0f5003e00dc1948013000a059c36d801d00020f7c02080950013043448b4005807a001c00280bd010d0016003817100da00940408211211200fc004843d0726001201ec0f5000e1ac40388165230200f40408087007e01f4309843f072a01dc462824d00f5004e003801f07aa004c61c857d01060162009c15302ce007c02a80850e62004c1164083817a0202039c4c1035901660a988c70459015607a801f02e200dc866891700aa04bc01a8059027a001c0a987a707aa1054303822d071a06a42cc88c680ab0d84041401f803e01cc02a808586da020e2ab838080e7001c07a8167003e00dc19486f9225e198c117891680ab001c00f80370652059c37c86c1013e001c01b832902ce1be42f3809905ce1b0400f84390876049c1c0836f018a0152031c16718720d843ae403581ea1b7200fc12f00c6007c01a815307aa04cc020807102ca026c04980590eae0064070403581ea00dc01a84ef1205018e07a891e803f03d448f812f003e016607a8902803f00dc18290cf0f1e249c04c8063006e433c3c7805901ea07fc2f3807102ca157401e84f700e602a40628edb017e007a039c15307aa04cc20a80f7042d018e00380f5006e0c14867878f124e245c794800100c602640ff85e700e215740f78667054e0a6c498403781ea00da031c0f50ffa13ac36c88350e36016607a87b080af054c07a816900861ca41ef8001122a001c07a8329049a121472c80951a49015600380f5025e0104394808b01523ec476f892e809b054c16c88888097047c026404987b606aa004c3650011011e08d808e808b001c02a4043800e012a01fc1330a5900e600380aa8067056415389b1000e287c21085bf0d6e413c2c687ff10023b9407a84210b7e0f7c17682e913e200cc06d889680670fec30b8011021605740248eb0805b057407a8007008a3a9c0cb80510105009e07a8fa6803b021c07a801d005a0f540a9841502ce0244394862706ca009c08d8033018a0282013c0f5003a00b40b386270ae20244044836506c61ca41ea8153082a04cc03280ef004e04bc31f84431f0a190c0f781710dbe00fc01c816500ea076c05d4039826a02a4445803905c20b8c17a80c71f62261201fcd591ad2119c6a2403983ba02ea019c35d175500b60608166803b007401690cb006606245d585b1030a01c401f8bb68067432c042402d88ca0f540a98415000200cc021805902ce11f404380910db615e431380470bb609f409a86f9005a07fc0398144805b03d48a58d15005a3482019c43f087a0f540a984150266021c04885710aa601dc01985a708010076683801d0072354407a816701da352201ccbb1175e019400e8027a032059a00ecbb1175e01941ea80010266054c2328745004e11cc20a8d3d010e02440b386270aa6041c031801d04fa059402b807702fe345a013c3d51a0e) (q (ReplayFast.packedGroup 5 0xc09a89970006007c00489a50066000c4cd8001131a002456b89a5003e001c002899d01960a844ca4005800a01cc3d38361013201fc1c080310c8e209c6128804801305c4003c1350012001c0698f430009001e0048671000d00260018135132e0ccc0018009060a269a004c0030f1e3b8436a89a6800f000c4d34005812a000c097800500a2001a002c003025e26740d18004800f039c0cb80058106007a001c01500060014309813500a20104004875707120fec8b08fb71446291c5008585060629c432880070f2604dc38a81170d3e025c335801902f62f3c04d81988013014409a815d011600a40088093006a3a9c09181a3061228640118a46800b005400180050c2604d40b3800101a6002c01a80090542006a004c0d314463ca40b14005826a005400180d3001201ac0028485001e004c09b8117002e288c3388f29056a280c3ff880f003a0be40be800d1361007602b8044802f034c035801b002e015c01782a10039006e18184ed015e048c082828b055e012a00bc2f909da0a6c00b8a0114e20b9487088bb0f2a1e4c054846b0e2e1c5429389c1001b406c006904e802f0ad47fd4013806a05cc0528a18801f184c0014009800604d40698613142e28f47948b33140e0a6c4fa4005826a005400180d31d5e0014753858d0c26002c00482211cb1002e01a89c113623ca45998123053626b2004c057008a01a46c940058b0a005400181350c26001430f9103100d00162998a228007000c03e81350ec2277a001c135000a288c02789ef000e04dc0048167001601ec069800f012605740458003196a023a007c04100c6046404b83fb0032066403b8666801701b41584009823e04d400289ef1446002400980d309da0222004c005026a013c4f7811f000e01b40ae800900f6034c0498091013a002c01088c0801304d48688a22800f288c01a801b02ce28f2002c135000e0014069800902ba022c0cb80951d4d002609a800713be0014069807b0e923bac0b88a21001e285c004915d13e1003e09a81711442277c03d87491dd600044d8800f143201cc61c80710f4d003e46f8bbf14060a644f840058a7604d40b88a2102ba001450b800900de01e2003c135023e003c00b83330f1e1e547728717182a034c0b88027005600140128437000e00b2012c093004a19ec2cf87d1013a01840464005826a198c002402b823e0e24028804900162a140298166804f04d408f8027071245847db8051008201242a9807500160df2013c099005600ec001805a801f05c400782e505d20a6c4ff400f826a02dc0698303001e27b41f389e300020a844d54017826a277400b800f103a) (ReplayFast.packedGroup 0 0x25e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31668 : (runProg 6 (evenMask 217) (s31668,get4 s31668 0) p31668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h92 h103 h104 h108 h119 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s31668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,(R (R Z5126 u14 14) u78 78),Z1148,Z1148⟩,⟨(R Z1974 u104 104),Z6152,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u119 (R u103 Z2821 103) 119),Z7498,(R u119 (R u103 Z2821 103) 119),(R u119 (R u103 Z2821 103) 119)⟩⟩,⟨⟨Z251,(R (R Z4175 u14 14) u78 78),Z251,Z251⟩,⟨Z1375,Z5267,Z1375,Z1375⟩,⟨(R Z2241 u75 75),(R (R Z6490 u24 24) u64 64),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3041,(R Z7743 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z528,Z4719,Z528,Z528⟩,⟨(R u29 Z1555 29),Z5531,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6746 u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3316 u124 124)⟩,⟨⟨Z979,Z4875,Z979,Z979⟩,⟨(R Z1787 u39 39),Z5845,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6970 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1228,(R (R Z5146 u14 14) u78 78),Z1228,Z1228⟩,⟨Z2046,(R (R Z6246 u24 24) u75 75),Z2046,Z2046⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7550 u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z296,Z4272,Z296,Z296⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5322,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u45 Z2304 45),(R Z6568 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7786 u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4768,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),Z5601,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R (R Z6820 u24 24) u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3352⟩,⟨⟨(R u92 Z1020 92),(R (R Z5068 u14 14) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1821,(R (R Z5982 u24 24) u68 68),Z1821,Z1821⟩,⟨(R Z2678 u124 124),(R (R Z7060 u75 75) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4006,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1244,(R (R Z5173 u14 14) u78 78),Z1244,Z1244⟩,⟨(R u109 Z2128 109),(R Z6402 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z7620,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4378,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1483 29),Z5383,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,(R Z7818 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4800,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 (R u80 Z1649 80) 92),Z5701,(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R u49 Z2525 49),(R Z6850 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3422⟩,⟨⟨(R u93 Z1082 93),(R (R Z5087 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R Z6020 u68 68),Z1837,Z1837⟩,⟨Z2749,(R Z7166 u64 64),Z2749,Z2749⟩,Z3691⟩⟩,⟨⟨⟨Z147,(R (R Z4147 u14 14) u78 78),Z147,Z147⟩,⟨(R u93 Z1293 93),Z5198,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2187 u74 74),(R Z6454 u24 24),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z2993 u124 124),(R (R Z7665 u24 24) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z381 80),Z4550,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1499 93),Z5441,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z6668,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3260⟩,⟨⟨Z930,Z4839,Z930,Z930⟩,⟨Z1749,Z5748,Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R Z6872 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3503⟩,⟨⟨Z1128,(R (R Z5105 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1936,Z6080,Z1936,Z1936⟩,⟨Z2777,(R (R (R Z7336 u24 24) u75 75) u108 108),Z2777,Z2777⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1170 u24 24) u55 55),(R (R Z5131 u14 14) u78 78),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨(R u103 Z2016 103),(R (R Z6186 u24 24) u74 74),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u119 Z2828 119),(R Z7509 u24 24),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z266,(R (R Z4187 u14 14) u78 78),Z266,Z266⟩,⟨(R Z1382 u28 28),Z5292,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u60 Z2248 60),(R Z6538 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3045,(R (R Z7753 u64 64) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4754 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1565 29),Z5536,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2457 u16 16),(R (R Z6773 u68 68) u75 75),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3320⟩,⟨⟨Z986,Z4899,Z986,Z986⟩,⟨(R u103 Z1796 103),Z5864,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2639 60),(R Z6979 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1232,(R (R Z5151 u14 14) u78 78),Z1232,Z1232⟩,⟨Z2050,(R Z6274 u75 75),Z2050,Z2050⟩,⟨(R u119 Z2873 119),(R Z7556 u64 64),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z300,Z4280,Z300,Z300⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5342,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u45 Z2312 45),Z6580,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7798 u104 104) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z776 u75 75),Z4775,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1606,Z5620,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R (R Z6824 u24 24) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3359⟩,⟨⟨Z1028,(R (R Z5073 u14 14) u78 78),Z1028,Z1028⟩,⟨Z1825,(R Z5992 u68 68),Z1825,Z1825⟩,⟨(R u113 Z2713 113),(R (R Z7111 u24 24) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4123 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1249,(R (R Z5178 u14 14) u78 78),Z1249,Z1249⟩,⟨Z2150,Z6412,Z2150,Z2150⟩,⟨(R u60 Z2950 60),(R Z7626 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4450,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1487 93),Z5388,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R Z6634 u108 108),Z2329,Z2329⟩,⟨Z3205,(R Z7825 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z883,Z4811,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5716,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R (R (R Z6856 u68 68) u104 104) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3462⟩,⟨⟨Z1102,(R (R Z5091 u14 14) u78 78),Z1102,Z1102⟩,⟨(R (R Z1865 u104 104) u108 108),Z6030,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2757,(R (R Z7235 u24 24) u74 74),Z2757,Z2757⟩,Z3716⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4155 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1315,Z5213,Z1315,Z1315⟩,⟨Z2198,(R (R Z6462 u24 24) u104 104),Z2198,Z2198⟩,⟨(R Z2998 u124 124),(R (R Z7670 u24 24) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z4566,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨(R u29 Z1504 29),Z5468,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z6681,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3298⟩,⟨⟨Z934,Z4849,Z934,Z934⟩,⟨Z1753,Z5759,Z1753,Z1753⟩,⟨(R u49 Z2579 49),(R Z6881 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3527⟩,⟨⟨Z1134,(R (R Z5110 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1945,Z6094,Z1945,Z1945⟩,⟨Z2781,(R (R Z7362 u75 75) u104 104),Z2781,Z2781⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1175,(R (R Z5136 u14 14) u78 78),Z1175,Z1175⟩,⟨(R u119 (R u103 Z2022 103) 119),(R (R Z6206 u74 74) u108 108),(R u119 (R u103 Z2022 103) 119),(R u119 (R u103 Z2022 103) 119)⟩,⟨(R u119 (R u103 Z2832 103) 119),(R Z7531 u104 104),(R u119 (R u103 Z2832 103) 119),(R u119 (R u103 Z2832 103) 119)⟩⟩,⟨⟨Z277,Z4216,Z277,Z277⟩,⟨(R u92 Z1391 92),Z5302,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u60 Z2256 60),Z6546,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3049 u124 124),(R (R Z7769 u104 104) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z618,(R (R Z4758 u14 14) u78 78),Z618,Z618⟩,⟨(R u29 Z1569 29),Z5542,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6803 u68 68),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3328⟩,⟨⟨Z993,(R (R Z5059 u14 14) u78 78),Z993,Z993⟩,⟨Z1800,(R Z5956 u68 68),Z1800,Z1800⟩,⟨Z2651,(R Z7000 u64 64),Z2651,Z2651⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1236,(R (R Z5156 u14 14) u78 78),Z1236,Z1236⟩,⟨Z2083,(R Z6354 u24 24),Z2083,Z2083⟩,⟨Z2881,(R (R Z7571 u24 24) u108 108),Z2881,Z2881⟩⟩,⟨⟨Z317,Z4308,Z317,Z317⟩,⟨(R u29 Z1470 29),Z5368,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),(R (R Z6602 u104 104) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7803 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4787,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5653,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6839 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3385⟩,⟨⟨Z1042,(R (R Z5077 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1829,(R (R Z6000 u68 68) u104 104),Z1829,Z1829⟩,⟨Z2734,(R Z7136 u64 64),Z2734,Z2734⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4134 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1253,(R (R Z5183 u14 14) u78 78),Z1253,Z1253⟩,⟨Z2157,(R Z6424 u108 108),Z2157,Z2157⟩,⟨(R u60 Z2962 60),(R (R Z7653 u24 24) u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z354,Z4476,Z354,Z354⟩,⟨(R u93 Z1491 93),Z5401,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),(R Z6648 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,Z7834,Z3209,Z3209⟩⟩,⟨⟨Z907,Z4819,Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5723,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z6861 u68 68) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3488⟩,⟨⟨(R Z1117 u24 24),(R (R Z5096 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6052,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2769,(R Z7285 u74 74),Z2769,Z2769⟩,Z3724⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4165 u14 14) u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1329 u28 28),Z5229,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2212,(R Z6470 u24 24),Z2212,Z2212⟩,⟨(R u60 Z3005 60),(R Z7680 u24 24),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4606,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1528 93),Z5490,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),(R Z6686 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3305⟩,⟨⟨Z953,Z4859,Z953,Z953⟩,⟨Z1757,Z5781,Z1757,Z1757⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z6905 u24 24) u74 74),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3533⟩,⟨⟨Z1139,(R (R Z5116 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1956,(R Z6122 u24 24),Z1956,Z1956⟩,⟨Z2785,(R (R (R Z7376 u64 64) u75 75) u104 104),Z2785,Z2785⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u119 Z1184 119),(R (R Z5141 u14 14) u78 78),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2042,(R Z6226 u74 74),Z2042,Z2042⟩,⟨Z2852,(R Z7543 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z289,Z4250,Z289,Z289⟩,⟨(R u92 Z1441 92),Z5312,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2299 45),Z6558,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3055 60),(R (R Z7775 u64 64) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4763 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),Z5554,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),(R (R Z6811 u68 68) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3337⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z5063 u14 14) u78 78),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1815,(R (R Z5966 u68 68) u75 75),Z1815,Z1815⟩,⟨Z2673,(R (R Z7021 u64 64) u108 108),Z2673,Z2673⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3979 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1240,(R (R Z5161 u14 14) u78 78),Z1240,Z1240⟩,⟨(R u109 Z2115 109),Z6378,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R (R Z7605 u104 104) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4330,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1474 29),Z5377,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R Z6610 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3180 u64 64),(R Z7810 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4792,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1639 92),Z5675,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2521 113),(R Z6843 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3412⟩,⟨⟨(R u29 Z1057 29),(R (R Z5082 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,(R Z6008 u68 68),Z1833,Z1833⟩,⟨Z2743,(R (R Z7151 u64 64) u104 104),Z2743,Z2743⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4142 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),(R (R Z5189 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),Z6432,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2982,(R (R (R Z7660 u24 24) u104 104) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4518,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1495 93),Z5424,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6656,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3235 u55 55) u64 64),Z7846,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z922,Z4831,Z922,Z922⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R (R Z6866 u68 68) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3495⟩,⟨⟨Z1122,(R (R Z5101 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u109 Z1906 109),(R Z6070 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,(R (R Z7324 u75 75) u104 104),Z2773,Z2773⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4170 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1348 92),Z5245,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6482 u24 24),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3015,(R Z7733 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4650,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1535 93),Z5504,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6719 u24 24) u68 68),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R Z3312 u124 124)⟩,⟨⟨Z960,Z4866,Z960,Z960⟩,⟨Z1761,Z5807,Z1761,Z1761⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6952 u108 108),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3540⟩,⟨⟨Z1144,(R (R Z5121 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1969,(R Z6142 u108 108),Z1969,Z1969⟩,⟨(R u119 Z2817 119),(R (R Z7391 u64 64) u75 75),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1160,(R (R Z5127 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1975,Z6158,Z1975,Z1975⟩,⟨(R u119 Z2822 119),(R Z7500 u64 64),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z257,(R (R Z4182 u14 14) u78 78),Z257,Z257⟩,⟨Z1376,Z5272,Z1376,Z1376⟩,⟨Z2243,(R (R Z6491 u24 24) u64 64),Z2243,Z2243⟩,⟨Z3042,(R (R Z7747 u64 64) u104 104),Z3042,Z3042⟩⟩,⟨⟨Z529,(R (R Z4751 u14 14) u78 78),Z529,Z529⟩,⟨(R u29 Z1556 29),Z5532,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),(R (R (R Z6756 u68 68) u74 74) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3317⟩,⟨⟨Z983,Z4883,Z983,Z983⟩,⟨(R Z1788 u39 39),Z5849,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z6974 u24 24) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1229,(R (R Z5147 u14 14) u78 78),Z1229,Z1229⟩,⟨Z2047,(R (R Z6247 u24 24) u75 75),Z2047,Z2047⟩,⟨(R u119 Z2867 119),(R (R Z7551 u64 64) u108 108),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R Z297 u78 78),Z4274,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1450 92),Z5326,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2305 45),(R Z6572 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7789,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4772,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1594 93),Z5606,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z6821 u24 24) u68 68) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3353⟩,⟨⟨Z1022,(R (R Z5069 u14 14) u78 78),Z1022,Z1022⟩,⟨Z1822,(R (R Z5983 u24 24) u68 68),Z1822,Z1822⟩,⟨(R Z2679 u124 124),(R Z7087 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3637⟩⟩,⟨⟨⟨Z88,Z4011,Z88,Z88⟩,⟨Z1246,(R (R Z5174 u14 14) u78 78),Z1246,Z1246⟩,⟨Z2133,(R Z6403 u24 24),Z2133,Z2133⟩,⟨(R u113 Z2939 113),Z7621,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4382,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1484 93),Z5384,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3196,(R Z7820 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4803,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1650 92),Z5708,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u49 Z2526 49),(R Z6851 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3427⟩,⟨⟨(R u93 Z1083 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R Z6022 u68 68),Z1838,Z1838⟩,⟨Z2750,(R Z7171 u64 64),Z2750,Z2750⟩,Z3707⟩⟩,⟨⟨⟨Z153,(R (R Z4151 u14 14) u78 78),Z153,Z153⟩,⟨(R u93 Z1299 93),Z5204,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6456 u24 24),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R Z2994 u124 124),(R (R (R Z7666 u24 24) u64 64) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z382,Z4556,Z382,Z382⟩,⟨Z1500,Z5443,Z1500,Z1500⟩,⟨Z2382,(R Z6670 u64 64),Z2382,Z2382⟩,Z3292⟩,⟨⟨Z931,Z4840,Z931,Z931⟩,⟨Z1750,Z5754,Z1750,Z1750⟩,⟨Z2574,(R (R Z6873 u64 64) u68 68),Z2574,Z2574⟩,Z3505⟩,⟨⟨Z1131,(R (R Z5106 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1937,Z6082,Z1937,Z1937⟩,⟨Z2778,(R (R Z7340 u24 24) u75 75),Z2778,Z2778⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1171 u24 24) u55 55),(R (R Z5132 u14 14) u78 78),(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨(R u119 (R u103 Z2019 103) 119),(R (R Z6187 u24 24) u74 74),(R u119 (R u103 Z2019 103) 119),(R u119 (R u103 Z2019 103) 119)⟩,⟨(R u119 (R u103 Z2829 103) 119),(R (R Z7511 u24 24) u64 64),(R u119 (R u103 Z2829 103) 119),(R u119 (R u103 Z2829 103) 119)⟩⟩,⟨⟨(R Z269 u14 14),Z4190,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1383 u28 28),Z5293,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u60 Z2250 60),(R Z6540 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3046 u124 124),(R Z7758 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4755 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1566 29),Z5537,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6794 u24 24) u68 68),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3321⟩,⟨⟨Z988,Z4903,Z988,Z988⟩,⟨(R u103 Z1797 103),Z5868,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u60 Z2645 60),(R Z6980 u24 24),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1233,(R (R Z5152 u14 14) u78 78),Z1233,Z1233⟩,⟨(R Z2052 u39 39),(R Z6286 u75 75),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u119 Z2875 119),Z7559,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨Z305,Z4288,Z305,Z305⟩,⟨(R (R u92 Z1461 92) u124 124),Z5345,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u109 Z2313 109),Z6582,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7800 u104 104) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4777,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5633,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2512 113),(R (R Z6826 u24 24) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3373⟩,⟨⟨(R u92 Z1030 92),(R (R Z5074 u14 14) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1826,(R Z5994 u68 68),Z1826,Z1826⟩,⟨(R u113 Z2714 113),(R Z7112 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4126 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1250,(R (R Z5179 u14 14) u78 78),Z1250,Z1250⟩,⟨Z2151,Z6416,Z2151,Z2151⟩,⟨(R u60 Z2958 60),(R (R Z7644 u24 24) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u103 Z346 103),Z4455,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1488 93),Z5389,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),(R Z6642 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3206,(R (R Z7826 u64 64) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z894,Z4812,Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5718,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z6857 u68 68) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3463⟩,⟨⟨Z1112,(R (R Z5092 u14 14) u78 78),Z1112,Z1112⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z6032,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2762,(R (R (R Z7237 u24 24) u64 64) u74 74),Z2762,Z2762⟩,Z3718⟩⟩,⟨⟨⟨Z164,(R (R Z4156 u14 14) u78 78),Z164,Z164⟩,⟨Z1316,Z5215,Z1316,Z1316⟩,⟨Z2199,(R (R Z6464 u24 24) u104 104),Z2199,Z2199⟩,⟨Z2999,(R (R Z7671 u24 24) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z406,Z4568,Z406,Z406⟩,⟨(R u29 Z1505 29),Z5472,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),Z6682,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3299⟩,⟨⟨Z936,Z4852,Z936,Z936⟩,⟨Z1754,Z5760,Z1754,Z1754⟩,⟨(R u49 Z2589 49),(R (R Z6882 u64 64) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3528⟩,⟨⟨Z1135,(R (R Z5111 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1947,(R Z6102 u74 74),Z1947,Z1947⟩,⟨Z2782,(R (R (R Z7370 u75 75) u104 104) u108 108),Z2782,Z2782⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1180,(R (R Z5137 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u119 (R u103 Z2023 103) 119),(R Z6210 u74 74),(R u119 (R u103 Z2023 103) 119),(R u119 (R u103 Z2023 103) 119)⟩,⟨(R u119 (R u103 Z2833 103) 119),(R (R Z7539 u104 104) u108 108),(R u119 (R u103 Z2833 103) 119),(R u119 (R u103 Z2833 103) 119)⟩⟩,⟨⟨Z283,Z4220,Z283,Z283⟩,⟨(R u92 Z1393 92),Z5303,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u60 Z2259 60),Z6548,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3050 u124 124),(R Z7770 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4759 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1580 93),Z5544,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2471 80),(R (R Z6805 u64 64) u68 68),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3331⟩,⟨⟨Z999,(R (R Z5060 u14 14) u78 78),Z999,Z999⟩,⟨(R u103 Z1808 103),(R Z5958 u68 68),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,(R (R Z7009 u104 104) u108 108),Z2660,Z2660⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1237,(R (R Z5158 u14 14) u78 78),Z1237,Z1237⟩,⟨(R u45 Z2084 45),(R Z6356 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2884,(R Z7572 u24 24),Z2884,Z2884⟩⟩,⟨⟨Z321,Z4310,Z321,Z321⟩,⟨(R u29 Z1471 29),Z5373,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R (R Z6604 u104 104) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7805 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4788,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5654,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6840 u68 68) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3395⟩,⟨⟨(R u29 Z1044 29),(R (R Z5078 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R (R Z6002 u68 68) u108 108),Z1830,Z1830⟩,⟨Z2736,(R (R Z7145 u104 104) u108 108),Z2736,Z2736⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4135 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,(R (R Z5185 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2159,Z6426,Z2159,Z2159⟩,⟨Z2965,(R Z7654 u24 24),Z2965,Z2965⟩⟩,⟨⟨Z357,Z4494,Z357,Z357⟩,⟨(R u93 Z1492 93),Z5408,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2335 45),(R (R Z6651 u64 64) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,Z7835,Z3211,Z3211⟩⟩,⟨⟨Z908,Z4824,Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5732,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3489⟩,⟨⟨(R Z1118 u24 24),(R (R Z5097 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z6054 u24 24),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2770,(R (R Z7286 u64 64) u74 74),Z2770,Z2770⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4166 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1330 u28 28),Z5230,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2229,(R Z6472 u24 24),Z2229,Z2229⟩,⟨(R u60 Z3006 60),(R (R Z7681 u24 24) u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z469,Z4608,Z469,Z469⟩,⟨(R u93 Z1530 93),Z5499,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6687 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3306⟩,⟨⟨Z954,Z4861,Z954,Z954⟩,⟨Z1758,Z5801,Z1758,Z1758⟩,⟨(R u113 Z2603 113),(R (R Z6920 u24 24) u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3534⟩,⟨⟨Z1140,(R (R Z5117 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1957,(R Z6124 u24 24),Z1957,Z1957⟩,⟨Z2786,(R (R (R Z7382 u64 64) u75 75) u108 108),Z2786,Z2786⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u119 Z1190 119),(R (R Z5142 u14 14) u78 78),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2043,(R (R Z6232 u64 64) u74 74),Z2043,Z2043⟩,⟨(R (R (R Z2862 u24 24) u55 55) u64 64),(R Z7544 u104 104),(R (R (R Z2862 u24 24) u55 55) u64 64),(R (R (R Z2862 u24 24) u55 55) u64 64)⟩⟩,⟨⟨Z292,Z4254,Z292,Z292⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5315,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u45 Z2300 45),Z6560,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3060 60),(R Z7776 u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4764 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z5566,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),(R Z6815 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3339⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z5064 u14 14) u78 78),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1818,(R Z5974 u68 68),Z1818,Z1818⟩,⟨(R Z2675 u124 124),Z7029,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3980 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1241,(R (R Z5163 u14 14) u78 78),Z1241,Z1241⟩,⟨(R u109 Z2116 109),Z6382,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R Z7606 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z332,Z4334,Z332,Z332⟩,⟨(R u29 Z1475 29),Z5378,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),(R Z6612 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3181 u64 64),(R (R Z7811 u64 64) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4797,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1640 80),Z5687,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2522,(R (R Z6847 u64 64) u68 68),Z2522,Z2522⟩,Z3413⟩,⟨⟨(R u93 Z1070 93),(R (R Z5083 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R Z6010 u68 68),Z1834,Z1834⟩,⟨Z2746,(R Z7152 u108 108),Z2746,Z2746⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4143 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),(R (R Z5192 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2184 u74 74) u108 108),Z6438,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2989,(R (R Z7661 u24 24) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4526,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1496 93),Z5432,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6662,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u119 Z3242 119),(R Z7848 u64 64),(R u119 Z3242 119),(R u119 Z3242 119)⟩⟩,⟨⟨Z926,Z4836,Z926,Z926⟩,⟨Z1723,Z5743,Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3496⟩,⟨⟨Z1124,(R (R Z5102 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6072 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2774,(R Z7326 u75 75),Z2774,Z2774⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4171 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1358 u74 74),Z5253,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6484 u24 24),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3018,(R Z7734 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z483 u12 12),Z4652,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1552 u78 78),Z5521,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2420 109),(R Z6729 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3313 u124 124)⟩,⟨⟨Z962,Z4867,Z962,Z962⟩,⟨Z1762,Z5809,Z1762,Z1762⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6953,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3564⟩,⟨⟨Z1145,(R (R Z5122 u14 14) u78 78),Z1145,Z1145⟩,⟨(R Z1971 u104 104),Z6146,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u119 Z2818 119),(R Z7489 u24 24),(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1165,(R (R Z5128 u14 14) u78 78),Z1165,Z1165⟩,⟨(R Z1976 u104 104),(R Z6182 u74 74),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u119 (R u103 Z2823 103) 119),(R (R Z7504 u24 24) u104 104),(R u119 (R u103 Z2823 103) 119),(R u119 (R u103 Z2823 103) 119)⟩⟩,⟨⟨Z260,(R (R Z4183 u14 14) u78 78),Z260,Z260⟩,⟨Z1380,Z5278,Z1380,Z1380⟩,⟨(R u60 Z2245 60),(R (R Z6492 u24 24) u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3043,(R Z7748 u108 108),Z3043,Z3043⟩⟩,⟨⟨Z531,(R (R Z4752 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1557 29),Z5533,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R (R (R Z6767 u24 24) u68 68) u75 75),Z2435,Z2435⟩,Z3318⟩,⟨⟨Z984,Z4887,Z984,Z984⟩,⟨Z1789,Z5853,Z1789,Z1789⟩,⟨Z2628,(R (R Z6975 u24 24) u108 108),Z2628,Z2628⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨Z1230,(R (R Z5148 u14 14) u78 78),Z1230,Z1230⟩,⟨Z2048,(R (R Z6266 u75 75) u108 108),Z2048,Z2048⟩,⟨(R u119 Z2868 119),Z7554,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R Z298 u78 78),Z4276,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5329,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u45 Z2306 45),(R Z6574 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7795 u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4773,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1595 93),Z5610,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z6822 u24 24) u68 68) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3355⟩,⟨⟨(R u92 Z1024 92),(R (R Z5071 u14 14) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1823,(R (R Z5984 u24 24) u68 68),Z1823,Z1823⟩,⟨(R Z2680 u124 124),(R Z7095 u24 24),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4012,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1247,(R (R Z5176 u14 14) u78 78),Z1247,Z1247⟩,⟨Z2136,(R Z6404 u24 24),Z2136,Z2136⟩,⟨Z2942,(R Z7622 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z342 103),Z4386,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1485 93),Z5385,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z6630 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3197,(R (R Z7822 u64 64) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4804,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5710,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u49 Z2528 49),(R Z6853 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3428⟩,⟨⟨Z1091,(R (R Z5089 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1839,(R (R Z6026 u64 64) u68 68),Z1839,Z1839⟩,⟨Z2752,(R (R Z7207 u74 74) u104 104),Z2752,Z2752⟩,Z3708⟩⟩,⟨⟨⟨Z160,(R (R Z4152 u14 14) u78 78),Z160,Z160⟩,⟨Z1304,Z5207,Z1304,Z1304⟩,⟨Z2189,(R Z6458 u24 24),Z2189,Z2189⟩,⟨(R Z2995 u124 124),(R (R Z7667 u24 24) u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z387 80),Z4562,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u29 Z1501 29),Z5459,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R Z6672 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3293⟩,⟨⟨Z932,Z4842,Z932,Z932⟩,⟨Z1751,Z5756,Z1751,Z1751⟩,⟨Z2575,(R Z6876 u68 68),Z2575,Z2575⟩,Z3506⟩,⟨⟨Z1132,(R (R Z5108 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1940,Z6084,Z1940,Z1940⟩,⟨Z2779,(R (R Z7341 u24 24) u75 75),Z2779,Z2779⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1172 u24 24) u55 55),(R (R Z5133 u14 14) u78 78),(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨(R u119 (R u103 Z2020 103) 119),(R (R Z6188 u24 24) u74 74),(R u119 (R u103 Z2020 103) 119),(R u119 (R u103 Z2020 103) 119)⟩,⟨(R u119 (R u103 Z2830 103) 119),(R Z7523 u104 104),(R u119 (R u103 Z2830 103) 119),(R u119 (R u103 Z2830 103) 119)⟩⟩,⟨⟨Z270,Z4206,Z270,Z270⟩,⟨(R u92 Z1388 92),Z5296,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2253,(R Z6542 u108 108),Z2253,Z2253⟩,⟨(R Z3047 u124 124),Z7761,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4756 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1567 29),Z5540,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6798 u68 68) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3323⟩,⟨⟨Z989,(R (R Z5057 u14 14) u78 78),Z989,Z989⟩,⟨(R u103 Z1798 103),Z5935,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z2646 60),(R (R Z6981 u24 24) u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1234,(R (R Z5153 u14 14) u78 78),Z1234,Z1234⟩,⟨(R Z2053 u39 39),(R (R Z6292 u64 64) u75 75),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2877,(R Z7560 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z308,Z4290,Z308,Z308⟩,⟨(R u29 Z1468 29),Z5350,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z6584,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7801 u104 104) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4782,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5645,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6827 u24 24) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3375⟩,⟨⟨(R u92 Z1033 92),(R (R Z5075 u14 14) u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1827,(R Z5996 u68 68),Z1827,Z1827⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7115 u24 24),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4130 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1251,(R (R Z5181 u14 14) u78 78),Z1251,Z1251⟩,⟨Z2152,(R Z6420 u104 104),Z2152,Z2152⟩,⟨(R u60 Z2959 60),(R (R Z7645 u24 24) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z347,Z4466,Z347,Z347⟩,⟨(R u93 Z1489 93),Z5398,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z6644 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3207,(R (R Z7831 u64 64) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z901,Z4814,Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5720,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6858 u68 68) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3464⟩,⟨⟨Z1114,(R (R Z5093 u14 14) u78 78),Z1114,Z1114⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6034 u74 74),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2763,(R (R Z7266 u74 74) u104 104),Z2763,Z2763⟩,Z3719⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4162 u14 14) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1327,Z5217,Z1327,Z1327⟩,⟨Z2209,(R (R Z6466 u24 24) u108 108),Z2209,Z2209⟩,⟨(R u60 Z3000 60),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4575,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1507 29),Z5476,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2395 45),Z6683,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3300⟩,⟨⟨Z941,Z4857,Z941,Z941⟩,⟨Z1755,Z5774,Z1755,Z1755⟩,⟨(R u49 Z2590 49),(R Z6889 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3530⟩,⟨⟨Z1136,(R (R Z5113 u14 14) u78 78),Z1136,Z1136⟩,⟨Z1948,Z6118,Z1948,Z1948⟩,⟨Z2783,(R (R Z7371 u75 75) u104 104),Z2783,Z2783⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u119 Z1181 119),(R (R Z5138 u14 14) u78 78),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6214 u74 74),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u119 Z2835 119),(R Z7540 u104 104),(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨Z285,Z4234,Z285,Z285⟩,⟨(R u92 Z1395 92),Z5305,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2297 45),Z6550,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,(R Z7771 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4761 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1581 93),Z5546,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2477 80),(R (R Z6806 u24 24) u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3333⟩,⟨⟨Z1005,(R (R Z5061 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u103 Z1809 103),(R Z5960 u68 68),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2667,(R Z7014 u104 104),Z2667,Z2667⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1238,(R (R Z5159 u14 14) u78 78),Z1238,Z1238⟩,⟨(R u45 Z2090 45),(R Z6370 u104 104),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2892 u104 104),(R Z7575 u24 24),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z323 u39 39),Z4312,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1472 29),Z5375,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),(R Z6606 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7807 u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4789,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5666,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6841 u68 68) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3397⟩,⟨⟨(R u29 Z1050 29),(R (R Z5079 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1831,(R (R Z6004 u68 68) u108 108),Z1831,Z1831⟩,⟨Z2737,(R Z7146 u104 104),Z2737,Z2737⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4138 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),(R (R Z5186 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6428,Z2170,Z2170⟩,⟨Z2978,(R Z7658 u24 24),Z2978,Z2978⟩⟩,⟨⟨Z360,Z4510,Z360,Z360⟩,⟨(R u93 Z1493 93),Z5410,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3233 u55 55) u64 64),(R Z7841 u64 64),(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z920,Z4825,Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6863 u68 68) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3491⟩,⟨⟨(R Z1119 u24 24),(R (R Z5098 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6056 u24 24),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2771,(R (R Z7312 u75 75) u104 104),Z2771,Z2771⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4167 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 Z1335 92),Z5237,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2232,(R Z6474 u24 24),Z2232,Z2232⟩,⟨(R u60 Z3009 60),(R (R Z7686 u24 24) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z479,Z4620,Z479,Z479⟩,⟨(R u93 Z1531 93),Z5501,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),(R Z6708 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3310⟩,⟨⟨Z957,Z4862,Z957,Z957⟩,⟨Z1759,Z5802,Z1759,Z1759⟩,⟨(R u113 Z2604 113),(R Z6947 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3536⟩,⟨⟨Z1142,(R (R Z5118 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1967,Z6130,Z1967,Z1967⟩,⟨(R u119 Z2815 119),(R (R Z7387 u64 64) u75 75),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u119 Z1193 119),(R (R Z5143 u14 14) u78 78),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2044,(R Z6242 u75 75),Z2044,Z2044⟩,⟨(R (R (R Z2864 u24 24) u55 55) u64 64),(R (R Z7545 u64 64) u104 104),(R (R (R Z2864 u24 24) u55 55) u64 64),(R (R (R Z2864 u24 24) u55 55) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z4266,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1444 92),Z5317,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2301 45),Z6562,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3066 60),(R Z7777 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4766 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z5577,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),(R (R Z6817 u64 64) u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3341⟩,⟨⟨Z1016,(R (R Z5066 u14 14) u78 78),Z1016,Z1016⟩,⟨Z1819,(R Z5978 u68 68),Z1819,Z1819⟩,⟨(R Z2676 u124 124),(R Z7030 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3986,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1242,(R (R Z5164 u14 14) u78 78),Z1242,Z1242⟩,⟨(R u109 Z2121 109),(R Z6400 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4336,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1476 29),Z5380,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),(R Z6620 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),(R Z7815 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4798,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1642 80),Z5689,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2523 49),(R (R Z6848 u68 68) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3417⟩,⟨⟨(R u93 Z1076 93),(R (R Z5084 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,(R Z6012 u68 68),Z1835,Z1835⟩,⟨Z2747,(R Z7155 u108 108),Z2747,Z2747⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4145 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z5193,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6440,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2990,(R (R Z7662 u24 24) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4530,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),Z5438,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6664,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3244,(R Z7852 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z927,Z4837,Z927,Z927⟩,⟨Z1735,Z5745,Z1735,Z1735⟩,⟨(R u113 Z2556 113),(R Z6869 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3498⟩,⟨⟨Z1125,(R (R Z5103 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6074 u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2775,(R (R Z7334 u24 24) u75 75),Z2775,Z2775⟩,Z3758⟩⟩,⟨⟨⟨Z244,(R (R Z4172 u14 14) u78 78),Z244,Z244⟩,⟨Z1360,Z5257,Z1360,Z1360⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6486 u24 24),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3037,(R (R Z7741 u104 104) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z524,Z4674,Z524,Z524⟩,⟨Z1553,Z5522,Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R (R Z6730 u64 64) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3314⟩,⟨⟨Z967,Z4872,Z967,Z967⟩,⟨Z1763,Z5810,Z1763,Z1763⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6958 u64 64),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3566⟩,⟨⟨Z1146,(R (R Z5123 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z1972 u104 104),Z6148,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u119 (R u103 Z2819 103) 119),(R Z7493 u104 104),(R u119 (R u103 Z2819 103) 119),(R u119 (R u103 Z2819 103) 119)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1169 u24 24),(R (R Z5129 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u119 (R u103 Z2015 103) 119),(R (R Z6185 u24 24) u74 74),(R u119 (R u103 Z2015 103) 119),(R u119 (R u103 Z2015 103) 119)⟩,⟨(R u119 (R u103 Z2827 103) 119),(R Z7506 u24 24),(R u119 (R u103 Z2827 103) 119),(R u119 (R u103 Z2827 103) 119)⟩⟩,⟨⟨Z263,(R (R Z4186 u14 14) u78 78),Z263,Z263⟩,⟨(R Z1381 u28 28),Z5283,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2247,Z6536,Z2247,Z2247⟩,⟨Z3044,(R Z7749 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4753 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1564 29),Z5535,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2456 u64 64),(R (R (R Z6771 u68 68) u75 75) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3319⟩,⟨⟨Z985,Z4888,Z985,Z985⟩,⟨(R Z1791 u39 39),Z5856,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u60 Z2633 60),(R Z6976 u24 24),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1231,(R (R Z5150 u14 14) u78 78),Z1231,Z1231⟩,⟨Z2049,(R Z6270 u75 75),Z2049,Z2049⟩,⟨(R u119 Z2871 119),Z7555,(R u119 Z2871 119),(R u119 Z2871 119)⟩⟩,⟨⟨(R Z299 u78 78),Z4277,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5335,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u45 Z2309 45),(R Z6576 u108 108),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7797 u104 104) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z758 80),Z4774,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1604,Z5615,Z1604,Z1604⟩,⟨(R u113 Z2510 113),(R (R Z6823 u24 24) u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3357⟩,⟨⟨(R u92 Z1026 92),(R (R Z5072 u14 14) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1824,(R Z5990 u68 68),Z1824,Z1824⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z7110 u24 24) u104 104),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4122 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1248,(R (R Z5177 u14 14) u78 78),Z1248,Z1248⟩,⟨Z2140,Z6410,Z2140,Z2140⟩,⟨Z2946,Z7625,Z2946,Z2946⟩⟩,⟨⟨(R u103 Z344 103),Z4418,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1486 93),Z5386,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),(R Z6632 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3199,(R Z7824 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4809,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1652 80),Z5712,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2529 49),(R (R Z6855 u64 64) u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3460⟩,⟨⟨Z1095,(R (R Z5090 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1847,(R (R Z6028 u64 64) u68 68),Z1847,Z1847⟩,⟨Z2754,(R (R (R Z7230 u24 24) u74 74) u104 104),Z2754,Z2754⟩,Z3710⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4154 u14 14) u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1307,Z5212,Z1307,Z1307⟩,⟨Z2197,(R Z6460 u24 24),Z2197,Z2197⟩,⟨(R Z2996 u124 124),(R (R Z7668 u24 24) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z393 80),Z4564,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u29 Z1502 29),Z5464,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z6680,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3294⟩,⟨⟨Z933,Z4848,Z933,Z933⟩,⟨Z1752,Z5757,Z1752,Z1752⟩,⟨(R u49 Z2578 49),(R (R Z6877 u64 64) u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3512⟩,⟨⟨Z1133,(R (R Z5109 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1943,Z6092,Z1943,Z1943⟩,⟨Z2780,(R (R (R Z7342 u24 24) u64 64) u75 75),Z2780,Z2780⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1173 u24 24) u55 55),(R (R Z5134 u14 14) u78 78),(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨(R u103 Z2021 103),(R (R Z6204 u74 74) u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u119 Z2831 119),(R Z7530 u64 64),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z276,Z4210,Z276,Z276⟩,⟨(R u92 Z1390 92),Z5297,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u60 Z2254 60),(R Z6544 u108 108),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3048 u124 124),(R Z7762 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4757 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1568 29),Z5541,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6799 u68 68) u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3325⟩,⟨⟨Z992,(R (R Z5058 u14 14) u78 78),Z992,Z992⟩,⟨Z1799,(R Z5954 u68 68),Z1799,Z1799⟩,⟨(R u60 Z2648 60),(R Z6994 u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R (R Z5155 u14 14) u78 78),Z1235,Z1235⟩,⟨(R Z2054 u39 39),Z6350,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2879,(R (R Z7570 u24 24) u104 104),Z2879,Z2879⟩⟩,⟨⟨Z314,Z4300,Z314,Z314⟩,⟨(R u29 Z1469 29),Z5363,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),(R Z6600 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7802 u64 64) u104 104) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4783,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5646,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),(R (R (R Z6828 u24 24) u64 64) u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3382⟩,⟨⟨(R Z1038 u68 68),(R (R Z5076 u14 14) u78 78),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1828,(R (R Z5998 u68 68) u104 104),Z1828,Z1828⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R Z7117 u24 24) u64 64),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4131 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1252,(R (R Z5182 u14 14) u78 78),Z1252,Z1252⟩,⟨Z2156,(R Z6422 u108 108),Z2156,Z2156⟩,⟨(R u60 Z2961 60),(R (R Z7651 u24 24) u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z353,Z4470,Z353,Z353⟩,⟨(R u93 Z1490 93),Z5399,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),(R Z6646 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3208,(R (R Z7832 u64 64) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z906,Z4815,Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5721,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6860 u68 68) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3465⟩,⟨⟨(R Z1116 u24 24),(R (R Z5095 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6036 u74 74),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2768,(R (R Z7270 u74 74) u104 104),Z2768,Z2768⟩,Z3722⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4163 u14 14) u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1328 u28 28),Z5223,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2210,(R (R Z6468 u24 24) u108 108),Z2210,Z2210⟩,⟨(R u60 Z3003 60),(R (R Z7677 u24 24) u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4588,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1509 29),Z5480,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2398 45),Z6684,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3304⟩,⟨⟨Z943,Z4858,Z943,Z943⟩,⟨Z1756,Z5779,Z1756,Z1756⟩,⟨(R u49 Z2591 49),Z6899,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3531⟩,⟨⟨Z1137,(R (R Z5114 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1950,Z6120,Z1950,Z1950⟩,⟨Z2784,(R (R Z7375 u75 75) u104 104),Z2784,Z2784⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u119 Z1183 119),(R (R Z5139 u14 14) u78 78),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨Z2041,(R Z6216 u74 74),Z2041,Z2041⟩,⟨Z2840,(R Z7541 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z286,Z4239,Z286,Z286⟩,⟨(R Z1412 u75 75),Z5306,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2298 45),Z6552,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3054 60),(R Z7774 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4762 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1582 93),Z5552,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6810 u68 68) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3335⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R (R Z5062 u14 14) u78 78),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u103 Z1810 103),(R (R Z5962 u68 68) u74 74),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2670,(R (R Z7015 u64 64) u104 104),Z2670,Z2670⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3978 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1239,(R (R Z5160 u14 14) u78 78),Z1239,Z1239⟩,⟨(R u109 Z2110 109),(R Z6372 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2916,(R (R Z7577 u24 24) u64 64),Z2916,Z2916⟩⟩,⟨⟨Z329,Z4318,Z329,Z329⟩,⟨(R u29 Z1473 29),Z5376,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z6608 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,(R Z7809 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4790,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5667,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2519 113),(R Z6842 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3399⟩,⟨⟨(R u29 Z1056 29),(R (R Z5081 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1832,(R Z6006 u68 68),Z1832,Z1832⟩,⟨Z2742,(R Z7150 u104 104),Z2742,Z2742⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4139 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1261 29),(R (R Z5188 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2179,Z6430,Z2179,Z2179⟩,⟨Z2979,(R (R Z7659 u24 24) u64 64),Z2979,Z2979⟩⟩,⟨⟨Z366,Z4514,Z366,Z366⟩,⟨(R u93 Z1494 93),Z5417,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6654,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),(R Z7842 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z921,Z4827,Z921,Z921⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5736,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6864 u68 68) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3493⟩,⟨⟨(R Z1121 u24 24),(R (R Z5100 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),Z6064,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,(R Z7314 u75 75),Z2772,Z2772⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4169 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1344 92),Z5240,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2236 u108 108),(R Z6476 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3012,(R (R Z7687 u24 24) u64 64),Z3012,Z3012⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4649,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1533 93),Z5502,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),(R Z6712 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3311 u124 124)⟩,⟨⟨Z959,Z4864,Z959,Z959⟩,⟨Z1760,Z5803,Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R Z6951 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3538⟩,⟨⟨Z1143,(R (R Z5120 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1968,(R Z6138 u104 104),Z1968,Z1968⟩,⟨(R u119 (R u103 Z2816 103) 119),(R Z7390 u75 75),(R u119 (R u103 Z2816 103) 119),(R u119 (R u103 Z2816 103) 119)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1195,(R (R Z5144 u14 14) u78 78),Z1195,Z1195⟩,⟨Z2045,(R (R Z6245 u24 24) u75 75),Z2045,Z2045⟩,⟨(R (R (R Z2865 u24 24) u55 55) u64 64),(R Z7546 u108 108),(R (R (R Z2865 u24 24) u55 55) u64 64),(R (R (R Z2865 u24 24) u55 55) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z4270,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5321,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u45 Z2303 45),Z6564,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7781 u64 64) u108 108),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z724,(R (R Z4767 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1592 93),Z5580,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R (R Z6819 u24 24) u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩,⟨⟨(R u92 Z1017 92),(R (R Z5067 u14 14) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1820,(R (R Z5981 u24 24) u68 68),Z1820,Z1820⟩,⟨Z2677,(R Z7035 u64 64),Z2677,Z2677⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1243,(R (R Z5172 u14 14) u78 78),Z1243,Z1243⟩,⟨(R u109 Z2122 109),(R Z6401 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),(R Z7612 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4366,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1477 29),Z5381,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z6624 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,(R (R Z7816 u64 64) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4799,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5693,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u49 Z2524 49),(R (R Z6849 u68 68) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3420⟩,⟨⟨(R u93 Z1077 93),(R (R Z5086 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R Z6018 u68 68),Z1836,Z1836⟩,⟨Z2748,Z7165,Z2748,Z2748⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z4146 u14 14) u78 78),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1292 93),Z5196,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6448 u64 64),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2991,(R (R Z7664 u24 24) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4538,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1498 93),Z5439,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z6666,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u119 Z3246 119)⟩,⟨⟨Z928,Z4838,Z928,Z928⟩,⟨Z1736,Z5746,Z1736,Z1736⟩,⟨(R u113 Z2557 113),(R Z6871 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3500⟩,⟨⟨Z1127,(R (R Z5104 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1924,Z6078,Z1924,Z1924⟩,⟨Z2776,(R (R (R Z7335 u24 24) u75 75) u104 104),Z2776,Z2776⟩,Z3759⟩⟩,⟨⟨⟨Z247,(R (R Z4174 u14 14) u78 78),Z247,Z247⟩,⟨Z1374,Z5263,Z1374,Z1374⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z6488 u24 24),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3038,(R Z7742 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z525,Z4679,Z525,Z525⟩,⟨(R u29 Z1554 29),Z5527,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6736 u24 24) u68 68),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3315 u124 124)⟩,⟨⟨Z970,Z4874,Z970,Z970⟩,⟨Z1765,Z5842,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z6959 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3572⟩,⟨⟨Z1147,(R (R Z5125 u14 14) u78 78),Z1147,Z1147⟩,⟨(R Z1973 u104 104),Z6150,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u119 Z2820 119),(R Z7494 u108 108),(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31668 ok31668)
