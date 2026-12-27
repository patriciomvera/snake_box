import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s31729 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 1116998270368809024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15637995657) (lf 1044920334828765192) (lf 15637995657) (lf 15637995657)) (node (lf 16040943787) (lf 9076861011850404134926) (lf 16040943787) (lf 16040943787))) (node (node (lf 145136138895364) (lf 107213659177000) (lf 145136138895364) (lf 145136138895364)) (node (lf 130304812884133) (lf 1135006072613863476) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223437) (lf 1071941933398343700) (lf 6510223437) (lf 6510223437)) (node (lf 139104933028083) (lf 108857557303352) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671480971) (lf 1008913529518686238) (lf 10671480971) (lf 10671480971)) (node (lf 1098977826827436180) (lf 6641602578033813061672) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728715) (lf 138001997414456) (lf 1728715) (lf 1728715)) (lf 141303956300009)) (node (node (lf 1286299) (lf 116558702706772) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 7527136368864564609070) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 138004682096728) (lf 1990819) (lf 1990819)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1144050654458658936) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 1130493675819008012) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 82469278122006) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11342585993) (lf 116561319952468) (lf 11342585993) (lf 11342585993)) (node (lf 105015105872015) (lf 1008918477186793548) (lf 105015105872015) (lf 105015105872015)) (node (lf 1089987672217763986) (lf 1062934734277804054) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 9298276040563618513108) (lf 140750642413636) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14026940553) (lf 1008913530189774888) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220161190) (lf 8264961092519480180776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 1130512371275055172) (lf 14832804045) (lf 14832804045)) (lf 14020088513050675347548)) (node (node (lf 86441664369572064459407374) (lf 1144001176435408926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 9298077846437966217268) (lf 8523341871) (lf 8523341871)) (node (lf 15638241477) (lf 1071986464089030764) (lf 15638241477) (lf 15638241477)) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 7046897705) (lf 810740302372831272) (lf 7046897705) (lf 7046897705)) (node (lf 130305886871749) (lf 698140415144149006) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 882795691481956388) (lf 16040943791) (lf 16040943791))) (node (node (lf 95117487743115) (lf 95667980976163) (lf 95117487743115) (lf 95117487743115)) (node (lf 532525) (lf 6715371534432717832222) (lf 532525) (lf 532525)) (node (lf 1098999269653364884) (lf 1130531060825522212) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523800631) (lf 8707908152260916215888) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670547) (lf 864786790262095907) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511308769138242388008) (lf 7084333445201925619756) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 2089183) (lf 936857584546742342) (lf 2089183) (lf 2089183)) (lf 14093884496544902398014)) (node (node (lf 1843345) (lf 954857688666898476) (lf 1843345) (lf 1843345)) (node (lf 614467) (lf 9150539929242110165056) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 675614716802023432) (lf 7986798663) (lf 7986798663)) (lf 3326247))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 1116987276057837612) (lf 11611234443) (lf 11611234443)) (node (lf 16040845521) (lf 1130485979774369812) (lf 16040845521) (lf 16040845521)) (node (lf 7986913395) (lf 1153035864822644772) (lf 7986913395) (lf 7986913395))) (node (node (lf 7527046280383705464964) (lf 116561320050772) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987412517) (lf 7822203200455068467230) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120967257) (lf 1130517866820010022) (lf 8120967257) (lf 8120967257)) (node (lf 66528440393833) (lf 9076897092324469669996) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2080563207) (lf 1144026463994478659) (lf 2080563207) (lf 2080563207)) (node (lf 2056383) (lf 9371810775139363586092) (lf 2056383) (lf 2056383)) (node (lf 827427) (lf 138002668650576) (lf 827427) (lf 827427)) (lf 141304358772929)) (node (node (lf 88255274414891845003001860) (lf 918833289694380084) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369609413) (lf 698140414741495816) (lf 15369609413) (lf 15369609413)) (node (lf 13282196222757368004648) (lf 1044909887320686600) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3408193)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 1008918476381487180) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638077577) (lf 1071941932593037320) (lf 15638077577) (lf 15638077577)) (node (lf 7315742797) (lf 8560027921910960783380) (lf 7315742797) (lf 7315742797))) (node (node (lf 145138219294724) (lf 95667175669795) (lf 145138219294724) (lf 145138219294724)) (node (lf 1062952877763674276) (lf 954863187030343734) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027432081) (lf 747682760361295894) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576181) (lf 127550328864824) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222791) (lf 1144021518340046878) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 8264916056523206393896) (lf 31339772698647) (lf 31339772698647)) (node (lf 1663131) (lf 16845045816) (lf 1663131) (lf 1663131)) (lf 140754200477940)) (node (node (lf 10537312397) (lf 139648446890110) (lf 10537312397) (lf 10537312397)) (node (lf 16980091061) (lf 9298023799943902789678) (lf 16980091061) (lf 16980091061)) (node (lf 7852597349) (lf 17181139032) (lf 7852597349) (lf 7852597349)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 2751782921) (lf 783713207050420254) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 891797947766325260) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 8560181045397803286550) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5033287691) (lf 136352529252472) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176664260774) (lf 1008922875233304660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610133) (lf 747687708499165220) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298262528114529304756) (lf 9076734941847163109446) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 9150449844055423057960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 138001863344196) (lf 14832738461) (lf 14832738461)) (lf 141304224719085)) (node (node (lf 1302685) (lf 864783497096069160) (lf 1302685) (lf 1302685)) (node (lf 17114341567) (lf 7822284278442500816950) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 1108015261108060268) (lf 15906676901) (lf 15906676901)) (lf 3408159))) (node (node (node (lf 11074183301) (lf 3359083) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 954855490448949288) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323533) (lf 882790748645785614) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718383) (lf 1098968476816965668) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835723) (lf 98966516031540) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 9150341752166807830558) (lf 3691421747) (lf 3691421747)) (node (lf 5973368855) (lf 1098968479434702884) (lf 5973368855) (lf 5973368855)) (node (lf 140204444672231) (lf 1099005860212703320) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14295474325) (lf 1008913530995081268) (lf 14295474325) (lf 14295474325)) (node (lf 1007677) (lf 9150395803058917769260) (lf 1007677) (lf 1007677)) (node (lf 53332555800657) (lf 1044943975603830854) (lf 53332555800657) (lf 53332555800657)) (lf 141304358887647)) (node (node (lf 319523) (lf 1144008873016803372) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 9298167925027583557696) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 8560027915313891016712) (lf 16040927463) (lf 16040927463)) (lf 3309873))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 819750800162471982) (lf 15771984011) (lf 15771984011)) (node (lf 16040681615) (lf 1130494775867523092) (lf 16040681615) (lf 16040681615)) (node (lf 16577880275) (lf 140748494929956) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 136352529350776) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 9297969747952281223198) (lf 64325255864357) (lf 64325255864357)) (node (lf 761939) (lf 1130531060959739942) (lf 761939) (lf 761939)) (lf 66528440295481)) (node (node (lf 10671546503) (lf 1144030866671910996) (lf 10671546503) (lf 10671546503)) (node (lf 1400987) (lf 9298113870836938735660) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 1130533262801600592) (lf 1892581) (lf 1892581)) (lf 1157564759124410560)) (node (node (lf 99517145063557) (lf 1135006071808557108) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 1130494775062216712) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016101) (lf 1153049057083326472) (lf 16712016101) (lf 16712016101)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 1008922874427998292) (lf 100617059360903) (lf 100617059360903)) (node (lf 127556637982856) (lf 1107970729612066824) (lf 127556637982856) (lf 127556637982856)) (node (lf 8389501005) (lf 9076861015148939018260) (lf 8389501005) (lf 8389501005))) (node (node (lf 11342520455) (lf 105562780467235) (lf 11342520455) (lf 11342520455)) (node (lf 1433647) (lf 1144014371380248630) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 882790749182656534) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 1099005860212703288) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956877) (lf 878297596123529256) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 7084333443002902364200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321741) (lf 138004547862584) (lf 6510321741) (lf 6510321741)) (lf 1024123)) (node (node (lf 14832607389) (lf 810734804009386014) (lf 14832607389) (lf 14832607389)) (node (lf 1564735) (lf 9150503890549486485550) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1130533264412213352) (lf 7315693637) (lf 7315693637)) (lf 3227913))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 918821195871780894) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 1130531059214909452) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413527748780) (lf 1044917583902081046) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11476787339) (lf 139651064135806) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1117015863360159840) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 882795697320525860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147507) (lf 140750776631366) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220629) (lf 918828892922937388) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 9298077839840896450600) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 1130533261996294212) (lf 794719) (lf 794719)) (lf 139104664527037)) (node (node (lf 1843359) (lf 1116985076229275688) (lf 1843359) (lf 1843359)) (node (lf 12819226783) (lf 9371810780636921724982) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 1099009161364930670) (lf 1892455) (lf 1892455)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3277173) (lf 1105927) (lf 1105927)) (node (lf 127554691580068) (lf 1144006674798854184) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898132676) (lf 137998239465486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909421) (lf 891802892078989348) (lf 909421) (lf 909421))) (node (node (lf 112710479126669) (lf 107214598799414) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308936883) (lf 6715389548831227346974) (lf 16308936883) (lf 16308936883)) (node (lf 7986634775) (lf 140754334023716) (lf 7986634775) (lf 7986634775)) (node (lf 140204310323383) (lf 140753326932056) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99516339626117) (lf 1144021519950659638) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348688) (lf 1071965573368102982) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445881521099733975230)) (node (node (lf 1368227) (lf 918829991159496750) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 9150539935839179931724) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577847527) (lf 1153012773199069192) (lf 16577847527) (lf 16577847527)) (lf 3178809))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 3020201997) (lf 1008901984512376878) (lf 3020201997) (lf 3020201997)) (node (lf 16040845455) (lf 891797948303196180) (lf 16040845455) (lf 16040845455)) (node (lf 2007157) (lf 9076861023945032040484) (lf 2007157) (lf 2007157))) (node (node (lf 1215988393071165446) (lf 139648446742595) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 134702322573477) (lf 9150449838557864919070) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 1130534359494672422) (lf 1810643) (lf 1810643)) (lf 66528305946681)) (node (node (lf 100615985488007) (lf 86871888756766) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 9298276000423524368428) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 1130537660848177232) (lf 1876131) (lf 1876131)) (lf 1157563659344150720)) (node (node (lf 6641602578041397330052) (lf 954863186225037366) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1892551) (lf 1130511267736879112) (lf 1892551) (lf 1892551)) (node (lf 1117020816129425576) (lf 675616915825278988) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447522) (lf 1117015862554853472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7181279307) (lf 698136016963354636) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639757) (lf 738672808166719510) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1122437) (lf 112159850332195) (lf 1122437) (lf 1122437)) (node (lf 7449468943) (lf 1116998271174115392) (lf 7449468943) (lf 7449468943)) (node (lf 5704933395) (lf 85222218203158) (lf 5704933395) (lf 5704933395)) (node (lf 139104664461525) (lf 140753326932024) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14026940559) (lf 918826688060915747) (lf 14026940559) (lf 14026940559)) (node (lf 105015642742935) (lf 8264952085320225423400) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 138005084799032) (lf 15101305045) (lf 15101305045)) (lf 2089211)) (node (node (lf 1302559) (lf 954849992085504030) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 8264961099116549947444) (lf 8523358271) (lf 8523358271)) (node (lf 6778560549) (lf 1130537662458789992) (lf 6778560549) (lf 6778560549)) (lf 3195149))) (node (node (node (lf 78582687194285503361908741) (lf 3309923) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 31338833158153) (lf 1134993977985957918) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344237589254090412032012) (lf 1130534357749841932) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735143) (lf 9076897045045469675542) (lf 8523735143) (lf 8523735143))) (node (node (lf 1206988890263601156) (lf 92369916756008) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 385065) (lf 1144050655263965304) (lf 385065) (lf 385065)) (node (lf 121510330671253) (lf 936838892849070116) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 9076897071433748742214) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 954870334929666092) (lf 10537312403) (lf 10537312403)) (node (lf 66524279119913) (lf 9298167911833444024360) (lf 66524279119913) (lf 66524279119913)) (node (lf 778271) (lf 1130537660042870852) (lf 778271) (lf 778271)) (lf 9445872513899808129212)) (node (node (lf 1581213) (lf 810742500590780460) (lf 1581213) (lf 1581213)) (node (lf 1441187619047702584) (lf 9298167919530025418806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 1108019659154571380) (lf 7047274535) (lf 7047274535)) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 127554691563656) (lf 864785696924631084) (lf 127554691563656) (lf 127554691563656)) (node (lf 8707854107422429315212) (lf 1071941932995690510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893033) (lf 8707800041680603316260) (lf 893033) (lf 893033))) (node (node (lf 112711552835717) (lf 107215269888064) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 9297933719155262193694) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856315781142) (lf 1130511269750145062) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 1117028513516142774) (lf 9076861061328427384936) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 7822230220957683957892) (lf 954875284275494988) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056381) (lf 7527136367765052981292) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942032) (lf 1130538759688732742) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304359002337)) (node (node (lf 29140078370853) (lf 1135002773273673774) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940561512599404548) (lf 9372081019704308629600) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 140746615619592) (lf 16577781927) (lf 16577781927)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 13087506576) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 819754098697355316) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065159822) (lf 1044920335634071572) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68727597867061) (lf 1153049059096592422) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96216999387271) (lf 878296495940796446) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322458773) (lf 9150539910550412492830) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 140754334040102) (lf 1827027) (lf 1827027)) (lf 13872496543862660726840)) (node (node (lf 1237129) (lf 98966516662324) (lf 1237129) (lf 1237129)) (node (lf 4094074925) (lf 7527091332868290822190) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 138004279394392) (lf 1990891) (lf 1990891)) (lf 3219847)) (node (node (lf 8412526040113556504708) (lf 1144014370574942262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15637995717) (lf 936823497538797576) (lf 15637995717) (lf 15637995717)) (node (lf 16040960235) (lf 140746884055052) (lf 16040960235) (lf 16040960235)) (lf 3227975))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 1135012668878323776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638077637) (lf 1130531058946473992) (lf 15638077637) (lf 15638077637)) (node (lf 9224444023324234301610) (lf 738671706507608084) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1188972292462395396) (lf 94568939913260) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 1144013271868620852) (lf 130303739076749) (lf 130303739076749)) (node (lf 184724396580940) (lf 1130537656821645332) (lf 184724396580940) (lf 184724396580940)) (node (lf 136905641320661) (lf 1107994367903711288) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745222795) (lf 1116999920575774750) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 6715389554328785485864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 114359611818040) (lf 2056403) (lf 2056403)) (lf 141303956283625)) (node (node (lf 1302683) (lf 123155772473440) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 7822284274044454305838) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 138005084799064) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375365))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 1144052853481914492) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 747682759690207244) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 1044917583901818902) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1384585) (lf 123154966773827) (lf 1384585) (lf 1384585)) (node (lf 131404458746023) (lf 1117004868243882060) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 1071941933532561430) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513076) (lf 9076861041537218084932) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 936828446616682632) (lf 1116999921246863400) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161174) (lf 9150404808059149271080) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353237) (lf 936856485035114564) (lf 16980353237) (lf 16980353237)) (lf 14020088513050675347516)) (node (node (lf 10671546511) (lf 774711504548495400) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 9150539922645040398388) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 1130534364192292972) (lf 15638241445) (lf 15638241445)) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 7046766601) (lf 819747501627588648) (lf 7046766601) (lf 7046766601)) (node (lf 112713566560397) (lf 738675560569667598) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 936838887815708708) (lf 17114718439) (lf 17114718439))) (node (node (lf 112709673787531) (lf 95668451639342) (lf 112709673787531) (lf 112709673787531)) (node (lf 532521) (lf 7084306415907579953182) (lf 532521) (lf 532521)) (node (lf 1098995421161226388) (lf 1062939682415673380) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113039213253971786519593014) (lf 8781695128555888640080) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 117110136283283) (lf 864786796906020910) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 8264925065921484406828) (lf 516157) (lf 516157)) (node (lf 1826975) (lf 1130517868967493702) (lf 1826975) (lf 1826975)) (lf 14093884496544365527102)) (node (node (lf 1843393) (lf 1008900884195442732) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 9298113881832055013440) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 6125057697579801018376) (lf 7986798631) (lf 7986798631)) (lf 3195179))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 1135001674567352364) (lf 15772000427) (lf 15772000427)) (node (lf 16040730767) (lf 738675560972320788) (lf 16040730767) (lf 16040730767)) (node (lf 16577896691) (lf 1062939679261392932) (lf 16577896691) (lf 16577896691))) (node (node (lf 7527046286980976582794) (lf 123155772080195) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64324987412501) (lf 9371729702649489375262) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769429) (lf 91269867700262) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393817) (lf 1153056760375722092) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3691241495) (lf 1144026468625399884) (lf 3691241495) (lf 3691241495)) (node (lf 1466539) (lf 7822338316140471222316) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 1044949473161969744) (lf 843843) (lf 843843)) (lf 141304224751841)) (node (node (lf 99517413531813) (lf 954862086713409588) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758931077) (lf 738675560167014408) (lf 13758931077) (lf 13758931077)) (node (lf 16712016103) (lf 1098953083654438920) (lf 16712016103) (lf 16712016103)) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 100616656707719) (lf 1117004867438575692) (lf 100616656707719) (lf 100616656707719)) (node (lf 127557309087940) (lf 1130534357481406472) (lf 127557309087940) (lf 127557309087940)) (node (lf 68726792478797) (lf 81369766494228) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731907719) (lf 95668451541038) (lf 9731907719) (lf 9731907719)) (node (lf 1062944631225090188) (lf 1008906382558887990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843409) (lf 1130494776001740822) (lf 1843409) (lf 1843409)) (node (lf 134706483601589) (lf 134148203937848) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11745353871) (lf 774711505823563816) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508519) (lf 9150359772062875484200) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956932425629850) (lf 127553751547960) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905708437736)) (node (node (lf 14832345237) (lf 756691608480841758) (lf 14832345237) (lf 14832345237)) (node (lf 12684992669) (lf 9371810776238875213870) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 17180876888) (lf 7047258181) (lf 7047258181)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 7046766631) (lf 810734804814692382) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710789) (lf 936833944040112140) (lf 59928551710789) (lf 59928551710789)) (node (lf 1067481769849749676) (lf 9002902903167637831702) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9597722763) (lf 138548129792067) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 1117009266290393172) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 1130494776941264932) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 1044943972181147718) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14161191059) (lf 878297596391964716) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 7822338313941447966760) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 1044942876092203076) (lf 16980353181) (lf 16980353181)) (lf 141304224719037)) (node (node (lf 12953313437) (lf 918826692624613416) (lf 12953313437) (lf 12953313437)) (node (lf 12819292335) (lf 8265006136212335362102) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 1130538762238869612) (lf 16443547845) (lf 16443547845)) (lf 3440927))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 1008898685977493544) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629957) (lf 891797947900542990) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 7674728330355460833316) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95117487743109) (lf 107214464581684) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 9371702681051725103134) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7986683975) (lf 1130537657895387172) (lf 7986683975) (lf 7986683975)) (node (lf 140204444672183) (lf 1108013059601662040) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12147925125) (lf 1008913531129298998) (lf 12147925125) (lf 12147925125)) (node (lf 516123) (lf 9297969755648862617644) (lf 516123) (lf 516123)) (node (lf 12986944728738600517712) (lf 1130531063107223622) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358887615)) (node (node (lf 352291) (lf 810743600102408238) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 9371954901322555981888) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1153011673687425032) (lf 16577798375) (lf 16577798375)) (lf 3195187))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 864786796436258862) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845511) (lf 137998641856532) (lf 16040845511) (lf 16040845511)) (node (lf 16577880243) (lf 8781695104366632828964) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603750411) (lf 138548935098435) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864341) (lf 9150404802561591132190) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 1062940781927301158) (lf 761931) (lf 761931)) (lf 66528440164409)) (node (node (lf 12282224791) (lf 1144037463741677664) (lf 12282224791) (lf 12282224791)) (node (lf 2056363) (lf 9371900847131911159852) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 1071971070926241872) (lf 1925349) (lf 1925349)) (lf 9482770506747171569856)) (node (node (lf 125906229469349) (lf 1144013271063314484) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172895966150788) (lf 85221278416904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899561) (lf 9076861008551869251592) (lf 136904835899561) (lf 136904835899561)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 1117009265485086804) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557309087880) (lf 1130538755527983112) (lf 127557309087880) (lf 127557309087880)) (node (lf 8389500973) (lf 1153051256911921172) (lf 8389500973) (lf 8389500973))) (node (node (lf 92918464454789) (lf 105564056191040) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154468879) (lf 918839887569453120) (lf 3154468879) (lf 3154468879)) (node (lf 15101206673) (lf 1130511268676403222) (lf 15101206673) (lf 15101206673)) (node (lf 136905641205973) (lf 1108013059601662008) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114908697059469) (lf 878300894658461736) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407855638) (lf 8264925063722461151272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 130852286480440) (lf 8389402717) (lf 8389402717)) (lf 1040507)) (node (node (lf 103914386137229) (lf 819742003264143390) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592311) (lf 9150539919346505515054) (lf 4362592311) (lf 4362592311)) (node (lf 7315693605) (lf 1071984265065775208) (lf 7315693605) (lf 7315693605)) (lf 3260681))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 3825541157) (lf 954849992890810398) (lf 3825541157) (lf 3825541157)) (node (lf 59928820162573) (lf 1062934733606715404) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 1098960780235833366) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 89620802142238) (lf 13624270987) (lf 13624270987)) (node (lf 4362461229) (lf 1135030261869674592) (lf 4362461229) (lf 4362461229)) (node (lf 134704470319301) (lf 1130511269615927332) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523817079) (lf 9076843028238220197958) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801122323) (lf 918841537910636588) (lf 46732801122323) (lf 46732801122323)) (node (lf 66524279136297) (lf 9371864816135868874792) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523620447) (lf 1071964473856475204) (lf 8523620447) (lf 8523620447)) (lf 9445872513900345131228)) (node (node (lf 15100797073) (lf 1134999474738790440) (lf 15100797073) (lf 15100797073)) (node (lf 17114325167) (lf 7822338321638029361206) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 1108016360619688046) (lf 7449944167) (lf 7449944167)) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 783720903631814700) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117504253868195217548) (lf 1044920335231418382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909417) (lf 9076689887159191650340) (lf 909417) (lf 909417))) (node (node (lf 112711552868493) (lf 105563585773603) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 7084324430306089467934) (lf 12282388627) (lf 12282388627)) (node (lf 7986536471) (lf 91269867438118) (lf 7986536471) (lf 7986536471)) (node (lf 1144050661371822310) (lf 1108019656671527000) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 117108525670533) (lf 954870336271843392) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548467) (lf 9150404810258172526636) (lf 1548467) (lf 1548467)) (node (lf 1585320401457315920) (lf 1130534361642156102) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9445881521099197104318)) (node (node (lf 1400995) (lf 954858788178526254) (lf 1400995) (lf 1400995)) (node (lf 55530505150469) (lf 9371954907919625748556) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040911047) (lf 936823494652919816) (lf 16040911047) (lf 16040911047)) (lf 3211577))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 7315234853) (lf 1116988375569465390) (lf 7315234853) (lf 7315234853)) (node (lf 1071978771065159878) (lf 936833944576983060) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 68727329415253) (lf 1044926379994841126) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1215997189164187654) (lf 139651064234110) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702322573461) (lf 9298023791147809767454) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810635) (lf 1107976778201088038) (lf 1810635) (lf 1810635)) (lf 66527500640313)) (node (node (lf 819742003734659206) (lf 92369446895656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575925) (lf 7822230230848925761582) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 1130538760359821392) (lf 1925351) (lf 1925351)) (lf 3162371)) (node (node (lf 8412526040113757855906) (lf 1008906381753581622) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630343) (lf 891797947497889800) (lf 1630343) (lf 1630343)) (node (lf 1925227) (lf 7674584201973245181964) (lf 1925227) (lf 1925227)) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1135030261064368224) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167996939) (lf 698139315498287116) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639725) (lf 8560027923010472411158) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342520453) (lf 112159850332227) (lf 11342520453) (lf 11342520453)) (node (lf 25841409253391) (lf 1135012669683630144) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309199059) (lf 137998776336406) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 140753461166136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731940489) (lf 918841537642201128) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 7084369471799921393704) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 135250333057080) (lf 15101305037) (lf 15101305037)) (lf 2056435)) (node (node (lf 10551960965571011592206) (lf 1008893187614048286) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 9297978767246163886132) (lf 4228309023) (lf 4228309023)) (node (lf 107598678076773038304034852) (lf 1108013062084804712) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999397) (lf 1144001177240715294) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827885064449117683724) (lf 1098963530625744908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735087) (lf 747687701855387684) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797121270128132100) (lf 107213659275304) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 532527) (lf 1144052854287220860) (lf 532527) (lf 532527)) (node (lf 134704470204565) (lf 1130517866685792292) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800691) (lf 1062963868517204048) (lf 8523800691) (lf 8523800691))) (node (node (lf 12147925139) (lf 1116987273641484332) (lf 12147925139) (lf 12147925139)) (node (lf 66524816023593) (lf 9298275998224501112872) (lf 66524816023593) (lf 66524816023593)) (node (lf 8523603999) (lf 1107993270875504708) (lf 8523603999) (lf 8523603999)) (lf 9335178535360133824700)) (node (node (lf 1843357) (lf 819749699845537836) (lf 1843357) (lf 1843357)) (node (lf 140750441922748) (lf 8265060184905422045248) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986864231) (lf 1130538762775740532) (lf 7986864231) (lf 7986864231)) (lf 3162407))) (node (node (node (lf 1543626759) (lf 3539321) (lf 1543626759) (lf 1543626759)) (node (lf 7181033515) (lf 918828892453175340) (lf 7181033515) (lf 7181033515)) (node (lf 8707854109071898083468) (lf 1130534357884059662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893009) (lf 8781587017975575740452) (lf 893009) (lf 893009))) (node (node (lf 112711552966797) (lf 112160655638595) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 6715398556030482104350) (lf 1482805) (lf 1482805)) (node (lf 12618104422855913029654) (lf 891803996086911014) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 1144050661371723958) (lf 9076897090125446414440) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1237015) (lf 1008918473160097859) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 7822284272944942678060) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 140750777180230) (lf 843877) (lf 843877)) (lf 141304359002305)) (node (node (lf 55528894275589) (lf 1144009972528431150) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940565910645915652) (lf 698134917183275016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 891787498916200456) (lf 15503777959) (lf 15503777959)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 86871082819614) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 864790094971142196) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978771065127054) (lf 1130531059751780372) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 66528305913909) (lf 9076861025044543668262) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956871) (lf 783713199668355102) (lf 9731956871) (lf 9731956871)) (node (lf 846776247694688404) (lf 9298167906335885885470) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827019) (lf 107762541953080) (lf 1827019) (lf 1827019)) (lf 13872496542763149099064)) (node (node (lf 1220745) (lf 100066028290102) (lf 1220745) (lf 1220745)) (node (lf 8389107765) (lf 7822239238048180518958) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 129752774836312) (lf 1925315) (lf 1925315)) (lf 3227907)) (node (node (lf 1368103) (lf 918839886764146752) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 1130517864806744072) (lf 13356277897) (lf 13356277897)) (node (lf 15906726091) (lf 9076861010750892507148) (lf 15906726091) (lf 15906726091)) (lf 3293511))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 90119) (lf 90119)) (node (lf 100617059377319) (lf 1144019868133081152) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027366537) (lf 1062934733338279944) (lf 14027366537) (lf 14027366537)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613))) (node (node (lf 1188972292462395396) (lf 94567664214060) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812884109) (lf 864791194482769974) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712333) (lf 1130538756333289492) (lf 1712333) (lf 1712333)) (node (lf 136905641320629) (lf 140750776483896) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 96217938911367) (lf 1134993975838007326) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319459988) (lf 7084324435803647606824) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728667) (lf 138002668585016) (lf 1728667) (lf 1728667)) (lf 1153058410315284712)) (node (node (lf 1269907) (lf 136349912006776) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 8265006131814288850990) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 135250333057112) (lf 1876069) (lf 1876069)) (lf 3416479))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 756691609286148126) (lf 31338833174565) (lf 31338833174565)) (node (lf 1925323) (lf 85221546852364) (lf 1925323) (lf 1925323)) (node (lf 139104127393965) (lf 1107967979624529942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1138699) (lf 123158389719136) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 1135019266753396812) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 1130537656955863062) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298276040563618382004) (lf 1153051260133146692) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1543675923) (lf 1135014319756378152) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 7822284270745919422504) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832803997) (lf 1130517868833275972) (lf 14832803997) (lf 14832803997)) (lf 14020088513050675216444)) (node (node (lf 14966579351) (lf 783718703803252776) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 9298167918430513791028) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 1099008061853302892) (lf 16443613413) (lf 16443613413)) (lf 3277077))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 864783497901375528) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 747682759824424974) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 90165859516452) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049483) (lf 95667981148206) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369129474180087848) (lf 7822176178857304195102) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9003002017000365523092) (lf 1130533259848810532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672243) (lf 8781713142954398154832) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10537312389) (lf 918841538044854318) (lf 10537312389) (lf 10537312389)) (node (lf 499763) (lf 9150368781461153497132) (lf 499763) (lf 499763)) (node (lf 17114587295) (lf 108862053744710) (lf 17114587295) (lf 17114587295)) (lf 115457101795695841518534718)) (node (node (lf 1008911880251736208) (lf 1116987275252531244) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1614019) (lf 9371900858127027437632) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 738665109437841416) (lf 6912794663) (lf 6912794663)) (lf 3211569))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 1144008873822109740) (lf 11745452171) (lf 11745452171)) (node (lf 16040681671) (lf 1130493676355878932) (lf 16040681671) (lf 16040681671)) (node (lf 16443662547) (lf 1098968476817227812) (lf 16443662547) (lf 16443662547))) (node (node (lf 7527046286980775231620) (lf 123158389817440) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33538930286613) (lf 7527082316872943042590) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549304248956297300) (lf 137999850078246) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 66528440393785)) (node (node (lf 10671546515) (lf 1008922877850550356) (lf 10671546515) (lf 10671546515)) (node (lf 1466523) (lf 8265060173910305767468) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 1130531063778312272) (lf 843811) (lf 843811)) (lf 141304224751809)) (node (node (lf 95119098552453) (lf 1008905282241953844) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295801989) (lf 1130493675550572552) (lf 14295801989) (lf 14295801989)) (node (lf 136904835915945) (lf 1107960283043397640) (lf 136904835915945) (lf 136904835915945)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 127005875314855) (lf 1135019265948090444) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362498449544) (lf 1098963530357309448) (lf 114362498449544) (lf 114362498449544)) (node (lf 8389501029) (lf 1044916484390191124) (lf 8389501029) (lf 8389501029))) (node (node (lf 11342520455) (lf 107214061830190) (lf 11342520455) (lf 11342520455)) (node (lf 1062952877763674252) (lf 1116992773615976502) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712273) (lf 85222217941014) (lf 1712273) (lf 1712273)) (node (lf 139104933028069) (lf 135247849783352) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6420178585566483398790) (lf 878296496611885096) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508503) (lf 9297933724652820332584) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 138004279394360) (lf 1810525) (lf 1810525)) (lf 140754200477928)) (node (node (lf 12684861581) (lf 774706006990356510) (lf 12684861581) (lf 12684861581)) (node (lf 16980091053) (lf 7822338317239982850094) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 17181925464) (lf 7047258149) (lf 7047258149)) (lf 3178761))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 819742004069449758) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 85221547114508) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135037413930401964) (lf 936831191771381782) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11476770955) (lf 138551552508028) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 1135023664799907924) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632900) (lf 90170355810340) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 1062958370959065158) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 878300894926897196) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 8265060171711282511912) (lf 66524279136309) (lf 66524279136309)) (node (lf 9298167940976408625308) (lf 1130531062973005892) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224653501)) (node (node (lf 1302673) (lf 954855489643642920) (lf 1302673) (lf 1302673)) (node (lf 12819292319) (lf 9150449851752004452406) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 140753327317100) (lf 16443547813) (lf 16443547813)) (lf 3490079))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 1116985077034582056) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793800333) (lf 936833944174329870) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976937) (lf 8560172045895129923620) (lf 7449976937) (lf 7449976937))) (node (node (lf 112709673787525) (lf 100066027552803) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282405043) (lf 6420241643651337650206) (lf 12282405043) (lf 12282405043)) (node (lf 5973270551) (lf 1107975678689460260) (lf 5973270551) (lf 5973270551)) (node (lf 136905775440055) (lf 140753058463832) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14295408773) (lf 1116992771199623222) (lf 14295408773) (lf 14295408773)) (node (lf 1007679) (lf 7084369473998944649260) (lf 1007679) (lf 1007679)) (node (lf 12986944728738600517712) (lf 1062958374113345606) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9445881521099734106334)) (node (node (lf 417827) (lf 819750799357165614) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 9298276011418640646208) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 747672308692598792) (lf 15638257863) (lf 15638257863)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 918829991964803118) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 882790749048438804) (lf 14966907023) (lf 14966907023)) (node (lf 16309182643) (lf 9003056033251550101540) (lf 16309182643) (lf 16309182643))) (node (node (lf 25840603750407) (lf 138551552606332) (lf 25840603750407) (lf 25840603750407)) (node (lf 64324987297813) (lf 7822284265248361283614) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 1130533259983028262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528306077785)) (node (node (lf 12282159239) (lf 1144050657881211000) (lf 12282159239) (lf 12282159239)) (node (lf 2056347) (lf 9298167914032467279916) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 1130534362313244752) (lf 1990885) (lf 1990885)) (lf 1157564759124213952)) (node (node (lf 99517413499013) (lf 864791193677463606) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 137997836550152) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 1153051256106614792) (lf 15638241449) (lf 15638241449)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 1138823) (lf 1138823)) (node (lf 127005338427527) (lf 1135023663994601556) (lf 127005338427527) (lf 127005338427527)) (node (lf 127557309071496) (lf 140747891343368) (lf 127557309071496) (lf 127557309071496)) (node (lf 7315497005) (lf 7305649325995941199894) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731907717) (lf 105562780491840) (lf 9731907717) (lf 9731907717)) (node (lf 3154436111) (lf 954868684588482624) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 891797948437413910) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 140753058463800) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956873) (lf 819747494782369827) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 9371729708147047514152) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369941) (lf 138004682096696) (lf 8389369941) (lf 8389369941)) (lf 1007723)) (node (node (lf 121506572181645) (lf 864777999537930270) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 9298167915131978907694) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 1130534363923857512) (lf 7852564549) (lf 7852564549)) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (node (lf 2751766537) (lf 1008893188419354654) (lf 2751766537) (lf 2751766537)) (node (lf 59928551661581) (lf 1130533258238197772) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735147) (lf 9076843001849941131286) (lf 8523735147) (lf 8523735147))) (node (node (lf 7453250302387237781643) (lf 86871888125982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 385069) (lf 1144037461124431968) (lf 385069) (lf 385069)) (node (lf 117112149942421) (lf 891802896575283236) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827109511223) (lf 1153049061244076102) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46732801122309) (lf 954857689941966892) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737953542185) (lf 9298113868637915480104) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338079) (lf 1130534361507938372) (lf 6510338079) (lf 6510338079)) (lf 9445872513900345131196)) (node (node (lf 15101075615) (lf 1144006673993547816) (lf 15101075615) (lf 15101075615)) (node (lf 17114325151) (lf 8265060179407863906358) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 1130538762373087342) (lf 7986815079) (lf 7986815079)) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3342711) (lf 1543577607) (lf 1543577607)) (node (lf 1044928033423917192) (lf 810742501396086828) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707800064226900869260) (lf 1130531059349127182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909393) (lf 936838888352776228) (lf 909393) (lf 909393))) (node (node (lf 95118293049477) (lf 105564056289344) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308953267) (lf 7527046288075924013086) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856315781190) (lf 137999849816102) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 9372063017957968363702) (lf 140753863868504) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 117110136348821) (lf 1135014321366990912) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 9297978762848117375020) (lf 1548459) (lf 1548459)) (node (lf 1585320401323098192) (lf 1098987171132375110) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 9408965512754617893054)) (node (node (lf 1466531) (lf 1008901983707070510) (lf 1466531) (lf 1466531)) (node (lf 11953940565911115702338) (lf 9298276022413756923988) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040911015) (lf 74772696727560) (lf 16040911015) (lf 16040911015)) (lf 3277113))) (node (node (node (lf 11208417415) (lf 10940022928) (lf 11208417415) (lf 11208417415)) (node (lf 7315234829) (lf 1135002774078980142) (lf 7315234829) (lf 7315234829)) (node (lf 999913480043151502) (lf 85222083985428) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 68727329415221) (lf 140748628885542) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 96216999387275) (lf 878294296917508126) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915996881045) (lf 9371810767442782191646) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 1130538757541249062) (lf 2056413) (lf 2056413)) (lf 13872496543863466164312)) (node (node (lf 1237141) (lf 94568470151212) (lf 1237141) (lf 1237141)) (node (lf 4362575917) (lf 8264952088618760306734) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 140751448268880) (lf 1990887) (lf 1990887)) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 1116992772810670134) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777927) (lf 1130512367248523272) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 738667310608580620) (lf 7449976939) (lf 7449976939)) (lf 3162439)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1144037460319125600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328511995280900106) (lf 698140415009931276) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307900154029) (lf 9076536757075279380502) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11342585993) (lf 112163273441356) (lf 11342585993) (lf 11342585993)) (node (lf 96218744414351) (lf 1144019868938387520) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 1044920335768289302) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 1108019656671526968) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697043081) (lf 954855485616750627) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968320663) (lf 7527091329569755938856) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 138005219033144) (lf 16980386013) (lf 16980386013)) (lf 2056427)) (node (node (lf 10551960982613777399830) (lf 1116979578671136798) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 8265006135112823734324) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 1130538761970434152) (lf 15906709733) (lf 15906709733)) (lf 3326221))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 774711505353801768) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 1107970729880502284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718443) (lf 7674593222366639472676) (lf 17114718443) (lf 17114718443))) (node (node (lf 1207006484530044938) (lf 94568469520428) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 4362444841) (lf 6346436652957855711262) (lf 4362444841) (lf 4362444841)) (node (lf 1098999269653364932) (lf 90170356072484) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975260727) (lf 1107999865461997648) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14295408787) (lf 1135014320024813612) (lf 14295408787) (lf 14295408787)) (node (lf 11511308765289750364200) (lf 9372062974519473537064) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1843423) (lf 1130538759554515012) (lf 1843423) (lf 1843423)) (lf 2089087)) (node (node (lf 15101075613) (lf 864785696119324716) (lf 15101075613) (lf 15101075613)) (node (lf 565315) (lf 9298077853035035983936) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 140753998405750) (lf 7449927751) (lf 7449927751)) (lf 3227943))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 954857689472204844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730823) (lf 1098963530759962638) (lf 16040730823) (lf 16040730823)) (node (lf 860241) (lf 9002947946860493013028) (lf 860241) (lf 860241))) (node (node (lf 6346382602072256233604) (lf 112163273539660) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339638579221) (lf 7084333437505344225310) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288981) (lf 1130512369261789222) (lf 6510288981) (lf 6510288981)) (node (lf 1144050111280365750) (lf 1153056760107286632) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 30238650327059) (lf 1135019264605519939) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564843) (lf 8265006130714777223212) (lf 1564843) (lf 1564843)) (node (lf 942181) (lf 140754334302278) (lf 942181) (lf 942181)) (lf 141304358969569)) (node (node (lf 88253503491431971867082756) (lf 819754097892048948) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 698136016694919176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 9002902895471056437256) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 1122313) (lf 107212988088350) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 918833290499686452) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978770662473870) (lf 1062934734143586324) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727329169461) (lf 107758045659192) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745239183) (lf 878307491057238046) (lf 11745239183) (lf 11745239183)) (node (lf 1098981675319574692) (lf 9371954882630858309662) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056415) (lf 138001863180344) (lf 2056415) (lf 2056415)) (lf 141303956300021)) (node (node (lf 10067542152) (lf 105563586428992) (lf 10067542152) (lf 10067542152)) (node (lf 8389107757) (lf 9150404811357684154414) (lf 8389107757) (lf 8389107757)) (node (lf 1925283) (lf 138004547862616) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 56628003282983) (lf 954868683783176256) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638077639) (lf 85221278679048) (lf 15638077639) (lf 15638077639)) (node (lf 15906726059) (lf 7674584203072756809742) (lf 15906726059) (lf 15906726059)) (lf 3342663))))) (node (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (node (lf 96218610196615) (lf 954875280852942924) (lf 96218610196615) (lf 96218610196615)) (node (lf 15637979273) (lf 1130533257969762312) (lf 15637979273) (lf 15637979273)) (node (lf 8389501035) (lf 738671708655091732) (lf 8389501035) (lf 8389501035))) (node (node (lf 145138219294726) (lf 107213927612460) (lf 145138219294726) (lf 145138219294726)) (node (lf 846771849111306380) (lf 918834390011314230) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206733) (lf 738675561106538518) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576213) (lf 114355115524152) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671480967) (lf 1135014319085289502) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 7527046293573482151976) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 10402594872) (lf 2056395) (lf 2056395)) (lf 1153058410315284712)) (node (node (lf 1269899) (lf 138548935262332) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 9150449847353957941294) (lf 12685058205) (lf 12685058205)) (node (lf 7315726437) (lf 138005219033176) (lf 7315726437) (lf 7315726437)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 3825541159) (lf 774706007795662878) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 882790748511567884) (lf 1663115) (lf 1663115)) (node (lf 1135037413930598604) (lf 7674737329858134196246) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1006739467) (lf 136349106503747) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 1144026466008154188) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 1107970730551590934) (lf 48933972254741) (lf 48933972254741)) (node (lf 9150688575524852891828) (lf 936857580050448454) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10134659219) (lf 1144021519011135528) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 8265006128515753967656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353229) (lf 107762542116932) (lf 16980353229) (lf 16980353229)) (lf 14020088513050138345532)) (node (node (lf 8191210140077751713934) (lf 819747500822282280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 9371954894725486215220) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 1130537662727225452) (lf 15906676933) (lf 15906676933)) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 918826693429919784) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 85221681070094) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 1044925280483213348) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479093899) (lf 107214061928494) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466419) (lf 8264898036627138740254) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 1071946881670430756) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775538359) (lf 9076861048134287851600) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12147990677) (lf 918841538447507508) (lf 12147990677) (lf 12147990677)) (node (lf 499739) (lf 8264952087519248678956) (lf 499739) (lf 499739)) (node (lf 1843297) (lf 138001997561926) (lf 1843297) (lf 1843297)) (lf 141304358953199)) (node (node (lf 303139) (lf 1135001673762045996) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 9150593972437638709312) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118569510) (lf 7674584199774221926408) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 810743600907714606) (lf 15772016811) (lf 15772016811)) (node (lf 13624729743) (lf 747682760227078164) (lf 13624729743) (lf 13624729743)) (node (lf 16443662515) (lf 1107975676206186532) (lf 16443662515) (lf 16443662515))) (node (node (lf 7527046286980976582788) (lf 136349911810115) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339638464533) (lf 8264952079822667284510) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 1044926383417786406) (lf 778333) (lf 778333)) (lf 66528440295513)) (node (node (lf 12282159251) (lf 1117009268907638868) (lf 12282159251) (lf 12282159251)) (node (lf 2056371) (lf 9150539918246993887276) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 1062963871671484496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1157564759124410592)) (node (node (lf 125905692598437) (lf 1116991673299042356) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 747682759421771784) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257833) (lf 140746615881736) (lf 15638257833) (lf 15638257833)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 127004935774343) (lf 1144026465202847820) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044949476048404616) (lf 1130537656016338952) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7315693645) (lf 140747421188116) (lf 7315693645) (lf 7315693645))) (node (node (lf 1122439) (lf 107214598701110) (lf 1122439) (lf 1122439)) (node (lf 1062952877763625100) (lf 1135007172125491254) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206733) (lf 137998776074262) (lf 15101206733) (lf 15101206733)) (node (lf 139104933028053) (lf 17180590136) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 783718705078321192) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 6715398561528040243240) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 129752774836280) (lf 6510321749) (lf 6510321749)) (lf 140754200461544)) (node (node (lf 14832345229) (lf 783713206245113886) (lf 14832345229) (lf 14832345229)) (node (lf 16980091037) (lf 8265060175009817395246) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 1062977065811017832) (lf 7852630117) (lf 7852630117)) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999399) (lf 864778000343236638) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162629) (lf 1044920335097200652) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 9076734915458884042774) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624254603) (lf 139647641436227) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 1144030864054665300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762089264516544363790356) (lf 137999715598372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69827109511283) (lf 1098987168514900038) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 7748434236364146507923) (lf 864785697394393132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 9150503887250951602216) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 1062957274601717828) (lf 1826911) (lf 1826911)) (lf 139104664527069)) (node (node (lf 1581215) (lf 1008898685172187176) (lf 1581215) (lf 1581215)) (node (lf 17114325175) (lf 9298023804341949300790) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 140754334613612) (lf 15369543845) (lf 15369543845)) (lf 3522847))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919873962120) (lf 1134999475544096808) (lf 92919873962120) (lf 92919873962120)) (node (lf 130305886822541) (lf 85221681332238) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976913) (lf 7674737337554715590692) (lf 7449976913) (lf 7449976913))) (node (node (lf 95118293082253) (lf 100066027659318) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170899) (lf 6641602572536254922782) (lf 12148170899) (lf 12148170899)) (node (lf 7986683927) (lf 140748495478820) (lf 7986683927) (lf 7986683927)) (node (lf 140204310421687) (lf 1108015258624950360) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14295670933) (lf 1116999922186387510) (lf 14295670933) (lf 14295670933)) (node (lf 94905178124558540946620442) (lf 7822239236948668891180) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348696) (lf 1130533262130511942) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099734106302)) (node (node (lf 1351843) (lf 864786795630952494) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 9372081002112122585152) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 8560036922513145774088) (lf 15638257831) (lf 15638257831)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 7315234859) (lf 954858788983832622) (lf 7315234859) (lf 7315234859)) (node (lf 16040648847) (lf 1130511268542185492) (lf 16040648847) (lf 16040648847)) (node (lf 9224480056519836713138) (lf 1153049058962374692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961448981879698046982) (lf 139648916750462) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 99517816152213) (lf 8265006123018195828766) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 1071947981182058534) (lf 1827037) (lf 1827037)) (lf 66528306077753)) (node (node (lf 100615985488019) (lf 1144052856904466556) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 9371954890327439704108) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 1098992668690514000) (lf 1876163) (lf 1876163)) (lf 1157564758855778496)) (node (node (lf 125906229502117) (lf 918834389206007862) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229558381068294) (lf 882790748243132424) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16712016041) (lf 9076897037348888281096) (lf 16712016041) (lf 16712016041)) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3342681) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 1144030863249358932) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 140754333794312) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 7674584207470803320854) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11342520453) (lf 107215269789760) (lf 11342520453) (lf 11342520453)) (node (lf 7449468967) (lf 1008911880117026880) (lf 7449468967) (lf 7449468967)) (node (lf 696403) (lf 936833944711200790) (lf 696403) (lf 696403)) (node (lf 136905641074869) (lf 1108015258624950328) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697059465) (lf 864783498371137576) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418983) (lf 7822230227550390878248) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369933) (lf 134150821412920) (lf 8389369933) (lf 8389369933)) (lf 2072827)) (node (node (lf 8117414155484147122316) (lf 918821195066474526) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 9298276001523035996206) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 1099005862830047336) (lf 7852564517) (lf 7852564517)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3260771) (lf 4630814725) (lf 4630814725)) (node (lf 7046766629) (lf 1116979579476443166) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947140) (lf 1071941932861472780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 9076861016248450646038) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 107212988186654) (lf 1155085) (lf 1155085)) (node (lf 4362461225) (lf 1135043456009207928) (lf 4362461225) (lf 4362461225)) (node (lf 134705007206597) (lf 1130512369127571492) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147495) (lf 9076861042636729712710) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981059645083369476) (lf 954857684640227372) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 9150593959243499175976) (lf 66524816023605) (lf 66524816023605)) (node (lf 1040479) (lf 1098986071620747332) (lf 1040479) (lf 1040479)) (lf 9445872513900345000124)) (node (node (lf 1286289) (lf 783720902826508332) (lf 1286289) (lf 1286289)) (node (lf 1581121) (lf 9150539923744552026166) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 140753461534830) (lf 7047274567) (lf 7047274567)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 127554691580040) (lf 819749700650844204) (lf 127554691580040) (lf 127554691580040)) (node (lf 8707854109071898132620) (lf 1062934733740933134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 8560226089090658467876) (lf 7315726417) (lf 7315726417))) (node (node (lf 112710479093893) (lf 105563585798208) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308920467) (lf 8264916051025648255006) (lf 16308920467) (lf 16308920467)) (node (lf 12617996333166321254422) (lf 882796796832153638) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 1144050661371822262) (lf 8781713156148537688168) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 117110136283269) (lf 1144021520621748288) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548443) (lf 9371765739143089799212) (lf 1548443) (lf 1548443)) (node (lf 17248821457) (lf 1107994370387132486) (lf 17248821457) (lf 17248821457)) (lf 141304359002361)) (node (node (lf 1351717) (lf 1116988374764159022) (lf 1351717) (lf 1351717)) (node (lf 11953868503918561476612) (lf 9372062998708729348180) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577781959) (lf 1044909887320424456) (lf 16577781959) (lf 16577781959)) (lf 3309881))) (node (node (node (lf 13355901063) (lf 10470162499) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 1144009973333737518) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071971074081079438) (lf 137998642118676) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 68727597867093) (lf 140748629147686) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956875) (lf 774706001822973982) (lf 9731956875) (lf 9731956875)) (node (lf 134702859460773) (lf 8265060166213724373022) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 140748629696550) (lf 1810587) (lf 1810587)) (lf 13872496543863466033208)) (node (node (lf 10134659209) (lf 95667981778990) (lf 10134659209) (lf 10134659209)) (node (lf 8389140541) (lf 7084369475098456277038) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 127553751547992) (lf 1892547) (lf 1892547)) (lf 3195139)) (node (node (lf 8412526037914533249156) (lf 1135007171320184886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027382981) (lf 936833943771676680) (lf 14027382981) (lf 14027382981)) (node (lf 109412288176133265261412394) (lf 76971719983116) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3211591)))) (node (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1135043455203901560) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679563) (lf 738675560435449868) (lf 1679563) (lf 1679563)) (node (lf 139104127590605) (lf 891795194289520662) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187977) (lf 116557896908867) (lf 1187977) (lf 1187977)) (node (lf 131403384971431) (lf 954875281658249292) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 1130531059885998102) (lf 16309182611) (lf 16309182611)) (node (lf 134705544077493) (lf 1153035866970128452) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14026940557) (lf 954870334661230632) (lf 14026940557) (lf 14026940557)) (node (lf 855784546461073558) (lf 7822239234749645635624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101304989) (lf 891820488761327684) (lf 15101304989) (lf 15101304989)) (lf 2072701)) (node (node (lf 10551960982613777399822) (lf 1134993977180651550) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 9371810779537410097204) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 140754334580840) (lf 16443580645) (lf 16443580645)) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (node (lf 3825541129) (lf 783718704608559144) (lf 3825541129) (lf 3825541129)) (node (lf 100344827939109294114897932) (lf 140747891376140) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 8560036937906308562980) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1207006484530044932) (lf 107213927710764) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 368681) (lf 6420223629252828135454) (lf 368681) (lf 368681)) (node (lf 990909030104334484) (lf 1044925283906158628) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523800679) (lf 140751447720016) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516339626131) (lf 1144021519279570988) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511308769138242404392) (lf 9372080988917983051816) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 17114603743) (lf 140750642962500) (lf 17114603743) (lf 17114603743)) (lf 14093884496544902529118)) (node (node (lf 1581201) (lf 918828891647868972) (lf 1581201) (lf 1581201)) (node (lf 581699) (lf 8265096213702441074752) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 630578720528236552) (lf 7449927719) (lf 7449927719)) (lf 3309863))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 1008900885000749100) (lf 11745468587) (lf 11745468587)) (node (lf 14027382927) (lf 1107970730014720014) (lf 14027382927) (lf 14027382927)) (node (lf 1657385143260479568) (lf 9076734923155465437220) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7526974222789667537028) (lf 116558702215235) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325255864371) (lf 7527055295275178770462) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120901717) (lf 936839992360697894) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 9076870070726705397868) (lf 2039929) (lf 2039929))) (node (node (lf 2080563219) (lf 1135019269370642508) (lf 2080563219) (lf 2080563219)) (node (lf 1564827) (lf 9150449846254446313516) (lf 1564827) (lf 1564827)) (node (lf 827459) (lf 114359611883600) (lf 827459) (lf 827459)) (lf 141304358969537)) (node (node (lf 88255274378863047984037892) (lf 864790094165835828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295867589) (lf 698139315229851656) (lf 14295867589) (lf 14295867589)) (node (lf 8121032745) (lf 936823495189987336) (lf 8121032745) (lf 8121032745)) (lf 3375425))) (node (node (node (lf 1188972292462395396) (lf 92369916657704) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103915460010125) (lf 1008905283047260212) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1130533258775068692) (lf 1712209) (lf 1712209)) (node (lf 112434528969722038816768052) (lf 1044942872669356088) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 96217938911371) (lf 918841536971112478) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319574676) (lf 6420241649148895789096) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826971) (lf 108862053597240) (lf 1826971) (lf 1826971)) (lf 136905775554793)) (node (node (lf 253979) (lf 112160656195660) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 9371765740242601426990) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 130852286480472) (lf 1990851) (lf 1990851)) (lf 3326211)) (node (node (lf 88858040197222780681601030) (lf 1008911879311720512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027382921) (lf 137997836812296) (lf 14027382921) (lf 14027382921)) (node (lf 16040943819) (lf 140747018272782) (lf 16040943819) (lf 16040943819)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p31729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef401583db07b2129c04484a3086a38143ca8df3024e208402187d700420cf405682db06de064c0ac5051860e395402a80870f1e1e5442f88210fd61f5c19e82db20964124827c6ff1cba0fe4725904d8056405a825ce5507f2392c1de86db2093133c72f46db80560f6c80b84a31cba167c36d50139caa1b7c37586f11cbe39743318e610b9a404c369504787f2392a187c1c90b860c3c101421f843e395a822c1c90b8a080a821c865104a1532809c74720253ef60e483091f7a021a820c295040140fe0e485c504060c1c36c503d9c9e40ee72a84cb1cbd087e727821f1c7a40e602c8087206f1e5c81ac7dd0ffa3f22809c6511cb5087e7278e550996397c2e781d100fa40c470b831d043a404c10f502187b6129c81050338e023982818ce4f205f133472a502d8f1a0212815c8210f7d40a62bc864aa04f161c2f050258bc23f1c7d28840a047009c810c1751c09407e14b8200a03b1ca480dc629203315e43505017877a165425283daa0270814110840d082617bc6e383f91c9e404c72d8e4f00b2021c2de8059202b1e5c3ee87fd1f8d404e72a84cb1cbe1b5c3a38e60a023198c2d58582a01f05ec702500d894e0f6a805c4cf1ca9402602181891fb540061879000a00f3fec02c8845200b0214193c8210f290c96192835b064d3e660e38f98a0071a841688630a003072480047bd8f7a1e8e42987a2a00316e40308202860b07a40ab8301860a0d4c1804fff82fe1c4c29983a30e823bb40ce4f3380f23cca7fec1490a4a13027a1c3b31e853dee27a84ef075e1d42355c6cb1ef507c60e7804503e11a9620f84748c631aac2b686a48c5b18c42b5862c9ff716dc2f04ff98b5e07e27fbc4b50a153fd605580dc9fe70eac18f4ff18b0200827f7c5a7089e18c27f6c7dd108d3fae2d38f1a84ef21743fa8fc683bf071c017827703bd3fa60aa82fe9fcf02ac0864fe58156038236dc6630d4d1b5e36b85750db53f8e2ec821e9fc30e9c7a44fdf878a146428d83ea9fbb0c4c43787cf90b21f3a36ac5d10e8e1b527edc0ab01bd3f660c3818101bd3f5e24d866e9fab074c13080209fa71d1c3254fd19f8e21a40434fcf80b23eca7e6c30b04053f2e00c85829f9317147e3c3bf07dd3a7674e86ef0dda3a3274ece9d0de63b4a428c84b10a13f16166836e9f871b943718e889f830d5c1b482869f7f07442ea85829f7b080c7ddc7e50f1919e633c89e90cee278a33cc6790cf628527dcc0830f671ecc7dbc85f0f1d1f1e42987c69f6b1f944204fb3877e0fbc7d8c08310d31fd442e878c901321a443588089f5f097c1534fad9a320b9c6414fab8c92043423a48638b061c6c334850a90af17242f8478590c61e14412854e8f0f1e1c42b4fa98a261c827d3c3bd07b13e9642e87f49f4713dc28484529f43071c0ef47238e221c8a390c7110e413e7e388837b0e453e6e38d8f9a9f3b0ef42c583d89f3719942854f9985ce163401981e09f2f162c2f047d1867a1eec42e87d09f2b097c058810c9f271a7439b40e78a8a0ed43a940e381c600340734f918a420f7c2294f8f87521c64362875f0ea1185e34c86870b0513ae1be86170e4d10fe415882d0fc510ee21d84eb087d3e3638b85230d1e1cea7c5c3a90ea5136626c880f901e1eaa39cc5270e713e26212871d0a8218f43a9835d0c053e1e38b87370e72198c2d285828ef31e3c3bbc0090ef21dda7c2c7190d8a1d4427c866e9f0715443a18f819dd6208a7bfc3b30ea93df62c681de9ef70ebc3a744b7896612dc2854f798a8e07127aec0b1053a0432003c00700023d727bbc2d506dd3dd629084569ee71a5c3854f71859a0c827b7c389071a07e23aac7190ea93db642587d49ed30f147b44f6b878a073c02680209ed312141f54f678a42142a7b2c37f03893d8e62d8c590a153d867af88428fe320843f84f5f90be1eca3dcc12906dd1e063c087b8816b061c05a4f5d8b16178478f83da97470bac5d14f3d8a36107c79e4f5b85e216b433386a89eaf117c7ab4f51803a05ca3d3cf510f4d3d6631982ac8f171e9c3c588230aa13d5e22e82ac9eab176410e4f5383a2087a7a8c86b10453d3e09e814d00413d362bc86a29e97042c7a4c25f05593d1e29084be9e8b3cbc2a84f438e32150432487529e8307442ed821e9e7f146c79ec48f08a53cee3f6879b90a61e6a79cc7ef0f4b212c3d24f378e2e1ce279ac85f0fd53cce2ed821c9e63208c406c86b10193cbe7798824902320b4408480f8f0e203a793cf2715ea06e451d4f27835e3c9a796c7f110421eda795c52708b13ca61c08f0e9e4f06a454e4f2584be3c1a791c5ef0e191d3e38c874e9e43001c000858b07b2178478fc7eb10be210a78ec67906f61c9278dc5f90c513c6612f82a89e2f097c31181e705113c56775886086530ca4789c36305613c460e981d506dd3c3e12f828c9e1b108c2854f0b8e2e0e34312873a9e1320c41dc4f0783c60e141434f0587920f2c2854f0389be125c2584f01892e136277fc3e900413bf61668efb84be0e141b748319de61f823f2c85d0f751e263c487e48eeb1dd441885669df30ecc1d387689def049c0104ef583d20952779c86510c53bc63ef8eef90d61e9a776c8710f5b20b43d64eeb90d621a2774c38505113b9e434886b0fbd15560bf8535072e06722a9c55509ce154a772c42508e5) (ReplayFast.packedGroup 6 0x41ac81180848e5b01543cf8e3d0e5a402c72f479f80aa021c12190708e5b175c0438cbb19720744799807904360a44423878d10ba1e7c3298e5b1cc20a9414f86411bfa0c5c32c80f31cb2029c2d3872d1be6113c3134847810e1e5612180008e57021c2ee8e55082a371c72186f304b20fbc702817d00ee1cac02b80531c7a37f40e885db04360a94832472b80ee009c0438243197632e404287970f2a1e343ee882110ba211c3df87d70f3e194c72d85d308de37f48378e3d03a23ccc10d906d060e0c6418a8291053e397c19e80f306de16d473082eb014e409c72e8df31cb21cac1428feea0e316e47de501f8392407a836c1d1063a3cca835c0870b721e5441087bf20da41aa837c5b9208141b6043846f20c941ae8208dfca08712bc3fad04310150fbe7278dc700b2021c2db83bf0fea0fba834c5fb0a15419e2fc87290c4d41963298e5a9fdb3fb43cb50638c923dfa3fac087048615862b087f4a0c30f6404247bb8f7621748164f8388da142a27dc5331f0511ee20f850a88ef11dc27d847a8fa308b418587d1102940be079884b90ba1e7a3ecc86b0fb20d3a3eac7d510961e4a043c087205e01e40398dfd00da371c03b80511c7a390c1168e170612417e0e4829500023eec0ff502fa05e021a82ec125094e00d409b5041839208a4820505b8a7a156282cc6630da5415e1148084a07b1fe40c9502f9c9e40f4034902ea0ab1674801505385d612ac09b503d9b8e393c028903d00ea38f40ba8e43045a3814818c02710a9395e7028e431cba0c0417584ab162d2e8e72a8e4b1c0a129c7218e5d0602130c5d14087810e371c72b84012061411e0e88f32898f1ef407944c3898613c4263494d80ca253440a503d9c9e40be8178e16a063021c8188dc6a0673f1c3fcc0f30f461fe2818d031206540ee2e585f0a06b0d8c153503382f2385a815c30904053f3620f8478902b07247e647eb8fd6129c42f881509c9404e81587fa9f6f01640424fb18b823f1a77cc44d0886142a4a6d0350f8121567d88fc8832716f47e340879cae064c7db80868e63173c2f846c38f76158642e855f8f1a0002043c0870abe393c1fc8e611c961c0c2ca8e5c8abf40ec8198086867f01647e340898d8a160a043c5610ab640f40438585129a40f472a85cd0e62390c000879510421f5c3cb87dd10aa397c375855f197632e42f883f91c96165472e833f060e3d040448e608abb199c1b74089805600043cb87dd102e1e3c42f87eb0e52022477c84a307ae139421485470c4e1d9c2fc85410ea90cfe2ae855b0d860cfc39e83b71cc21ca43b447318ab640f42b08731010f38f402b80868e6300043c7885f0fd607442c2894d207a39542e683c7197632e41fc8e4b0056165472e86630b0617f43989013062f0c5c18d836e8e6316142af87310d461a841c284a30c5a10a41eb503f8ab63f3a81ece4f00b2156c7e8494d9cb2164472583f91c9e25342e5903c929b016472c858f1cba395400084cb1cbe198c3ca88210f7e40fc266894d1c79064e7db81929067217c4198566a06f167411085f0843b074410e4fb7847e390a36dc059206e020210fc01d01c9064e72b8193043e395436d80010f1e217c3f583f91c9600ac73083bd07b612943818e5c8db71b6c7214087810e1e5441087bf1f6d407672d846f1bf91b6e36d8e5f00021e5441087bf203a38f4810c1c900ae3f362e18fcca03b3954000878f10be1fac36d8e5f0dd617342ce8cbb1972074481083071e8208741fc8e4b077a00ac80b83db1cba128c0448e60a00717e43154089a0a64074394828504fa400c77c836e8003021c0008088a0431e3c3ca885f10421fac3eb833d05b640841fc83bd1c9540861fc8e4b0056405c1ed8e5d0946398439486308db7395436d8e3d00ae021c3c7879510be20843f587bf0fae390c810905500ae072419e820305b6158c82346db9c86395436d800100aa022470b878f063a217c3f590128db73954043878f10be1fac82a90131caa021c3ca88210fae1e3c42f87eb060e0cf416d83f91c960ef436d50558b3a1bc47308e5d209e128c1fc8e4b077a00ac1ed5053a03a1ca412f8f070c614146136862aa0334064313504f8cc61ca4350494d8db20c7470b41939cae087c0c98e3d129a390a7dbc2011f6e0a5c72d4fb788de0a546fe494d80ae3954043878f0f2a217c41087eb0f7e25347db830b209e397a7dbc1c90406170c8198e5e929b414472a8057010e1e3c42f87eb0f2a20843df8fb70fae253418590131cbd253602b81c90406253419e85c305b60fe472f86db1c95414672a8057010e1e3c42f87eb0f2a20843df8fb70fae07241838203067a158c2e182db1cbe413c823c6db208d3ede02b86df0dd61bc47308e5f1cba198c7db9021860e404a7dbc1c90b9a080c2df8e5b0dab1d1c36941939c86074472c81931e821b547db8e171caa0fe4725802b01121e3c42f87eb077a40827dbc1931caa0154043878f10be1fac7308fb7061a397c3809012a097099c1b750138b9a1b641fc86631c96413472e4fb783a2064c7998055010e1e5441087d70f1e217c3f5833d05b617bc82546d59caa17341e38cbb0dbe1bac3788e611cbe39742cf86630daa160c13384250c05064e72a81d1078e0c1c80990511c2e0c5418c90470056064c04483d99f6e1faa0c9ccbb1972)) (q (ReplayFast.packedGroup 6 0x166478e50b98b7a42de0128fcea16b053c17f44218842180a859c2cd064542c6253908aa05740ac3c64ee38e063b8a857c0831f760802856c7fb1f8d37f66fe8ee0a15701d484250a98bb6086a853c025214521a64348fc6a147014c85150a59d2e422411f8deaa147064c434c869010142868158e7aa13f00bc1388fa0a13b00d417381e080c7018c812509b8b5a07da7b0c03703c23d847fd5099859a0eac1915097870a3c3a84ac5a303e9424e01b859921220b9c3c0c7f30f020782848c4a707b542260bc9088a0fb1974329907d1d8d423e2668eb6a11b0b4c1915087a10e3b62845c5991f423cb41ed5089a1123adc20083ff1db2197476350899d9e133471b50878ca63b7a842c5cf0b46420e10e821b03ee3bf40fa50818b5e07da83fc5af03e941f622e8ede88b716e4118820088ab1154279845aa0f7171403282970f81413e01a904e9c3b286426e8a12909f0a944274e199c32133470e50798d02160a13ec8230a9d09ae13e85fd04d541de1d283baa0eb153c3c188248ff3017c0c982990ff141ce16682faa0e30b547a0506f84ce160a836c65d010d41ae27c850108f1419627f850908e9418e25d83eaa04b16dc2c590249ca7150c0d3426b815a09aa70ace531c293cee2c880a7006209d405d8f3b1f4d417e2e4859d0be1413e25383d6a0931c0c7c55023883e11426e3c3af06dd01860308dc68fd71fac81150458cd21b52820c6630dfa1b52815cfa51e1520862fc8820a037050c09750138b121bbc2f0486b806221aa808c59507b5399e14a82008f7b0a543de44c7898e07fa70ec4d31ccd386670c84cb1c39403e1848cb8a017172c37f90589ff307440104fd785a604ba429c8531c8e08ac71d4fc98ab63e9a7e1c41f08a5394e26684cf1ca53ef62d3900c9f3315140d34f93884602d27beccb5196e142a194c3ab06513c762188fa69cd7109c23c4e5980ba0a542dc82009c7f197432a8e6a99733c2c8098f5c85bb0b741a7486b88623e72432c70f0cc61c3242fc05f10b11f063e08f0a90bb13e4280847490b33c2c2e282950f811ef607987bd04011f063fe87c10401214e12082271c7d213e2ea821a907b13bc41e48498a7a1a9241fc6f31e3d20f6279847490773c1472c48398bb21b4a41bc22920bd20d61168fbc905b16e480547d180ae1f42415c057208120861e29010903f1b847e1481d838e3df2275c71109d5206e38b8f92833f05fc0cf41dd838e07720f0c1c703c10f561de83d487af0ef41eb43dd877a0f720d0c17f034106760bf819c833705fc0cd41ff839207fa100c1c904011d1638987448e831c4c3a0473f8e261cfa40cc7111e391c9638887248e4f1c4439347438e261d0a3f3c6fd19711ebe3f387ae8f8720b43e147dd905a20aa3bfc7dd0efd1e763ee879c8f2f1f743cb477d90421df23fdc8210ff5166e427859a900b213c40245c790b2171a3c1c8650f050d3e432834e9007219440145f790d617da3e5c86b0f951f3643587cc8ef7214c3bd480790a6201a165c85f0595097642f825c8f33217c3cc477390ba1dca2fbc8490bed171e41f85c68b3720f42cd45679076159a400c8390acd1ffe41b85668fb720d42b344ed903e13b23e5c81909d91f0e40e84ec8f07206c276441d900210723bdc7ff08390d3e3ed834e85971f2c165425d8f86097201cc783007100263bd80088ee71dcc004477d8efa00223bfc77f00113e2e39485a520353dbe2bc86288327017c0c94f5d80ca41127aac1cf1ff13d0638d8fd683bf164c0ef4f0b80ca3f2239cc7170e71398611d8f989cb71c647c54e57839e3dba72ac0711eb904be0c2812e8cdf1c6c337426b83a609aa3a6c7190e991d4638c87508ea71c643a9421b83a2086a10cc1d10431065e0c0819683f3073c0fc41f7839e07da0f9c1cf03e507d60e781f4842f074410b43eb878a0faa301c71d0c051cde38b87368e6b1c5c39a47338e2e1cca16cc1d505b112861e584a0834f060c0d3473b8e2e1cea727c0751ea9392e2a0906281cf1c640734e4380f23d0270bc5271e152e8e1b1835d06410a3e0b28020810f02940bc808685170a2c1aa828e850b0a141b740879c86393c72a8e17014a028c1fd8e4b1cc2403c72d8ba32092392c0438e430482029437e817b0986395a5d1ce551c2e2e8c824500f810e090437980a50b663c7c8074ba3810e390c72a86f31cc202940bd8ba30cc61b52813c0a701e5408e01a8e5c9dfb0eac77e47c18fba1f026e3c22f1b8d40762118456a01b107c22b46d58ba21b52702c5d10e8e3812772c5f91dc9393e7278e55201a05e4052500d899a385a78fc0351f2e3c7c72e500b845e1ba440a8fb50bc13d560e8831d1ea93fde2a18fe3883e11ca799c4ad1cbf2094405c865101539761de858b201939667cd850b025a128271ec12b0a15381681486d2897312e47fb4dfd89560f6e1de83da9be7119428542038392080a6e3c1c90b7240aa65dc07503a20c747f14cb98b4a413a423c5b71f8d1cb600180828e5716243768ffa87df009c04240a587de0f1c0438dc70bba390c12c84150e56012c3968e1700ee049c052805700a638f46fe81d10bb6086c3cfc103004102960938077010e090c3cf8e5f014a38f4185905f0ca64072052c04b078e07442ed821b00420a440528103108e37f4817878c8f3f021c121906d1c7a) (ReplayFast.packedGroup 6 0x43e2880c25f01fa19241d982aca1ff213c19250fd83c60bea87dc63b0e8543e60608020a1ef03e40b950f583c6093a879c2cd05fd43c629d8e96a1df053c26047ab8f9e1eaa876c5d11f0d43ae7758742a1d3127409750e781f20a9a42dc78910b543963598740a1c7051c17f50e183c6437486fc729051143760f182fca1af19ec37b50c380e20082852c0d3051942262708552a05b0e8c3a08ef79dda067a770c36305113b6628a86770e493b3e78a87249d8f1f0c4384eb7874e0ab2751c6c10e813a5e1ce8e7b8d6a1d02408c81110e139c62d681f28d47169435185790c4d38de0ad86ad0645384610282a69bf7168c0f94deb8b32427a6d5c03f03e917b6119909e88d3167c80742e7a13a087e3d98000832b010c0ac8181032a142a093ced91b56049c852821f211237ac23483c507f23adc76785ed0f1e1e347af8fa51e163f1c73d855b099a074403882491c6e39c474b909f005207846fd82e70156011c77b8e108bdb429486b455f8b8a0802234d0891bd63a8c0158dab024e17bc2f68ed9214a087c2af8da908c611c423784691d8e3adc0418fcf0f1e156c2e28f351ebe3e9c1ed8e7b085210c425182491bf639c474b80ab1f42078485e909d04da0b6c7708e110d4e010c7cd819501c940467dc909e9dc7156c1004ed98abe087c8448ed91bd536ae10f855f211237ac6d58ed980b23b8a6d5c21f0abe3b8c8448deb1db2008c0158ea3004e38440128dfb202239c4093821f0abe42246d58da904ae01c405583c5039e0084095813d21a6113422184710a153b6676c85b7202a42948615011a11237ac76c902d1d6e16dc02c8029202142860148fb921a940b610f846f0abd049e10f855f08de42246f581271ce200a42af821f109e39ec02b90a5205a428475b5011a14a3eca807c5c90e0617c2093c55f043e049c771c46f1d6d39760159061202d215601383ef07b23972093d0891bd6049c70880270abe087c4278e7b00ae429442a4e0189564042093c55f1dc642246f5821f109e39ec02b90a51c02049c850878d201e0212850c55f043e213c850500f805600947518dfb01563daa771c21f00de01cc75b8e018abe087c4278e7b1c6e42948078e96909f01c442748378b721bcc7cb421f9d2e42246f58e0100a6087c73d8ee31c6e0c2441b4ee382ea3b8a867c15d0eed43163cb8000a11f009c848507d808a07d2771ce11211237ac74b821f1cf608b40138e0100a63b8c2ad807f0f1a1f9473341dd85ce0772771d0891bd63844013821f1cf63a5c1168e0100a601fc3c687e50f1e3cd47718ed91cce171475b8ecf21220fe47514ee39c22087c73d90891bd608c40138e0100a637f63dd8e58843f37f476c907d1c6e087c75183f9211e3b3a10fd0891bd63804029821f1dc23a5c8448deb005608fc861878f1e6a405c767421f9bfa3b647008e971dc6092473890c5211237ac0158e0100a637f476c80810f1e3cd47af8ee3049239c42cc8fa708523a5c11f909f1bf63e8413682e71c22087c0218015219d3b8e2af859f1dc5421612481f6843f37f476c8dab1b52087c2cc9084843f0b6c8448deb005638040298dfd1db202043c78f5f1e6a36ac6d483db1f4e128c2148ecf212238440218f831ce208d47d0826d0312087c0ac507d9bfa3b64700855f0baa01d474b907d043a092473890c505ce05d470850d98cce0b62862d0891bd608fc862507da11237ac6fe8ed91d2e08fc03a8e010abe014c6d58da9060e41f486c8e710b463e0c124802310ae01fc36f87931eda0cf286cd0891bd64316029802900fe1e3c3c68f5f1f4a07842ad85991d460fe4862507d9bfa3b6474b855f02ea384417582e71dc239c42cf82491dc73b8c42b4dfd9c0243646fe4e618b5e01348414dfda11237ac12180010f1e3cd42af85d51b5636a483e90dd004e398473880451bfa07dc0fa90e100f2437c2db8eb6a1c3086c77e821ca1bf42246f580791f9e3ada730d0891bd6090c000878f1ebe398474b50dda11237ac1218e1103121974763811f12e541f68448deb0486000419388450f1e3d7c6fd80a721aa39c486e8e1121b63b3c770872b20f943768448deb048600043c78f5f1bf6435473880251e6a157c2ea8dfd21ba437c1a8835d05460a3410d800b03e9437e8448deb1bf600946fe855f0baa437c751804d03ea0e1484b828d043608641b180750645437e2c583db094e3b3a86ecf35211237ac0128dfd0f3207cc05cc26d017137f62c285af0b5a37f475150db809216b417c81f6a1b3436483ed07d1d6d43668448deb0b6e380402990150442435e84480011bd543562c6909ea1a716bc02683eaa1a309c44d150cf83120392866c175064515ae2bc856b0d4d432e01290c980a6020a862cfc71d6d421e2148fa68abf157c8434edf8b3242422afcedf218a3adc852855f20f639ea2afd0c91d463b7c8628eb70b7a42246f5855f214a36ac6d48071219639c40148fcea19701347c150c99dbe431475b85bd211237ac85290c780563f3a842ce71008a3e0e124908488cf119c7c1501f8b7e407a817c18902223fd22afce01211237ac8528edf218e000c2af90891bd60a64029902ea18f42246f58edf00a64294861878d1f4a064c8628eb6a17b0ba485e50c59dbe0ff432a8ec6a187422403f8deaa18310a485fc5991f4d42f62cb81e0a177))) (q (q (ReplayFast.packedGroup 6 0x9de017835706d20a34443865104ed24c629a913a84ef42b428484f7186e331c498893d1812010422c8d33086a2c1c11b822304ed24f64988c37004608d44d181df0f6a1edc3cd893c9fdb10d4583493d864e24f408c90c918b124f649e8c369263164c61b80230442077c3da87b70f360c9c3f88931008230247f6893d9ad610cc49e4fed8442142427f84f70a0a432403f8f6300b2117c6a8493d8176001403f4931986e008c69988c7886a3e9a443c35706d20a342848185030213dc0c38f6b08b219446998c37086a09d452d427799de364c2e7821a822f3fb4000402f86ae0da41468185030e045c01781cf22ca008413b888704ea454a443c36903020d7c6d08887055233ac14b88c6910f09243298d8e84ef0d5c1b4828d005e061c0c281cf004213dc2848f6b08b2045c1af893104ee30cc6d08d2f0862221c6b3893d12520464156493d8532046462b427786ae0da414684f70a12061c0c2802f1ed611640e7802103ae045c1af915505523fe48b4402f822e0d5c1b4828d030a0d7c0c38277005e0aa40e88021215a060445f402fa15a06140c3892922d23fe46d08cc3052e00bc67581d1004215dc49e821b1b1e08848024ff9925224c4284818509fe061c219916f22d635ac2398297078e3fe466f516f8a12061427f81871256074401083c708f945ae0c38183091a04328b4cc3322a7194461b50ada15a454c6194277822e0d5c1b4828d0a1206141af84f7030e115c22c83c5004207441548277125624a4856916b186542b61388275198524ae4958299052a33ba495c50909fe13dc2828c45052e3d8a13bc18703061224086411786ae0da41468509030a0d7c27b81871256045c13b82a722d242b40e78f6b004211641e3916f1846306442f8c28a2df09d48b78928a15b0d7c1ab8369051a24ac13b82a7022e14240c284f7030e45ac13a90ad125200841e2845922df24c421a916d99ae0a54624516b9846306460f829504e624a2856c35706d20a3408b8275215a09d42468882a15b0d5c1b4828d022e09dc1af892b054e45a4485850909fe13dc22b8475126242b48b05169925645a413a82b9125145960c2818722c945a6110916a84ef045c1ab8369051a24ac28484f708c6115c13b822122d245ae61182230456307c84a8c2ea2d306140c38275126245842198f6b19be088c043427788de118c0c2818722d209d4498916108663dac66f8d41010e171403281df04ee1ec28b4c46322cf196c615516583ea073c2b78020a2c70e5c1dc4931830a061c4988933004145868b08433085e309a8b0cc2b086a348a8afd15f044608d45f3515f995208a45f1424d849a08dc1158ca8849b32fc1118ce6822f0d5c1b4828d125606140c38c3319d6045c01081cf198609c4111890b049a34bc8568d4d0b8a30cc0e78cc304e2242c01788831f9e028460250ad87f60fe4129424d86ae0da41468ceb039e330c1118c3304e2142427b83cd1bd611643d889310fca10c46b3824d08ba3532126c5c500ca093208bc35706d20a344958ceb1866142427b83c5078e11646978d4d006217140328117198609c42cc822312663e8421887b11ace1f94126ce6708c6315a08bcceb078e35342e283c51a5e00c42b781f50442045c6c7824d1f9e301208bc22119d60f1c6a680650b8a456c85680650b8a061c0c187bf1cb2080432e8c570522359c08b810ca2b7177412b492b8a12061427b818703a200841e283c70ade11644958c331a5e3534018915b198607d41108247049230146c7915d8b6e3f3a8adc3c51a5e00c413889330862359c49e8d8f200a08d42048c04a00b0f14697859904e200c41e38d4d121a092c8ac8c04927b221c1e38d4d046e207448687b701420c9c7db8c04925713dc28483c508b24554139893322b624ac27b8509078a1164139893322b6309c01b83c71852164c2b783570c2230fc49e873b201e08841258fa117b61edc02c9004a2b709cc2c9856f078e0f141ab84f7005e10d468f86591a56184469f893d0e76403c110824b17de456602c9010a2ab15bc1e2915504ea24cc21a8cb103ea09248abc6591a55455660f81f5049224ae32c8c2e925306140c3892b125200828a9c273183d206e2918389103539862ed80791cc145461028256a29f053c0be514d8b4e169425e514b8a263c2439351498e3a17fc285514783a60744153514584ca0ab28a1c6890d36160a8a0c5331cf63e042a7513f8aea15a43534e7b873a39ea89ec0d7032d44ee0cf91398f4e153a57ac5330a6a2bd2105c20b064944de1c78736a22314ac8885135828e0c02873c35506a2081c87351338b5a07e2898c207049d0abe32482ab855e0d74155512f840a0c92896c149097d44ae1028ba397460aa286bc33721ad44a62ee86f4a23714ec1d186c12235449e8238476a24b18ec891c3a30a761d0a890c427016940a62ba9028a23f145c393511d8cd2128288dc1630e8a3bb40d04f5981d23d6210bc075042d44662d481f2a22f1b2c3a8454b8a1e138c2a551158b5a16a439d4e7b8a6639ea889c4e3096144461c78f3689d7145c275510f826212ba886c6910e6d442e21380f7016944261088ff2a20f1df440050e58a6e4392882c3990e81440e1bd867d0e49202624b84df0d6612c44048740a1db14741c6853f0eb20ebc79b87510ea6186c87650f98196) (ReplayFast.packedGroup 6 0x194c7af8c09108617e408b86ed181a30543948628822f061c0c28f6b17c608dc2c68ffb1fe100161218795000a045c329865d1a66348c69f879b0f6b117468f479b89961cac69d90411a6d045e1218116800b090c0178369030a0d5c0c38f6b050e001408b8187030a3dac60f858d0ca63fec32e8c371852117461540058b4e00140c381851ed6169c329865d198e021c05dc44520050016012824304e2435485086530f6a1edc00280590f360c9c05d84290cba18ac62c85f91aa11e560178369030a0d5c0c386f30dda1b9c67d8f6b050e2c043ca8d169603090c61e8ccd2142194c02c80531b66355c2378c5e8f2b061c0c28f6b078a090c3ca87e7187e333c850865300ae33da3cac187030a3dac1218795187e2c0466747958e52169c1e28185030e18a4316857d1dfd16ce01785b30de62fac01785b31e761e52679cff90baa17446794ff99b6617646774f3b8056162c2dac78f1e6a137c1ed45b38b66090c79d878f064e3cd442285b51f2d3cee3ca85b298b331646158d6b219611bc6264c5988ba117c61b90cb18b116ce5f5858b030a060412085b30bc23c7c42188451e6a3d7c193800117b62f7c0188deb07b6405c5f184a3181a01246dec2f902b116ce12085b30b6e3cec3c78dbd00023fc65f9865d1fe13cee79a85b49b7b000460445b58b7216dc2da85b30b16177432e8f3b1b7a30245f98ff188ba2fda6dec02b209a3e9c1ed842909463edc6de8db108ba35ba6dec5a519ee36cc8338dbc99ef169433187e71b6e33dc7f6c5f91f7d3ede6ab8d5b0fce355279dc3c5078e104260dc115021918c6394836906ae3e2c3188b6383da0a1a5a5c185030e15fc7f84b0d84720212463c48b038917b6116808484ef129c595421f886226fa0f9c4ff08e9077e22f8c56805f077c01781f3180a00fc66182771a5e17b401190ad007a087c63e45ed8466343a10fd08b094e35ea0f9c1df06ae0da4146802f04ee34bc6198023043e330c02481f31b1e17b43e38d4d08de194c6d047c7848645722f6c1df06ae0da4146802f04ee34bc619821f198601240f98d8f048631f462b805310aa35ea0f9c1f3086b08fc68741f39a5e087c66185a300021e3c3c687931e6a3e947b684351a9a3c2c67582490b9e07cc10e82db1a1e164e183833d0dbe17c221acc7d1a5e35ec827843107fa359a10fc235043e37aa13bc023009a010402590ad1986301463e8235000208d43c78f5f03ba343a0efc02f06ae0da4146850909ee077c13b82750b26010422c8095086a17b48b089be8bdb10248ab443584ea10d44df4593805e077c1ab8369051a09dc2c9850909ee1f1c1e6843508b217b23e3cbef0806196460045ed805e077c1ab8369051a09dc13a8b0a8b27196c5fb44338bda2faa13bc50909ee2f6c020803f007a11648568659185e10248b08c1b184e13dc2828c2d097e129c5b141df84ee077c2198c2908ba459a219c1df005e161c011805901061e3c79a8f5f0f8e307c2c984328f8f06140c38f6b0092309c60d8591211e30b22c3c23f184910ce8568fa1183d077e13b802f08661f1c2c381df0cb2118c62941df80b2008c32c8f3b1a56013465f82351f72077a2c3c02308ba352412185870f1e118c8648c4a8b0f161c284818509fe13dc28281871e6a3d7c0ef8f7d1ed6231c68f4b07864e1f22580c21f21a9221e19380008f8f10cc32d86591ac510ce13b802f00461f1c2c98235213e1edc1938b011f6e08d42c9909f0f6e0c9c3da879b04ea008c03f800500a602ec219888696031f1c11a8593213e1edc1938277005e008c22e9011219601642318c4a910f31342378d408f8f09d4017802306ae0da41468509030a13dc28281870f8e221c1108b011ed601242d181e908b22c1c585843519f6335c02b807f0f1a1f9440a8d3b0cc61bfc25f86a69617060452d4b0789ee142422c835703021cec52d843519f634dc63682eb0c222d2a580c07d049d221e3e3827500fa09dc1ab8369051a221c8af89a31602167c8078cce96030d5c27b873b161a196c308808709222c1a443c277005e0d5c1b4828d0a12061427b81871ed601242d18dfb08b2221c13a8cd319f608a47f6488784ea0d5c1b2823f16011f1e13a8277005e0d5c1b4828d0a12061427b8365030e3fe411f88870f8e3dac02485a31bf61164580c2ff160e403c21a8d3e8f8f172410d8291043a213c11f827506ae0d946218001199e029c3c88469200a1f1c17e8b0b058a0cdc58048879ff209dc13a807d005e008c124888708c6196c04348879886221c05391530f1e1e6405d8435080632c28a9c23f00464322802c6df047e09d4011830700021e3c3c987991eda02ec21a8cb10096318c19e82eb199e1c0c6644ff99ff209246564ff984ee06140c3884f195a3dac6238cfb1e7710d479d488786ae0da4146850909ee115c0918087086626fa13bc277110e08fc3288d12910f00bc13b86511ff208cc6894277805e09dc443865118120104699488786ae0da4146850909ee0f3422c88870ca23fe6604803f198d221e1398651186e302421a8097160d09de1b4835f04ee0ab401780231ff2221c2c986510cb630dc6b5845f22b235427fcc36906be09dc1548357051a14240c284f7030e3dac22c8187030a3dac3288c371a6609d421a8b07049219646c9493d88be35aa443c651198d)) (q (ReplayFast.packedGroup 6 0x1e8e1fc81188867337c32a8cee823302ec0028369030a0d5c0c38c2f1802358c67382290caa364c08c8d2b1ed60a1c65f825304e21fdc4d141198caa364c02b8229004a10c4041878f0f1a3cd43f28fa70ab620ac62f40bb800a0464600843306d202ec1af845f055a313c6178c53014e364c14c8053004a03cc3d187912191313e11082292152339a219c005023230bc05d8d931a9216f4600802500b221a208cc0bb005e0da41ab835f0b3a10cc143811917b6302462e83fd17e6313c12482a90f3645ac5ee4c4f8be22ff42658c4f182131762e685cb1601046608c80bb118f0ff44634b11984633bc66d879b18892c1e012802b184d046622f818706ae0da4219828704da00bc2ce80bb03020d7c0c18119021a0a4415485cf0492122c2f881c5076e0eec3808b07047e3fe467f84cb1a352c1e0008b07058910ce2428432918f142427f847c8f6308a411f8cd28c5b18b415d82b5137918b631689b68cc33d34314462d8582273a219c8c7080610cc31682210cc22dca316c02f0c5a231c0c381850b3a18ac2bd857d0042008c201843301760da41af8b110f62012415483fd22d600043c78f3518ba309c63a8c3a98bb317463a8d331a3e429c6244c5d9aaa36c48538c5c98eb38048268c74962300bc4638187030a1674315857b0afa0084011840308662c446588cbd199200041ec904c96230ff46fd80010f1e3d7c85e8d371bd630ea463c02f0c5a0d5c0c0835f03061ca458881190776231a77fc5bd1f9d37ee5b98c2519fe33ec65680590b3240425b9c235169308fc6564b11805e16743158573080610cc05d836906be0ab45888221045208fc10d8cd296230da405d835f055a00bc31687290b3a18ac2b983571692086c4958aff07760b045884b4981760d7c27f802f0c5a1ca43a9900b06d202ec1af82ad005e18b40c381850b3a18ac2bd857d004215cc201836503062d24190824f02e601240be4b4986be0d943d88f53219a013a219c0bb005e2f6c21984850c5910ce5f78c090b3a0da41af84330f620aa42ce87b117ce0a5c60a872917d6073c5f784f70a0a30343308b49009207a45ef84c509560bac5b94b498b3a06140c380210af618ac248888c8cc30d5c1b28dfb0cc245923d8c35706ca173c12485f11bf64594348866180920bfa219cc0917c610cc2f9c23317d510ce2ce8be3086610a431585f30b3209c40e383bd1bd61ec460a86610eea16f41fe8bf28cc32fac5f1835706ca1ca460682fd0cc20ba4608870116921bc45fe44338b3210cc2cc803101e31edc3f88fa6817700bc0788eff017540160148025183d3bfe2ce848520051e6611a8dea817700bc07880bb000a30bc6008d2b004a15943cc8cbf1bd616643db83272022432c02c8efe8f3330043cc805900a63bfe6a48c5f88de314a3ccc5a9200610a42b280bb1a56020c3c78f351f4e156c22e8fcf1a9103c6002836906ae0a1c3cc8c5f185e15940c381851ed634ac1de80251dfe11746a4805901e2020c148878d08c6212c8138c529dff35dc6cd84cb08ba35222b2c23f1a1503c6012805901061e344258fa50f1e118c6298fcf1e16029c078856519ce1ddc65d815f1939317e3cc8eff18be11746168d451b0a00942e08fcf1ff308fc6834eff8b9200bc2fc835706d20a1c2d481cf09fe0d7c27b8c5f1dfe3fe43a88d17090a189c39b86810d22160c00990849ff314142e48187030a0d5c1b482871ed600bc2d481cf0bf213dc1b28703097a19bc2c1848d091622947f8c4dd11413cee24286269dff141427f85c9030e06147b585a90bf206041af84f706ca060c2f8824903ca078c190848502e6189c68b87510e5212f40ac817c9a2f0da41af864b08c60a9a62fc5c9005e17e41ab8369050e16a40c38185039e0d7c62f85f1049207940108463091a0a9c325888d0e8e0aec1dd889698bf00bc2fc835706d20a1c2d48187030a3dac284818106be13dc0c187010dfe0eec39b86271e7e12440e24799800a00bc1ab8369050e2f6c600845d0b9216a43cc8be7049217c45808c4f8e023052580cbfd16022fca3ccc79917e52c062658c108f8f089c5f547998b8a2ff42658c111602305205cc6531a6501fe3c7807e800b02e400286531afd045e3298d508173045c68b8c4f0f8e00940c381851ed600bc2d482430bf2317c3da858b08c6117462580a721961e3c79a87991f4e10a405c862a98bf045c68b8c4f18be1f1e0c381851ed6309c3298c3700561f1a627cd17022e194c6278c1f186e00a43e3c45d0f8e30a267bcc270177169c05d4c4f822e090c002802519ee313c65e4db38cba30aa68bc0050cba357a67bd15d0486177428484ff09ee14147be90a10ca6015c0298d5119b6312c12c884e989f090c850865300a635fc2378c4e8c5f15e43174c5f804a1f1a62cc50909fe11ca08bc1170ff3194c604479b814e1fe208bc1170b6709045f54117805e30542d98bef17b61e6c08b47f788de048a3cdc03108ba2fcc2db8b01182216dc2fc858b08c61e6c5ee86e100be30347e385a50e521fdc3138f35210d2c062fc85d10e8e118c3258bdd0522029c02f90328f37118c812805f17b91e5611b90d48b6700bc1b4818506ae061c7b582870ca630242fc85a70c56111408bc65d17ed00160178369030a0d5c0c385b3000a2f6c5f785a71ed60a1c5f1823721aa) (ReplayFast.packedGroup 6 0x30a41e38479184e008402084531289309e002835f06d20a9c0ab8c1f1846088c60c8295121e02744454aff8eae1cda494c92907da0d5c1b48157050e024c002802f15fe31645a4824d0302309c61dc09b012a25ca613c24d030a061c0108c2704e202863e080a11105309e32e8cbe969300bc1ab836902ae0a1c0029055080e3e8a57fcc23183e088c57f8fa30cba101c6174affa0f630dc4a2d055126b197461749298af60d5c1b48157050e00bc2b7850909ee0f1468d489d8a120fb40f94157800a14240c284ff030e073c01f8021078e11d40028187030a073c01f80210302045443c40bb878e00146148d1f0862227408a83c719b60da41af82a718960a544a24093800a06140c381571a820f1c04981cf007e0082049c0bb19be30ac002836906ae0d7c143808704e2088c08a82a7189a0a5457f8093125102ee0ab8d41017624361b4835f030e060c086846f0551055e0ab83ed000a142427f811508e91f060c2818712162434010415799be061c0c180bb021a0a4408c82271a0504662e280650f8102ee66f8c2b000a0da40c2835706be061c1538c4d052a22344458021007e0a1c0438271136d02061f68c58800b02ec0408bf70232350402c8c2718560014627850909fe11cc23a86db19be213c5a4822102ae021a040c02f000a02ec08c8c4f0a120da40c2835709fe061c0408429126a309c239847520aa0a1c7b58b49187610c468f8c5f8db6335a61dcc290db6308a613c185030e40147b58b06926b0204214800501760464627802f0a120da40c2835709fe061c5ed843117de3dac1438d74810300bc00280bb0232313c2ce8509030a13fc27b818701022f6c5f9893517c63dac2298bef006231642fc862708ea30543948c0d0b2a3e9c3f48fa51e162f9c5a4c249109d24d604085f306ae0da40eb828701022f6c138802f000a02ec08c8c4f030a061c49a8bdf18b241547d18db7078a012c010824f121524d608c80bb0a1213fc239835706d2075c1438bdb04e200bc00280bb0232313c2ce8509030a061c2fc90550c523e8c1e28f9107c62ff4010893509521e8e60a87291819020605d80050232313c0c28187010230a43d1823518be307a3d1c059030a061c3d18c1f1ed62c1c613881581061e3c79a903f1f4d1e8e02c802f06d20d5c0eb8029050e020c3c7878d1e6a3e9485f8c270caa30dc82a8db71e16308a040c00501760464627802f0a120da41ab84f7004a20540eb82350f460a1c04084531a3e415485c8d328103020440a835706d2075c1438b0b078a0d5c1b481d7050e02ec01780050232313c2ce8185030e0f8c01081d10afa18a461d8235004a336c6ad80570e5240442cb8d54902b02ec0028119189e00bc284836906ae13fc27b850518ea0a1c7be8b4900b2009485c8083198e1e3482a8fa51bf50f5e041878f0f1a3cd43f28fa707ae20542ca84a31f6d31d605d8119030e061462f4081817600bc0028119189e09c40408db119590206040878d1f4a1f94138826d017600bc0028119189e08fc63a8d5f217236c466390551bf73e8c6db8f0b195136de1e28185030e07441f180209b6309b4284818509fe13dc0c38f6b08a635d682a84729abf09c41368509030a060427b8187196a3dac22990551aa2407c66d8249148d31d605d8119030a061c02c8cb518bf3dac20640818232020402c8cff047e0002040c0250101313e6178c011a9206140c38c3b197e3dac2074c3b80b2009411a8157a07e404208cc0bb000a04646b181570caa364a0abc0bb0232055c20a47a3989e1e620abc005023230bc0c3818501760da41ab8f6b050e32fc138818108de048c4ba4119830e06141e3811903a2008405d802f06d20d5c2ce81570bf209dc12482870c560f8c7d146318d0219ba13bc59d078e17e47df850909ee0d94282904707f2417c36384530cde1a0431341578176055c6ba86551b6d055e62f8509017613dc1fc8453030e06141e3811903a20084011802f0a0a09dc6128c27185a08fc000878f1e6a405c61d87030e5218c43518157097d09de62f83f9005e16740c38185078e04640e880210046176c05d82771a46340c6af823f00021e3c79a8f5f202e1e646b780870e0609242f8427798be0fe40c38185078e04640e8802104ee1954699427784ee10c401186551a2608fc000878f1e6a42ec8278cc700923202219c53b205909de32a8d7e82331e8c05d843317ee2f6c08c802f0b3a0f1c284818509ee14140c38c750bf236c40e78f6b0042114c5f780490c5610c45ef81e517fa12fc13b4db1805e046463a85f901761674284836906ae13dc14383f91a37114c3154c758866317e05d8bf70caa30223d1c4330f8e2f9a219c7b1017604642e6802f0b3a0f1c2848369030a0d5c27b81870866308c02b87a308a62c1c61380830f1e1e3479a87e5203e30dc2fc862b0c4e0a1c61681cf202e00842c18c3b03ca1a0482f4c5d8caa348a3fbc7bb203d10ce05d81190b9a00bc2ce83c70a120da40c2835709ee0d9428281870f46114c21985f90c56189c14381cf0042160c0f2905f0d0219bc3808736886700941e38185030e1fdc0e78021009210cc02b80830f1e1e3479a87e5203e35ac6998c810862413c6bf47f7804a1fdc66f8cd7195237ac627cf2d21751fde012805701061e3c3c68f5f0fca407c6638deb1a65)))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c11084cd194201a4010856f05fe07da49ac06d1ace1ef460283ff1a9a16dc6bd88c31a5e343c379893518fa3c7c110822f099613346758da9128b393c65049358146436a3dec8c31a5e162c2ee81cf030a06040c3802b126a35341e38929004235ec3de805110aa31f4042878f1e6a0f6c82684a31b7a369249ac2430b6e01644618d2f00563eca461c06d1ace230c619811f03e5230e0368d67080a30142018d8f048601b46b38405180a00941fb8d4d00b2100c6c785b71f65080e1148295061243247dd81fe83e7011c2238fd882430da41ab8181030e037c0718045051101b61018121186601b423f836906ae0a2408d81f28407080c62b8c0500a601b46618029046a020c3c7878d1a1e3d7c7d290bd1b4a230c6a68fcf032617046d08da9208236b2461c06d1986301401482350406315c02980830f1a1f940908c331186011c1e2892919d639641fc8d8e925306140c381d100f20082461c06d198634bc2cc803708fe13dc28484510406315c0908c330302061c4948c0500a6230c04184c70f1e09b479a80e5008631f48478d7a92530da41ab8181030e00ec14480e4918701b411a8cc2906b0a240f944c78b3200dc7dc8fa0840701b40908c3308fe0da41ab8289022207ce284818109ee061c07180dd008e1142036c121186611fc284818509ee061c0e78045040633ac0368f6b004234bc22883c71fb235340f9810f180a00ac36d41f3824230cc0c3804508fe14240c2806d039e00841e381f280db01b423f850909fe11d40338c05040633ac0368d4d045240e2036c051040633ac036807300ee301462b8ca1098e34bc01582950452020c3c687e503fe0c2468744c787f219746c7420388fe142427f84c700e2080a2b1c2450001131e0908c33008a073c23f8509030a13fc0c38021078e11d40908c33030e011423f84f70a1206147b5845102bb04447ec4121816e057462b8563098e30140ae8c57016e00bc02b81fb00e601bc090456399d601c400244c782ba315c05b84c682bb057460280e908fe142405b84ff08ea01b4017415d81d211fc28480b709fe0574002820380f211d20aecceb045205720e4c00b005d0576053805319d60724650802521961e3414a815c839333ac01280530392432c3c7878d1e6a3e947858d4d106a1f9410183070ac520d62ad85b91b1e0fe478e8d2e8ac71e347d2818503063c2c6a6807702e507261148cea82bb072442587e5040207fc077856302ba1dca3e3c29513a11f0629d819e8f7b33ac1188d8e898f019c01742779ad6407c66f424d9aa2328c2668d7e848f3bc41dc421f80f242a20abc3b7038904866758ca11a9a343c2e28834808300140208bdd013701bc5f0807317e613345fe4041800a01045f9807900ee0d7c0748369054e2f9c14a809b17c22f9c1af836517d60c7c1138309161d026e0208bf30442001403c8be700ee2f6c053805117d60a545f08309098d01065fe800500822f9c03a84cd17c101063e380050b8a2f6c05380510f79001600280a30081024e02e87bc8083024c02081cf03a209340c088b88083001404c809b000a06140c38021008209041e38179191a33fc2668d068083010400281211101026e0028157184e026a0abc093185e0da41ab81cf002207441438cbf049a09c43e0409b812634ac04d800500820da40c2835709ee14140c3812102f635dc25f8c79094e228415f8021138200fc143409b800a01040908093185e00141b4818506ae061c4408021007e0a1c8688cbe8127010420480048083001401780410136055c0498d630496087a049c005008207440ab8185030e091c049803f004209dc1208d0284ef027c440409382ae091c002836906ae06041438093010e08dc61d87c0848f001402081d1184e00bc04d85f90a1213dc2298369030a0d5c0c38247050e025c010856f0c55055e002804103a2309c0ab82770442092c123865d1a5632fc218803104e21664078c0f11f4109de32e802f0082142427b800503a2309c229809b043e213c0ab8369030a0d5c0c38d2b086241941e38021007e0a1c65f82711615087e427850909fe087a0abc041013600bc28484ff02ae213c32e8c2f043f09dc23a4157800a010412589348177194c61b409b800a010405d850909fe11cc0e88185030e0f1c04d8020817702ec0ab8d6b0ca6358a0abc00500820744284818509fe061c0ab803f1185055e00280410176055c28484f703a2309c229836906ae0d7c1438c5921520ab449a892901fa087a494cc5d1a65230e010886b878e11ca0abc26d0f2a055c0494795807e45920abc93504e238fa05dc509000a13fc2008472812730ac1388086808300141b4835f030e060c02080930552306a049c0411252024c05d890d169219746a440bb8082045400240a18a1213fc27b8505185209c47be404186ae0da40ab8287012600140178945017624ac461824d18ea09c468d87950f6e1fc4020886b22d9010602080a1184d346e629829519cd31d665482951885230e28484ff20aa3e8c1fd847481770d7c1b482a70302230c05d4c4f9952093472c8cbe8177001405d8c27830a061c1e28041004102ee049836912520d5c0ab8287000a00bc2848185030213fc27b818708a602ec0108c3b049a415423c494586d224a41ab8157050e024c002802f0a12061427f84f7030e) (ReplayFast.packedGroup 6 0x21a62148f9d0f351e5621a802f0302061c6a0844900da044c0728c4b04da0a0c0298cb501061ecc40e41e180a616340888c4a80ff00bc2fc843500161e540f08429019a01fc79a8f9d0cba1e6a3cac045001610d428484ff09ee141413680cb00fe3d7c40e884b1ef901fe03f858d830e060c02c805700a6336c62582a5021907860228043008e10d40f0878f0001078621a802f1ebe1e546368cb10b1a078431582ed0b4a34da3cacf35005e212c6388e011aaa1694315411780f61e5408b884b886a45723fbc26d01c915963cd8181030e159406f80e502260a0c043479b8892113c6914795805e008c01580290ca61e52126c509030213fc27b8505030e3df41268d1e8f2b06040c38d33049a331a2b2c181030e3124621824d889e02ee14180e48143008c7e7407b800a01ec03880a110aa10d4002807b00e202842b28795049a009405d424d800a014421a80830f1a1f9422d8297000a01bc1264795800a01446178ce71b2600943fb40a180f6118c002807b00e215940508d49185e339c361c0250db5028621a86c3086a02842db8fcf004a36ca050c4350aca01ec050802f000a01bc0388cdb192a40046ab85d1041e356a050c00500e2014414880a11a92336c361845a8143001402880a1185e339c01285c5215d028600280510cba30ac66f80250f76116a03dc565000a014400d8435005e02842d4807b1a92312c61480a721961e343f2884b1cb2336c0798291053235442fc85d51f7e17e428484ff0ee740a423a8f3b0bf2006400d835709ee094e077820f1f0d03be27f835f06ca141433787290ea101ee0028051086a01ec2db90b70b6e40542b18c2480f700140288435185e314c01280830f1a1f9403d8c9d00ea339c2e2882a80f700bc6298c2f000a1e6c6c985f9014216a42b28019003601f41ab84f702b6134c03d8d9b0baa03bc148820f1f0e17e428484ff0f29083e2fc8fd281df014421a802501061e344259026814315940028051086a0da41af81831f824014041878f1ebe02841df820f05220a9c10882ad00ea081c0778cbf185e314c64e81c704e2029c3bb815f157903be1df800500a210d480280830f1a212c7e082531886307c64380a701de057c0b189150ee5094e0028051086a16dc01790a10cba431c67b8c2a81433524050881d1969083e4348435200a4574002807d04a6083c03a8051086a401401780830f1e3d7c00c8cbf185e314c64e8deb20221e6c2698d2b0b2e364c6cd88219042365a461cc430326331a434c56520ca10d4434848d134921a67e0886905760ad40df8b0490d30ad44d1485599ce194c67747bd9e8a1c9a3d8cf2f0e4d15961f98004886b00bc21a8069847a01a411080411802049c11b8be2886b08f41ecc2430ac908f603482210a120d5c27f84f70b3a08f4093800500820f643d8807900e210d42fc905f0e021bfc39b87958c4e17ce2428474886b088411e812700d2010421a823f1a2510d60348221047a049c02080050f6201e421a8587847e33fa21ac5bd00d2088411e81270082161c012800500a221a21ecc3d900d2088411e81270082001403a87b087b30f6411e8221024e01a402085cf0f610fbe1b4835f00e20ab410c43d98442167411e8127000a002c0fb801b00d201040e7836906be0d942828323206e1ec40388219055a17e42c186850cdd049e0228126847b01a45b985f317c507261e28cbd03a214240c284ff09ee14140c3804b125200847be8075099a321a093c5a9050607d2034c179024e0724200823d07de0f640358221000a08cc0348c8687df01ac110850909fe13dc2828005046601a47be43d980d608842668005046601a465e423d847a089c67184cd19b508f61138c8883bf046c04580048393341c6468401099a33fa093c127032b002c01d8004824f06546858127044e339a0cac127048208ac6694127830a061c0e8806b184e008400283c70236102c036c4491fb101a61418794805f01b46b3802f198601a460284091b1e049c11d8d0e824f01b46b38069180a0ffc6a684091b1e35ec4618d2f005e330c2cc81271e6a210c7fd86f31a1d049e0368d6700d230141ff8d4d0812363c6bd88c31a5e00bc6618599006e06140c083db2122128c63e803d02b20b6c68786f31ec101a66bd8127194201a42668d4c824f10d40348d4d00b2230c697802f1986166401b817518fa42441ec83ee80d3230c697802f198600dc0368d6707fa363c11e8069010a049c63e802f198601b46b383fd1b1e08f44618d2f0b3200dc1b68509030a060427f85050f1e3cd47af83db03c2128c16d8159032a0722034c06d00d2359a093c02f198601b46b383fd1b1e08f46bd88c31a5e2154034c05303bd00be034800b008a00ba034c8c31a5e01b46b380691b1e10241fe8c051a9a00ac02c87bd024e436c1108249126a0212093c06d1ace01a46c78409180a0ff46a6805918fa049c110824907de24d68158cea824f01a46c7806d1ace35ec1fe8d4d0f7a049c2d184cb207636a2093c6ff0996049a3dec0691b1e01b46b38d7b07fa35342048c05118634bc6d2904d099636a43f9879700b200ac68785ed010a33ac11084cd128901a60368d670f7a30141ff8d7b1a9a01a40bb84cd194101a60368d670f7a30146bd89351b4a1bb44618d2f07fe35342db81cf030a0d5c1b2818718fa)) (q (ReplayFast.packedGroup 6 0x64e32a8d508103028403d802f07da020401280bb032600146158c2d099630f42e58655186e072461f4193805e01ec0508081017600a401583ed0a1213fc0c98cb1089e07747ec4193805e01ec0508081005610d40c081870506163407280dd089e335c42f8111189102ee014802b0302061c2018b071962112405d408180b2028403d8435005e06040c382190b020204201844900da044c072826d0506020c3c68fa51186131c62481931a6502062c080808b1b0924093458184320fb4017807b0b3a10d427f85f90b02189c31484290892113c136828301a61634352859300b2131c62f4593830e060c15280710219163602c8815196116060508219005e16041f6850909fe047c0ee45818302061c06f862501b9159600d8fca8abf17242fc857f0b022d2c077807f022d03be2fc835709ee03bc3a38f8684330014017807b01420fb410c855b00de01c436d8c89099a338a2adc005003216742e4801b0bf2160c284836909fe0d7c2ad82a70ee5156e00280190b3a172400d85f90b060d94282855b20be157c33786850d0242147e086288abf00642ce85c9003617e42c1835709ee1b1438081171f0e3cea2adc50909fe09247e085f320a9086602c843501061e4c7b6878d1f4a1f94050802f00f616741b4835f0aca0ab42af85cf1f9e156c2de8c372022230c124908504320b6c2c98d128abf0fb4588892b0abd159600280710db61a8a08bc50909fe045c32541dd822211d20e4c50909fe083c08bc10908e902e621487f6814b1734005800506d20d7c129846f054d02860058005008a010c0238023086a072405080a5022e01640ee85650b1a021405c878d1f4a230a2c6cd33214631222b2c00b000a010c0118eff1901077677f8d1281733ee405c41179a3e31c465a811719fd029601781c90142002c00280450086011c01184350a12060427f811108e61124071826d014a0164042878f0f1a3d7c7d28fc70ab616f47d08cc6814b347c6388cb521623512050c02f00f602842e784ff0a12002c0028253054a07242ce84750892400c065858d04da01140218047004610d43da878f1ebe02946368cb103ba33ea052c02f00f602842e784ff0a12002c0028253054a0724009859d08ea112480180cb0b1a09b431980450086011c0118435014a131c65a40a5886a00bc0418fcf0f1e156c2e08f351ebe3e84658856518c5028605080a48d473bfc67740a18392002c03d8435005e07ec02b80a10f361a8c49587b50f1a1f9480f82010b8a35423dac02301091e6e00580050bf2172468b864904a51a8e1b4835f055200140c3818318b2044c086445b82222432129c011002616741ab84f70bf2160c325825305cf189c06c8628839301ec1fe80a180f6002c0028045008e008c21a80a1039200043c78f351ebe0b9c67d8edf19590b9e0058005008e010c022835706ca0bec28284f7097e008c01782e7196238048278cc90852333c38187290d450b9e21a802f0172077485e826d1a6e412469f41c99a4e32f468381178b320b9a05cc599213902860058005008a010c631804718da1664011807b086a00bc284818109fe00043c78f351ebe42fc7d0842904da415405080e2814b002c00280450086011c011843519ae319c654859900021e3c79a909119c50286088847880ff047c036407b886a01fc22d8ce7014a352403d85c5014101ee03f845b19ce015c03d807d005e02e408b8cbe814b01fc22d8ce700ae01ec0528d2b005610d40178181030e072400580730172314c0418cbf0f1e1e341418f350fca039473384291f9107261e3807f00f606140c381c9197e165e0e780450041072603d845b00fe339c21a8057014a34ac01580830f1e3cd42cc80b90086072463c445b80fe01ec0528d2b086a116c1e389290086011463c8cbf0b3200046bb878f1e6a423a22dc0a51a5600ac21a802f0302061c6a4805908b632fc141804501ca10a440a445b80b2029469580b9008631e42cc8059005610d4041878f1e6a07268488d76817302946958599005610d40c081870106131c3c7826d1e6a421c07240a5886a00bc0c28181030e0f14023844f01ca3f641368283197e00a40528ce703a224a40108d4900a201c403a808318a632743c7878d1ebe3e947d0819309a6165c6c98d9b19e62082052c02900fa015c041878f0f1a3d7c3f28fa1203e156c6c9882b18a6044c237841280ff01ec03e802f0302061c03f83c70cba02e4011802b005224a43cd81c901ca0fdc14180a48173197403f807b103a02e442a83c707da24a402387b51a4502e603d807f103a0f1c22d8929008e02e240ec81d0cba01fc425885588ba337c02b843508ba11bc6fe8c4c9097207422dc65d00fe10d448a892b1096014c041878d0fca116c42a481d80f601fc1e389290086197440e8c730ca61174640481d886a01fc1e3892900f6011432e802f00021e3c79a8f5f10d2380449a85f908ba021c6b7881d0b4a414249ac3c71252011403e836906be24541568259043d2456074884b8ca6142427f84f70a0a24f47b145659c0215923cad0c50fe515966638ccd199217e433185a51f7d0726658811784ae049a03fc07b005e045c03f8023005600a4013824d0cba10d40178181030e1e6c2b280e5050632c463185a707d612ec65e81c91992313c7da872a80ff197403f884b0f29) (ReplayFast.packedGroup 6 0x137478041dd875638420ebc4ef09f21a5c87741c98d221cd20cac36306a6078c144419385520ab405590c282bb0e140f18ee121b904de1bb8ed88253190c364874c823b107c243845681df03bc23c41178c4a1ce2089c63d0b0503c63c5819e81df3f9c039847281131b2404440bb876a3e6205cc045050607e2052c4410896142a04dc5a51fd9020e015858b010a16d480340818222402203fc4a905da04da03dc12921b101de025906280db06140c3859680bb0f7c20a40418d1e1cda017c4450c4d009603781728033006403b806d008201fc5f983c700f601740178185030e020401281cf0105009600c807700fe2fcc03d802f00da01045ee8be7052a0174040843507e60d7c1b482a7049e0092041c3f30041020628484ff014a11e2020c01900ee2ff403d8041005e01fc5f983f917de0f1c21a89290b1a010c5f18bdf21262faa03fc05d00da227203dc0770032047402ec06d003201dc5fe8041086a00bc1b4818106be112402e82a700f62fcc1e3892907ee008c021804517de020c5ef8be301c6129c136908a80f7006403b8081180200bc02085b700fe011c03d4081805e01b41b4835f00ba0ab42fc82a7003201dc020844917fa10d42ce858d080641543138be317de09b401b908b094a1e8a02ec06d003201dc020802f00ba02042e788c704a601fa040c01900ee30043fc801900ee300402e8081008200bc224806d17ba2ff421a845d0baa2fcc10d805f0b6e3f1c3fd88450e5630342d290030506096202ec01900ee01b45ee8be700ba026c5f9843510b1026e22e8c090ca60ff4600408180ee0064020802f001601fa036c01900ee026c00c8077008210d40c180b91fce0a440368be7121a04645f9406d80da02e42c9808080db02e400c807717fa010421a802f0302112403681f301c6008c021804517de09b45ef90b117c5020603b801918122ff40208435005e142427f84f70a0a11cc1e389290046011c021804517de2f7c25f8be3094e1664845808104da30343298c012092305205cc01900ee0444020407783be065421a802f030a061c047800500ee3f6422780b903a20084078824b110102e60ca81870302023c00280dd04da00bc7ec844f0852045c21a818301de3f9c48682910172028405d40ef811e00140ca802f022e061c1b4818506be0a9c0778c751116223401040ef886a00bc0ca808f000a01dc7ec8429089e061c0c080dd04da044c050840101de34aa089c187030203741368fd9085210d4050811281e33f640178187030203741368429022e10d40788cbf1a5602862cc80a0823b2fdc32e8c00822f06040c3828301b9044e68f8cd710be3122078c181030e037c21480dd04da03bc2c580a120d903be32e8d228177347c08c8cd68173142427f84f70a0a3df408c8ca8814300dc078407b97de01ec041c019023e0102040ce0105da1e0203dc58b005e112421a818100da038c0118043008a09b45ef8be300a6422c3db8f5f09561fc44218c0d0bc2169436f8c150e5200dc2cc90bf07b610a4251901880ef04740364053806e16647d04025830a061c48789110041006603d801907fa00bc03d80a1003202ec2018081086a347c012800500a2020c3c687e500a601c466d901f08c63542029c4ff010213dc2848505005e01ec05080190806347c0128c29017610d4002805101061e3c7af87991efa1e4c7b6878d0fca16742ad8d51203e336c2e78249210a0fbc2f882db060e1b7c19e8cfe804b10d40178181030e1124036811301ca312c141805300ee32d200cc50909fe00942398025010200bc03d80190172163465a85cf03a202842ce84350bf203bc68f83c5089e160c2af862681df01dc02881e0817302040128019014200bc21a8181030e336c02b80b903ae0a0c12680e5005633fc21483d6817300940408cdb00ae0064050802f086a32d403b8d1f089e057483240778052020c3c78f350302061c26380b9217d009600c80a1078e24a41f9845b078e0284494802500ae014c622402586be0f1c050892906d20a9c0c3818507e600840e78b4b003201ec1fc843500ee00946248cd719620a54014890f010617bc3c68d3f0fca1b5473385c31a7500960e7807b07f20f1c0508929086a00ac041878f0f1a3cd43f2802501de10a485f8fa718ea3b8a077c43501420f1c494807b07f2073c012802b01061e343f2835f06d20a9c2e68181030e039413684c718ea243c10081ff0bde170c18386d9199900960c081871952009405c84c680ef01dc32a8d2304ee00ac3dd40778302061c6638d330052131c041826d0f1e039479a90c0804b32a466b802920c242fa00cc077086a028404080050392064c0288019003600bc03d859d18520094041878d0fca41940388cdb203e35442fc85c90c4e160c077811680ef10d40508081000a07240c98051003601ec03e836906be24a403b807307f20a9c0918b0701061e3c0ee8c23183a30641018c2483bb0d941af831f0306077466b8c89188a0ef421880a71132265c86789ee83bb0c240ee8c9104323102184ccfb188e086621887c683bb0d7c1b2830904060c7c624843113dd0726028801b1a8230ac494807700e6009466f8c97189a080c68141939f4600140288081014201ec21a802f07f230a401280830f1a1f940c985c90ab601c40378cdb192a356c0e4830f1aad))) (q (q (ReplayFast.packedGroup 6 0xbea334c6490cd12c462bb85d1162200826f5c22f1ba136f624284789b6f09940638f92997b32f42d1859f060136ce31980e9055536c689382aa9b5b15e42b986d89b530f7c7a34da58b4a18a26d0c5d90db1366e40a87429aeb1d1c6ba4d9784ca44826c9c1d303a20aa26afc79f1abd05561c388c302aa35026c7d123074614ec77b4d7f85f634ec0fa4d7b859a1a5434287409aef1c748254d75853e0c826b7c6410c8e160a6b5c17102de00826b3c10b05e6355c03a82a69ac70d8c1564d5f855645141088020926b1c6c49a4d5b808601141804d57855a0a9c2ea821c95ff0e243488afe9aa31a443ab855a984b14a41c38c249a9b204426a4c57870e054462b4d498d2e30526a0cd3b20fa0bea622c53b07463bbc7758c449a7f0ebc88b4d3b85f616b417f41a5834a20ea3dac2cd0f6934de2d28f1a9a670bf42d48bea9a5f3bac2224c538296314a695c14305fd349e0238ff49a471b2c1914d1b8a4211423bcc7790109345e28184f5097d344e0f191349a1f15147824cbf8b9232fa685c6b9092e086629c821899cf18f4673406b80ce01ac1534d0782da442267fc36305e20a2267dc283032d33de1c281ed190d328e1c281ed194533ce2ea864a99df1d6c1dd4ceb8a821d4c3a8863d10d1339e321914298931ab40ad8c4899c708fc12182291ce5337e5f18582988f1c0c3b34c37870a30da600c3a30a76311c89145b39bd208dc6e543d987b216cc6004cdb8c92392c2ec893c992b0e8c64a4cd7859a0c7a669c861199f3bac1f74ccd97fa394a664cbed0482300a663c4ef09e611f2661c41f08f932fe2e587548f2714943c94cbd8be2215c2e5874e996b128428541138a8204a40898752996314e41d183ef02c6311a656c2ef06dd32a616686cb0641328e01d8286994301bc7ca4c9584be0a9c78c80e90c6632543e04c9d855a0a9c2ea8c9780d6087264aceed224531d61d98c74992314dc3514c8781aa0a1a461c525118530be1668c2f1dfa1c6c6434c8d86ee1c92644c17505e5321e1668efd07561c743a04c818d2e31f60a7830098f3078c1454c758c8a18fc5ee4c738eae1b2c7bd873698e31a540f5830098db0fc42064c6784ce2f8a631c4250c7a180a62fc1a915f531761c490e098b3392c49e85d90551315e0f482fa98a707a41804c4f8d3a1dca626c7290601312e0a582fa90e717bc3874815902a21ca13bc35b06c609da624c445188f3bb40ce4c45888a38dc0ce4c4389e2140422c4c4182f202ec0e24c3f83aa2f7a616c399185930f68918f590f8130ee60d81c497cf19245f34c37828e2dca619c71d04c60dba617c38503de1a5417e4c2d90c2219c186c30d10290a3e0b4828e98571b2c12a4b7381b62dca614c1ef0d2a0c025fec10717f9208641082528f3f04243cf4c27830a0b3c77d4c2582a244f210dc0750435308e35082fe983f04fc0a880208cd306042a0841f0a5219a42394c1d86c60aa260dc16b05e52436290890c98330c042af84c2982b0e1c7f44c0d814630260ad817c980b0e141b182ef050d2ff6080802097ef17bc84a42558a821d42048c207012209525f7c2d10cdd2fae17e82ff009207d25f3c3b31e952f8e212860297bf0b3c0104bdd870a3bec78882d10b052f6e29083df0f3212f25b9c529032d0c0e0938302969319c418148698da221a249ec2a9127a0ab2334c7191efe142c2eb86690db12c4613282b096170ecc38c86d10d9e2512583c04708292516788906f06dd24f6038821c926b0b441b7492b8ada15a436c486b879221aa494c1ef0515245602383ea922319a42c1490d87be1142463c545076a1d52461c155032d2276322858291331a5c3b948698d9e160a42cc5210f4521562c183df1097126c25e483781461052415c263084120863658e4a903b0e4c78448158f120ee23fcc539033d1fde1cb819e8fe312147c847c7890a40323ddc63f08411ede1c580db1e1d1ed61d6836e8f470f7c811479b82c614e40ce47998a0211423c9c38502aa036c0cb478b8c22447a3c0c14f09851dee166816b06451dce1ef84c28e83160c366821306411b3636386cd0b051c560f1825889f7097c144407f8e2613ea019c03300fd1b861bb914a8bdb015c2f646db8a1e444a36ac05f20791a9612490aa89ff1a5c27f46a3874243ea184c52506110a5620f829483bf14c40ef45f7870e438a2f9c22f106d170e1c290dc8b831c542fb42cb839a0b2a12ec1cb04b916f61e0877a883b0f0420e44458a7611121f7c39d07dd0f5e29e83d6849b14f412641c987120722094c5410251047628d811c8b6b00dc85f420f8ba2083a2cbc5152205164e01a8e008b1b08ac72c435f9d3a1b8437486e71d150bce2a1835e817316a405c407b85e601ea03bc5ab00ed16061e389288abf013483f455b8a5644da284c04d1ea9141628884810aa113fe1668fe889b30ddc2898725098f14ec4308eef1dd6067c22dc299224511161d1874088830e240a7869d05fd0ff61028ff287df14dc75143db8a7e0ebc3a843d7883e121c23c430d8a763bbc775819d061a1d021afc3b10216069a187c5330a9d0c260aa869709810a567de845284ef0b3c0c942538ee23d0a126c51b090e156210cc4d90339080e2a283b50eaa05ac87f80ba840314d4389855109f6208c3198eef1fc203a40cf41ff8a9e07867c0874083bf) (ReplayFast.packedGroup 6 0x1acc8c985c908ee3fdc074843312e1464e1ef840aa323143c4c091270a1a1e8a8c7c3f1231b11fc28789812272449c286887510f20f7c811861f0c32160c30b884aa317186421051898c3e1a6439d5187874643928c2c3731efd460e29884e10a9d46061d08dce989f053c627512d8a4a44b2041c059010540f61c6903c8f77099c3dd44ff870e13fa7e4c1031b2d0b5e16b8fc898cf1904633517f86d200643028357051908061d182008327364c0c948098a6e202226cc3a109b11ef628987bca2fb0f9480d80209f7b06147de44c7872a131a875c53321d6153a8bdc37d0e4945e628988ec959714cc29a8acaa2ef0d4419151758dba1c2a8b9c015001603928b8cb6122822d328b7c12b02f945b62888a46a2d713f423a51698a6614d44d041ff8a6a0e8c0ff516796ee32c45c5507d89f241f28b2c7a70aa145862ed858299bf075466f4915889e245266fc36305a2337a8afc50109e613028aec3890e75427684e887083c307842a850eba1d6208a8acc5332209394e1d68e52a2af007400780e0a22f073c88b51558a561cea8a9c39900fd452e27e850708e544ee2898511166144e62898986a26f0d8c166893c91870e1c4614ee181be07b47708e8aa037127480d51278a2225fa868c2d121a11ed60c187b4a23f0a0c89a4cc9999208fc1218d0ca22f074c1444b8d8a22143c5c650d5a1aa262a889c60500313786288850f140d37566ea823f048237826eacdd504863a222cfc59f0b460bf25e1c5130a1e2f0a884c3a5074e390a881c5110a1e2a7a57cc4e109ba2be267fc38519fd43fe288850f12b12f5e27084dd17ad43ee8a0897a9baf0e248a1873a9b9f14cc0ff4ce399c6373c11582411b99373e6718dcf044e375a877c2cf21dd18be2b6862ea1df0d9c1688cb4a1c714a422850c7839e431a027c1e9009d43860668020a1bb0b341d7831ea0370b3c80d4dab8b5236aa86cce4f0555435e2898511154943564c682bd132943463458f40a19f144c2888a0ca19b157c25f82f9097934ae3458d2aa197202c25650c98a26143c55650c783a2093a862c2b3144d24562d38914a1870ebc3678fd8a1830dd41bb8a62a17f058c85d47a78f4e067285dc5352272067285cc8690ea9371e38c82cd1b8d42de0d1817ca163052c09d8bfca15b423c4ca50ab8276052c3cf412f859e04ba854c5a9060104be09d812ea14f01bc0388cd6a1471e6c5bb50a18a26323284fc79b13d92ef6289851117792f7e7888bdf06dd42763ee8550a13715d42b486a0a12701bc033817ca123263c4ca82b713153c2609b83771e11423e4c682b3131d422e29a839701e12afe1c98310920f2afc1978ada91f323fc47c84eb120d421e5aa8b4f026e2d4a842c4e11361420627084dd178141fe29a8397227541f6280847c98470bfc3318d3b184541e629884d4a0932d041be8b88987b3bac777825f075630f276fc09d0bca4122341c6831dbd3dd620f80d309123dd2837c4790a16126c6b74f618a463d827b6c1290a823db430c8f8895fb0e641cb8afc9edb1ce47b683510ea107c62af911903e21152836c5230c2e1cda833c4891f85418e1c183baa0c3081407e82a6a0a33c54393504f82da084419247078b3a1694383504b8292065a824c20d04ad3c6e2ce8f1a84ab0ea412a4fa39caa0c5a012c0170049321e7d18ba483cb079464350418a4a12fa00bc01d002e0432488cf051222142a81fc46f08c6102a81ec6210d1a1cd281cc0a3049d025e0f48097049d40de164831387360c4a819c52309793d4e0b38f52a05b1a5c85a502b82c63d2a5b9c38b16e53bfe1d58efe9ce339c488c8734a04f0e0c1d28f98a0330e0c020501586ee1c9a431c5d710c531261d58205074614ec1fe8c490641045e1c681169fd307947f45011871a1a0439b500f871a0dba805c12d0a1540262d48626a00f0ebc2a08ff90c7a1d52802c61b0c4221a2801c6cb0ea940061c083ba9ff315042c188690c861d527f4c0d9050d3f761958ef09a5f1ad46974fd985aa0c827e9c205075632527e5c20507563c626cdc3991b353f2624f866e9f83127c0974fbd8e360b5c1b74fbb9dde3bac61e4fb986ca3d0202ec5ef00b93ede1b98f94906f0f7c41b4fb5814610327d9c68f1c2d3e8e1958bb89f430dec3c54e5382d6394a7cec1cf03a20942020c52300813e663b283ba9f2b0e647bfc33707713df63ef8eeb21c93dee051817c9edb02247b1c5270c3e1a3439947398a4e1ce439b86190c3e41e22e6c5cd0b053d8634787329eb3137c86b4d75840a077415583631ae93d567aa81dc983b066c0ad912f07fa1d1c60e4c2b875e30aa7aac36307f93d4e16983fc9e9b1d7c7a14f4b873a1b047ee83ee8cc3169433042038d96080a7a3c211054d3d1618a82a69e5b0b4c1b74f1d8b4607da780c17b08293bfe7778eeb188a0d8c61e4ef78d261c3a778c393077130f61d18c3c8f370e6c3cd4d678762359a776c5cb0db91eae02690808627058c29c83130f560672771c3a707753b7e34985829d470a34144804521353a7611b82351bad3a2e022804305f534be69787de913b18fc44e42779ade09da733c5fb08f934ce1c48d330e7539661c48013228638fe17f804905f938de0c48d409c231d6c7a14c4b83d2312a700c53b074606726fec3890d3a148c39d47c187461f026fdcd7f007e)) (q (ReplayFast.packedGroup 6 0x104401f800702ee0bfc0fb8b170b52159468c883f190515962db83bf0e561bb433a884310823c7c3ba8f350b7e31fa003c5b7099a323c379800720490cfe17f82eb162d018e015805907da018c20840858b5a253a02fc02b19920164015805f00c713348cd405f80be133402c405f80be05e4645822f191d017e02c805f048201862658d1c80bf016426684631c9e0904647405988c6016402f85651a5234241208d090dde361c2db90131086210479a87e51f4a164c19f8c7717fe01846728e4f00c6326a030c0610109162e38b87190ecd0cfe2db833e80bf01646c38d830b5a253c37e8d8c80b334a42b2805900be36022b2c02b1af1017e2c584631a121ba4120913910823e942b28ce5109e017a2b2c065105902160bb8c9a80bf211c02f8c5080b300ac3298d78805712343ca85a308c61c7438d83610e320d9c0e7802b0d5a01644a780851b063424372823f167a248c36085831646173c1904085899600aa02cc5a308c61c7438d81cf0bc6160c2658881047e3422015c7950b46118c38e871b039e1fcc2f185830aca004c78e802b0faa33f2015c02b00b2021472788810faa08a466a4085810a1f5611f8880810b34242668c8e80b30b6c36f8059129a08741838d1d047e0cf43ea8084929b33d411488808fe71e542d18463129e2534015903b1b0e36ec82687310fe633d43cb8ed4929b34f42e5894c929f118c38d871721b6345c350485f890a1cb23cac4090b46118c42f85f10b961e545ff485f90be305c609485f89962ffa3cac4cb18251cb638e87170c4d1796231850709ea114c09384508b0b15844a7430b86162c8a2b0c1cf0b461732231c72d0ac2118c6a185e50492352c38e87170cb2353c2d48f3a88c708842f282490b0a1cb40e7878d0b5216b442f84631aca19646b444638f2a19642314795805636646bc8795202d217e42f85610bca09240e78d211a5a1e342d4919e90bf15842f282490e3a1c6c0e783c50b5e3efc3c68d530ca6352a3c7c65d1a951e3638e871b078e4582396c65b0cba15842f282490e36352c6c88655078e16a47f68d948b0b15842f2824901461c7438d81cf18062fd41e385db0b0616a432c8c068ac3088405185610bca09246018bed17fe1bcc2c288411f4a16dc38e87170cb2301c2d48627005e10a45f88f21108d16167fd91390b0a00bc5f84561844215843968d350b620cfa396c0590e5a17941248d2d0056217c3c78f350f1a35e482684cb1b32367437e8d9e90bf0884042478d80b21e347d2860b1f6236723dfc6531a291cb62db805904423f42305c71b0e3220e22dfc60b07a900be38e87170cba19645fd802f180d118e22e91988127015c2318d4b08ba117c6ca8c550b7e407c3df8093064e1cb2231d07b10be118c6ca494f9a6a174c6ca83f70caa35922f2c0a30bca095a231c46318a9179e02b903118f517962f381cf0b4617342f2915b0e3a1c6c69a8583129e348401582210e361c644a886d30e0235724a8ccdd1ab240843df83270bd9253e4a88b7f0bde0d9c1b083210e32468438c894f0d8225b43758ce4929f0d9c1b083210e32253a8d0c30b129d2dfe1108cf5234241ec6da49518bde253638d87190da517965bf915b0146073c60185a3129a2fa41b583610e320d9c2f285cb0b920c8460982a912a2302a4a6c5cd129a304c38d87190da6305e3808c16929b2fd45f482211299173638e871b078e17328d1c3c710c5456e051825722b6340466a8221234617248d251a399aa08848d191a5a0f634528d1c22123431c7438c864b052204628adc71d0e36073c1e38b7f1a1a168c2e64b7f8146456a4a8c30b052e2df43598b7e929f2544359894ea33f196469846e78dce1bcc68e519d8ca635b28cdc179193d1ba637486e71a1134d638e871b039e0f142d785828bc3163c252842f07a916e638e836b06c21c642dc86531a2a19742e9864b1eae34122dcc3c70e3a141c38d836d09fa13d40e785b910c6160c2d885d30bc2194c69a45e18b16194c2f086e91b6946663298da28b7316a42d691990b72196467651998cb2404c6d345898b16162469c5191891e434a8c7c4810c221ef28a6c6150c26283289cc58b1ff53d161b18f448a970e64289854aa17b18ec03f50b986fa184c3de4c758e3231d284ec3ab2171415e1988ef09ecf107c7b347b38f6642f276ac05720ad383e76a84ab1c1d205640a91049d0f14cc84e91049bbf14d42a88f810889021e0438ddf04723a1a279c50109e612f20f0c53303c1449e29084bca0d33a3c73482391bcd1c868a686270e3a41a22a5c377061e373c412882f1de61e2464686e5077112b616690b48857138c33b85170e22125c298854b104620944058ef3095a1c94390834708561f2a13bc2d104ed3fde348915c9edb0aec4bb48558eae3db241bd127090a1e8e28789812272449c28688370f4625d241bc50f1302449c42a8837057e25ca42ad18f130a449c89c9191233225f47fb850f130214342708619070646244c2887510f23afc3ad872913121acc75e85cb10a946668cb91270a1e260489c850d0f4718943d15197858225d28c7d139224e143c4c0868f1c2e25d480c82c112f940663b29018a31b0ecc3a741f183e207640434ff7a31a463c23f850f1302449c20f83df232626148ca8ff713114656321854108e5464e2f1840a9fef) (q (ReplayFast.packedGroup 6 0x8bc5fa8be9099617646094083800e101402b8463000e1eac16d85af078a1c74283836d09fa13d40e78083010a15843c68863180633a43e88d9c810b100c6a5408380ae01642318007007e436c69a84031806132c6ce85d919d208b42f34057800e015c2018d0c80c310140034057800e015c1fb8d0080af016403080071a6a17443df402780b2118c00387ab007e436c69a91910d2e121c202840307ee019404180271a22343468084cb00ae3472013c4a30a8e009c0428bf5180e132c60985d10c9a302a042c717048a2cec59786110aae36ba013cc7b1806352c01384cb09ca367440b85d90f2e17b46744083800e01642438065080634d4031855700bd018e6888d0d00ae1b9a02fc6f31b3d0166231803f21b631dc0038d091a6a16c4202840307ee2ffc6bc8d47004e09147e7403f800e00fc02685af1ed1015e2e8864d1a2900fe23180070f560d641b390b480571974015402f8456090466a402b8056001c2038d79005e352c23f8d350b5e0f1438e871b1a1a00fc02c8ce8807f089c265907b1b3a17446ca402f87f6001a015c02b000e34d432e85851a96172432a8d5280570fb423f871d000e0f1438d85af00b2001c69a85af005600bc32a8c030b92302a015c65b08c6197432a80571b4633c401581270d8600fa02bc0071a6a118c2e48d9119d2049c3618c30807f41ec61c40319a6a1584041402b845233c2003c0070cb600aa003c03f000e158402b8d90800f001c03e802b08fe1032003c00700621584015847f0bca196c0328d4e806300c401580070f1d00c601880578cba00aa01fc02b08fe1794032403180620f1c015847f0bca118c38e836b0e360d840e78d911a5a300c09385a918621e342c1843119d2174c6ca82a9052e027c4e84031878e00ac38e871b039e00c401f80571a5a36542e985830b5a36646bc85e10fde1e940bc817b193e31ec68682eb20b9015e32b802a807f00ac32b8c028063193c015c0070056015c018803f010a352a01fc56108122fd2018c0570056001c01f8d4b000e118c1b083671a02351c01885cb0b9e178c6ac8cdd06421bac116830a8063001c68085a30062118c38e871b0e2e073c2c1823f124a1844242891a807f158402b802b08c60dac1b0805f007e024c674405f8ac208a402f8ce880af00ac32c8031800e00c46a785a910bd00c6231871d0e36073c1e3856100c634b46c881270b5230c43c68583006233a42d885d31b2a0a5c02b808587fe300a02bc22900ae42ba031c45d08c60dac1b08063007e08ac12183ff17d1018e0e78063233216a43c685b880c721043f281cf0ca6368c2d4878d19e2163422f8c5a80bf118c1b58361007f3d5c10f402b8e3a1c5c2f28063000e350c2b08176800f001c1f6914b007e001c01583ed08c6141c27e8475109e33841138d04807f00fc01580070bca0fb4231871d0a0e1c6c27e8719039e021402f85a30b92160c00990950e5a192c23a884f02160c1c67682271a210c1e1b08719085e258c64a88fe807f00fc042c3ed000e452a01fc03f08c6213c66c802b044e33f201fc00707da141c8b5402b807e00ac0038084807f00ac00385e50e3a1c5c2d1803f0c4e34c2042cd250cba34b2041c5c9229500fe003802b0cb63492015c0070bca0efc231871d0e361c5c38c81cf005600d401f85910106168c042842f1662246c48c8b331f4e160c3f485b10bc617242e58b2f0c9e181c6da86af0ee9021604185a3007e00ac09880070bca118c0e780851a2e1c6c38b86a10dfe35842658d72810b04c438e871b09ea1c5c28184c51ae212ac18386111669020e01f802b0262001c2f2846309ea1c5c28180850b5a131419f86571ae212ac041433f9aca366421784ab1655021601f8591005600d400385e5077e118c38e871b0e2e1c640e780851aca10bc598891b12322ccc7d386070b061fa432785b10fca36543ba8fbf0ba233a46ce86bd1eb9021632c803e80c740246b4403f805604c400385e507da118c38e871b039e345c03185ad010a0cfc253891f007d0cfe38e87170c4e35f2031c02b0262345c00385e507da102c032806280b33efc8a5402b88c613d4281802b21b612f402c43079662246c59585830cee178c59741778cb2359202cc0590056001c2f280651ad2118c86d8d710e2e35842528083966a184459540658e3a1c5c804405988c600ac86d80070bca1c7438b8059085e017c2d1862700c7168c231871d0e36073c6d380630b06173c2e48ced20f6368a031c91f094a35f202fc00707da102a02cc0070bca118c5958463000e179438b8b310a2a1c64599891b07da1c7438d836106ce073c20585a30b06173c2f185cb06422cbc58e8677073a2022015cc7718d6118c01584cb190900fe8c98582805713340158c610b8a393c634402b8e361c642668c611c9e31a40328fc719721fec18388450dba17cc2e58c7a800f118c02c805f00c616dc00390db010a1b7c0158f971e3e21047d284cd18c2132c6428e4f1e1631a2015c05900561334649402b805605e41f68410800f017c02c802b07da001c69c84cd192600fc2548c6f02ee104201fcd390a0613d425e846306b20d9c208817718de0cfc67e400780c6017c02c8083000e12942538c0f190605dc2668ca4800f018c2c480590a0613d425e85b700be00ac1f6846306b21c5c1b3891d166a) (ReplayFast.packedGroup 6 0x19240c881c50be6045415d888c83231234228418f837e21e40c5c1b9030211440c5846103563c142928065045e1614319857b090a1b0c2b7862708fe0f143b6842f022a0ddc0c784051da2159475284a712d214cc3de418f88a2062c23085850af615dc3258485030206ac7828191031e15bc3138f0e835701941178451031611842c286330af61214361856f0c4e11fc1ac836b000e06ac3b68daf085e0a24202442f92aa454c4b741ab8d8606ac231842f0aa211ce2998535121110be41188251dd63bcc47c9123085e25ba231c00706d60d64144418b8372019411784a30e320604228856f0afe0f1423184611e0a1614292818b0d4206dc2398ea11c1e2282239c6ef09c62282231c4a30e9216143b84453870633ba228c45101070f1c1e2808288a318cc2bd8577078e0f14251864b0e561bcc2288957081617bc161892688a31dd489188710f5a1f741e383a300ca08bc298819f01d220f41e283c7081a019411785310a0a124c228846308e6257a228c57b0ade0f241e2845308a2046c0bd862916e60712249c065045e14141e483c5073a124c287801f12a6256416090e30c4a24e23bac3c7078a23f420585ef0e5b0b0c47a46f3837e0f1c1e286f308191cae1e383c90a86042c23a46f380ca08bc251817905e606e420488b110fa1e8c45683a3073a1bca231c065045e14cc1e283cb225a256428784628de7024c87540d18a520342041c08308191bbe24688a8810715dc2b783c7078a020c20544d986ee1e2a00dc47f0035128e37784a30752418c37944a389b2236414b84d909451bce2048297124a0b0c4aa8409037e22b2377c4090ebe1d5c4aa82970586249226cc1b909b111ce46c88dd06ee14c48c7401f8a1e238200dc541078e006c1e4801f1f5611ca374c54d0dcf2014414443f887e0ee22f9c1830be51b56777879a8d87144c288895e8d5f144446e464f875a1dea2f9c7191a1d17860a485e08bdb19ec78140d181a2114a2f3c14916e5179641891628b270e642c945e1878a0f2c82045c5871e065a2dfc6910b730e2417f45b7859a0ebc691459386e63df47ca459185920cb435c83128b1b0f241e2862501a63caa2c4c4d31c65161638b81810a563c122b2c18b1c25158616683a5063d147e0f18300833703a40cd4507874243aa281c3991b9d136626c81b7052e0b0c44044f58586244a204c40909cb129446c84d9836e225a252c1b9037e21e2218c37f07520eea204c40906ee01941e483c5079610c44a48513119644b42988493104a3bcc3938605231e184c4a3892d0a52036c22c4431894a0a5c1bb843111760cd477883b922c623441cc88b7040623ca254c8251de6165a252c377081210c42528513078a0f2c14b912d0586247c29885971e5e124a252c06512920a5c49083351de20ee48b1894b07322404101896a8863102403283c507961f847798431094a2524896859712c9129621887e30fba1f8477983cb0a2632343388ffd0a62124e1e383c50a9e154423f8093081910c63f187dd00ca2394289853106161542204c065078a102447285130a6210c43f087e31de61f74646854f0ce213743c088e08863102414b88bb06ee10c41978ef0881306a40db887d08120f2c18481b71fe20e5c28990bb02c610c2204c0650811118e26e854e886310c423182970926128e16188ba89270b341db8065002606041c381470bee0bec6bf81a90ce2001c0db8efd114a424426c888c88c70ddc03283c7078a0a5c231809f036e103447284910a62463c46e446390f20b342bb856f0036004c0c08387028e0bec003908311620ebc654443191a206dc4474409836e2292183c6970f0104562778115112d04360d8810c80cb122c29e83070ab2147c0328878860f122c183853d078e0f2423a85770af610c432582a5021618cc07483c5081a10242b781bb01061c040bc832511e622dc88d88d088bb147429f87590ab110c620485770ade0f1c1e2875d1f6a17c2217c96309d624fa204c3c7078a122c20544058c22184c4994403874e3eba1ffc3a71e310f761d78d74873b1a3c1e283cb20650d862998551199e208a19fc53507364592185c3c7078a11fc206809f10f10c1e29e886a839b0b341c290fc8397072c0e6834e80cb0f1c1e2849300c904561e383c9078a123423a8115081905de1e383c502ed0a5e1e383c50bde028c208422f878e0f144528177891a0192053c3990771024e04f8ff0810b13844b34083814617c2032c09f0819018e25583dc80c300ec583405f8cc632ec18e86d90dba1bf47a140598bf217f415640578ad215cc315405580aa00a4586403f814e1b52018c69d095900ae1be86130a261c9a013c04d000e16047304007839e1c6c38e8463000e0f142d787ab1a6a0b6c01580271ac200fc68280311aca015c7df919c80af0f1438e850706da13f427a8ce100ae0fec4318bfb0fa235ca02bcd430996194c6b985d11ad900c60138031000d00fe01580271ac2001c69a8d050dd61bcc6b985cb1ac9009e38b80070b5e00fc38d80570dbe1a8402c8d3508060f7c013806500c5009e003840300ae1b7c01380590e2e1c643b3805e80af001c1fb80610106015c013805908c6001c3d5803f005634d42d7804d1ed219c438b87190d2e0f7c0428b37167a2cec89d85330aa220947798c8d149a06e45944085848a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc04080d300d6047c0f9841080e701cc03c82a6823f097c0a18ee906fe0e9c09f82ef06de01b4035841281030e9c12f81431dd20dfc09f82ef06de078c0c3911702ee06247708081023e0a9c8239064828704fc30280191dfa0e9c0c4825f028615a43118081054e06d410e81bf002906d60a1859d02f61c520d5c1ab036a090411f8dc8836b06ac72382431b8906ae1198e9c82870e9c09f860500323bec1bf8f110086004a09fc3a706fe0eec1b387170e360dac38e800705fa0bec09f81ab050e16940a186a1122a1c0c31384491e01050e1bf8367000e0bec1d3836b027e0a1c0c48e8b05fa06ac2d283bb0e3a1c6c38b87190d2e12ec0a1819307961d9c0da855702a222cc64a88ee82a30e742e985c9081504fe0e1837f06ce001c17d82fd0e3a0dac38d87170e320e9c1dd813f05da0ab415383cb0d2a1d9a09fc36706fe001c17e82fb0e3a1c5c38c83a707761d9c6238da50d2a08bc128888102a204fc44681d110f922361b5888d0d9a0a9a446c71d0e360dac1e586cd05590946003871d0e3609447ce82090739220651e817b199121f6253890a81bf0b340bb871b000e06ac04d82fc802b005400580de89bf137c6854247848e067243cc267231521ae244900c90d319247f04863878a1d4242fc531102d054e1c7852b02a644f242ac52b0c4a036c3e347b78c4a1eda429c5330a1e1e142cb454d89ba125c2a68e5f0961021612f8084908b097c7a48085854e3c3c04282869087097c06281032241210620f8dbc907f17bc7b944378dce10da245c48b20b520f629f851d0ea20f143a942818c8618f41ce427b84f60a041b748318b9619ac1ce45758a823e3a04cc099011e008227ac573059a15d42b484f4905b0e34808903d1e6e186c1ce43c58ba23cdc2fc83c487b71b2c1ed45d38bf2174c1ce48178a1e153a354c3670e2e0d6400382fb0d511e9e0b3816d01251b6629a87a70a99198e33186fd0db120262a084250c7a11e2369c04504fe0bdc89945ab8db2371c3694277808e24541f585ab0e75004e0098276900b004c84e47fb802645f23f9c0131bad1fa60098cde8fcb004c61f47d9802642c23eac01321551f460098bde8f7f004c83647ab8026307a3d1c01310a91e7e009906e8d07004c3414795802640123c7c0131ad50a3e009828e8f1b004c7fc47818026401a39cc0130e711dee0098d5e8eeb004c6bd4741802635ba396c01311391cae0098ce68227004c08946f380263332377c01319d51b36009879e8d5f004c5fe464d802631d230bc01317b9178600989448b33004c617458d802621a22c1c0131615064e00981928113004c044406d802601b22b7c0131fd9026e009809a89eb004c3a044e580261b32252c0131e9d128e009914288e7004c87c4461802643b2204c0131fa90f2e0098fbe878f004c30b43c580263e1a1cec0130b05008600980208617144c299846085db010c81742eb99fa0ba469c4297800e0a5c5f6823317c90a5e0038235047e32ba13ac00704ea32bc66582eb18c909d67d682e905da31aa125c5cf0496325a139c23304463352138c237044633a2117c00704e208bc662427184e609c461a422f84ea30820c7c065051105de00983ab04be0b3477e8c27030e45fc7458021214e3d1a08ac36306aa0bea049c01301864382042c0130b523fb2032c01300da001200fc48d0829004e3778013116e06dc43e401b828e43f2009c01f00ca08bc00986ef09ca0e5c29a80930036154c4118eef010a067a049c1b7003e019411784e5058222fc042907f0d5e16348bc408581d204540094083872e42ea00fc065045e004c25180850bc201941178013094613844744013803e024c00984850105024e032822f078a0f2c0c7401f89ca019411786f30dde11cc049847f0aa2208c77591591dde007c2aa84cf09ca1bcc3778065045e11cc049847f0aa2208c7778eeb22b2007c2aa84a500261dbc1e38296803f004c37986ef003d024e0098082803f1acc481401380ca08bc009850f0126007c450409388120f141e5912d0739004e009882300ca08bc3778473078e0f142a7855108fe0c2c20685e10125004e2728065045e1bcc77591591dde1cac2aa86ef094a13d40098177038913d603284a5078e1db4267829789a63ac2009c4e500ca08bc3798eeb22b23bbc395855507321bbc2398743099e134c14b8013078e3ac47288e8103ee13d438187291d56193475644f5878e139475782e909e907de348913480270e3c295856f002607dc0fa81470d2233ec8ae4037838e166401b91068e57139437782970e591bce0bb88b0873b0e7447646ef835206b443c42cb85961f6223ec6b322090f2635681de81a31dbc40d401fa1fe007c24880d0822b04541e383c908f91b0e3b2811688fb150423e4629874a42ca2f9c5330d4516161d090bc88a70ea422940cf819e0a1a2bfc75b1cb515ee3b281c88aef144c8bd4565848a08ec6e544a790a608cc11b82231ce5021626e808489273b143298ec088c31e1439341ab86d606aa228c35906d6001c143442f9c7608a46e2418f8a22143c0c786ae880b414489140d187920f140684361875240020d5c007051106461d190ea831f44b44ac418b8712443208ac57b0aee0194228818b031e0454325847f045e23cc2468485038a1abc1b08c1b11a10456032818f0316) (ReplayFast.packedGroup 6 0x454c32d8726819f0eac8a3825f054e0844029808103ba289204dc3ab228e097c15382111102014c239818506de0e041b880cb0182034c0408f4901be21fc0ee809b144a06cc3c781a70a5e293c523918f1495026e5278a450756291c520878b10c2219c77f878914a2458c19b81671a462932029c4630e3a0eac7a4825f054e1c6c1e5859d06b22114029811b1991014e1d591470e363d2412f82a708c6026c00380cf01be07740298274858b1e3c179427589fa290413a8175034e2892029c35907561c6c42284630e3a3d2412f82a70796188c2d3859d0136181400380cf0e32451c06f8211110218cc43f81dd00a6290413a817506461ab452883970a761d144368ef3148e185c527405384be001c067826d05222904175811b058a1f143e48f5f064e014c3bd878d0ac61f5a440c3ab06a60b4c16a8473108921fe1d5825f054e084438b838d10fe11cc0c28f2c90ff0e3438b83ab04be45fc7bb884481bf0e1406f487d866e07423f1c82310c201c237cc7a91dde3bcc4118071a02a196c2a8406d8a2201b48b681b7135501b6287806d149206dc4d6406d876e01b42f383b700e11aa61d586f88bb31c6c354427b800e09ea234c39b08d10bae17587e288fb14cc23e4063806a018a02fc5d900bd21d61ad8f4490c70eac83046a5800e1a92418c0071f0507560ea883090b70e04771483d874a3dc2018c389006120ae293918887b71d741ed481d8c3a20aa3f1c00719651f5e0038be48f1b001c660477b800e32ba3bac5d916211d661c38e368df3364c3bd46ef87561dd2313c3b319b5139e1b290ee86530ebc3c6401180223962139c2d11a55074e1d786ee80e301b416081b7134501b61cb825109ce22e431382730fbe1f8c7778eeb0fba06740cf815b01d21e6c52180710eae1a3c5288c912246111451f86330d5a0eac19483230e16084c1a982d500d901c641b82510a1a2934038918708fe29440e985411f9a462442b83df013e007a139c3970df229341398e170d3a461452046f98d1e385c139462784a2045c139458787060ea42c345e585aa19ba2c3c75b10c615fa2bec757008115c68448f81230d10fe77f87de8807392c32488790b190a5e34781490ee509ce51e82c11489094628989b30a2606dc527422f893a12fa0f9cc810abe0c1a0e9c47f0a1e29248b688b90a1a0d641ab8837083e15042858f9107be027c206849d019a030c1f9802083a310fc2a741b58eb220f208cc38d0c4a4292050c271014204640da82bb1115073e38b900e836b0aec16181b5121d046605089430572224c0da89168143179437c80a11126073c0e980cf11a9028614885e50afa15c40e881d3039e0ffc0f9838108061c5c23182870c4e10a4227846f04a202842c3822f0e020a5c13981791c3232da050c1d1039e1f5c08c8cab014233623ebccb701423482128c1d104a233e408c8d5c8df3179416186f9039e074c06781b511711d0e1d9836e8df30b0c0e881cf207221fa30bc5172029033e1c580ce8bcb09c449782ed0586242a22dc45b0f8110be164902a844710bc11182351b9907ce1d381f28b8b137485d4587870208840e883ff074e445c0f9905f045d15be32a85508ad30ddc40e87248aaf144c1bb83370bca206226fc513214212ee797918288d3058c26f44478f8236cc891440f89c6205a1ecc5130a9d0d06299874285f314ac2e242ef8772216c37c42ed84e206d444982c1110509c60dc81bf10e909460e881cf19f2088c668422f83a2073c0178271198107ce0e981d50702445c889836e836b027486341438bde1c2a09fce191c2a394208fc76f1e6d044638085f0810b0cac81b40818756097c156818107160dbc16982d5010a031406a802080db149c43c873b0b3a0e72028c2051ee1010e8a689bf0c22271a00ac01522fe04fc1d38c2704be0dfc1b28e8b03260eec02182ff05f6078c234806d00d6073c0bb83d90c9206040c18a51144a32c45214015827e0e9c12f837f1e223bec0288081074e0dfc1dd804300a20a0c180872904be24d42d2813f1df600542a380730222309c0c980d91946047c77e86270ece36b4725411f8b4a0e9c1bf83bb0e521c0c31387150ae644da088c0ab05060c042d2872904be17e417390930fa101ce156856f054d00560288043074e0dfc1dd8073002a0a0c6264015874e0dfc0398051027e3bf477d825f1dd2065467f873b008a385c29581bf002901ce02883a7027e3bec1bf8f1104be01cc040cee903de011400940159fb600546ab407380a20e9c12f837f027e010c61382830602169404080c901b2113c224861d0fa2064c30b806b00e6172420740818086014414183010b4a0e9c09f825f184e189c2fc80590326044406a81c31305014609f8efd074e3bec12f837f1e0e0a1c0f680510fca040c6ab4071a1122932028c37f04be0a1c1d3813f212e16a449a8f110e823f8403883fe8087097c09f837f074e010c602917f06dd010e09f83a7184e097c1bf83bb05b60edc021819302863ba40f781e305de0be41b7801900da0144035808100e6047c42b86df0e0205d40da844703e6196c68141f383e62fcc5f084d3182107ce11f8341110e1f5a0dacb01036a351464c84d31b0906d60da8db9099635520dac1b51a3e161c72e41b5899a132c653411f874e097c0a18ee906fe04fc177836f00da)) (q (ReplayFast.packedGroup 6 0x23c40d688b50a6a04ac725827c82570f0c1df86ad0d96233c0b1879b101e136a08dc0d710ee221412a85330e2610e206bc34904aa06dc1a5408f811e0f2c063c0c701ae0082025c7470789007e2a0852b0e2e06043ab87450ab6444409487a500961a0434687ab0502142c3a684a10dfe0074007812b05f2038408d801e86930d2426b83c1077a06dc45543bd871e3e34302857d052e258429883bc8783135c1a482550a6e13b21dec3bd0782144424084370a0914de2998713036e0a5c0d4887b1136144421c44ed8dd214cc39e871310920ef40dc84390a2215244ae83df090a1db474f44d784aa06dc27088a6869306dc0dc8349112a14d4388851302fe0f041e187cb0fc510e61e183c102fe3b1c1d184ec8697137444f4349835206dc43d4347836e228a13ec2bb1189095621c834711ae09540d788b484ab10e41a4884911c614c40bf825511e214dc13e425582fe10e41a388d706922124471853107860efc1e0854f20ea208c388880d11d641e43ad86ad08720d1c12a88d6868f10e442488e30a62169c26b88cf0692204c47883af0dca23ac1cb83c3077e0d2c85d854f068e056c411880d20f21ab485988c9066e239c3ab8d8a90271c4c1a545a7887222d421c81ad10ed0d2621c88771092238c1e183bf0b4e41e44098789110a10e440c834911ad169e21c881911ae2124471851311d6143c46f851111b6169c21c881911ae2124471851311d6143c46f86b9119e00c4464833710fd22160d688b490ff212421c88e30a22143c46f88db077a0f7c73e4819887206fc43b434988722124471850f11be144446d851311d60d2429884d7072e233c01888c91efe169e47385878d1e385c16088bc887321240db88a30b0e06dc29885a7077a0f0444d85110902206421c82f8903314441de83c302620524821889e8b4f22ac43f85a70a621b9440c487f9092144c28b895a8dcb1c441a54587836e161c3728819835221ea374c1a912091b962d388ab02fe14c41e083c30e22144c3c1882507b1161e0dc85870b4f21244514587912a161c2f386e88b0f169c40c86e510aa161a372c531077a0f0c287840f111a0d1c41286e52195206629883bd078622bc453889f0eae143c40b855b104a19c486546e9858222122d3c87f0b4e21543898531058224dc0d4850f069623da2d3c5e7052e0b0449d434b87860f040bf907486930dcc1ba88c9110e22f21a3c3c30782153c1a5882306920d1c3e544bb8a2612ec40c434d8b4e3d9a1a5c3c3078207441a5834d20e9169e24e85628b0f0b0449b42778a46161a025c38f0a5609dc17c804b00ee0fac2d380ce887302dc3748438911b0f0c1df90791e62217a29bc3c307821c4c29b87ca91170b3462444bf894a00841f484be910f1a7470b44ed89da220e267844491030ecc0da487f87320f0c1df85370d663534872484b8ce21c9c3028bda8f5f0f7c48683c70c3e212c2e944ed82fe0f0c1e084ed0f5e06723aec09f02f914fe29f875d0ab1135e1e183bf02c6135c40987af0f35086635c839b02c60862424c1c1037621da422c37f1f8920c61c4869118e520b61668d3b09ca42ca402c67122f51fee13c80e0860737f434e8302845b3a546f4822d1cf1116e1b18c4887eb3bbc775845a82a7107c1c7882b02a6060429187170a1609d43578879093a0e742c68db719860fd401045b9859a16e2279c487109112f6290868f09e612f468d849b0c320e723f9c51d0e751f661d5912a8faf0e641bb854b0a260ee437586f11d9e45623eac4cf0996387a3e4c35b1e251ef68a986510f791f1629e84871fc51efe70f8e25099638823d9c5f91ccd1eae2d285fb07390286050887e8103028404045878142161a201c0a108050b1605082c48133028404c47a781421e9a2e9c0a10ba50a06050828082a302840a843c581420f123d2c0a1105906d605081b489eb028427a4177814205da049c0a10125004e05080128f47028440245cd814217323cfc0a10ff51e5605087f28f1f0284488478d81421f623c0c0a10fa91dee05087be8eeb02843d5474581421e8a3a0c0a10f3d1a0e05086828e7302848d1472d81421e52147c0a1051d0ca605083288e5702843c046f381421ce2377c0a10ee91b3605086ee8d5f02843a0461781421cb22e8c0a10e55044e05081128b33028437941d38142074a2c6c0a10d99158e05086ae8abb02842cc452f81421632044c0a10111139605084e4894b028425244a38142128a239c0a108e511860508460878f02841e3439d81420e72010c0a1004111c62ae873685db02842fc85d108e22442138c2270466370a050c271057e0282138c2710a5e0bb2138c271122e14bc160890a8a5f09b405044fd8a220cfa27dc3b1039d0f2e0bd82f883cf079c27d43718abe012426143598a4e1cea193c319062a0dba019c1250f4a00ca11cc0791061015602a82390f650bae36382d5064509d624d8f66836717a477b40df891e346a067c38f22a9026e13f8279062d02060c2847322fd014e0d683ab228e097c15382111102014c04d917f06de0e0404081dd148a0eac8a3825f01363d24319887f03ba033c06f9101167e06cc0e08b38836709448a9847f034f027c09140dfa2020eac8a3825f054e08444408053013645fc1b7837101023d24319887f03ba2944622886101be070452540df84a2) (ReplayFast.packedGroup 6 0x182412d85c0924f0aec58949258586292a491d101123d083610682cd04c63172490c2b9164d247e15d8a70923b0afc593491b85862c2248cc2bb1685245e54b89158582297a419c4971065244e0f68020922318ec20246c98d9224f2487c3ab040a13947ec490d86763c22042c6c1010901066978fb6803f0e3c020801e921714bc3aa474188ca1d0222fc6470bb6117c15547f184be0eac3f8490981ee0082482c18107161d0a0f2c59503ca163234cc51706ee30b42b546878a264052194c6870d320ca2481cf150055201677988049203099401048ff85822b3247ec04503251356006800b01aa1dd21f6c3ed09a923e61d484d71dc523de07e8205055d083616683af0b86128c368820d1ee123d68c78a7491e71884394861b0e5a41c419448f18ebe41da477c26511c123b633890a091d70d8c1aa82fe91bf097c43147d79de60ddc85087270ce218140ae8a42885b02dc21688de8f6318143d8454b8d821acc5d643d987de28b21b6c55d06da05da095c377073214cc2a587d707b21f847758ef302564562474c50f03a1239e779802a83171d940c548e586ea0dcc4dc48e386ee463a0cdc205225e0c840ad819b10e923861d58fc491bf443c17c48dd81ea236e07c802091b30b0452b48d78582295246ac2c31479229e4008a2c8bab03f4050421b8baa086a42fc681073908c620f8230905b13e4420430387120c0a04dc007013500d601a90528a9b14c42a646598cb6196217ac2f510591d463ab87508efb0eac3be43e9829a0fa221cc5410871211626e885e80ab0e9442240298052015206fc3df01bd09d638d82748d8f0dcc45343bd8d8e0ef22cac25f03b908e62c0823880a30eac02844f5875613d2031c59500c51536287854c82a317e40a84247872e091a0bbc38502ed23461ca8399072e2b8a467c51306ee0742465c38909461cda464c51114d915d61e883cf0ae923162398f068eeb1dd417c404983f2012402282f8807b00ec01e48bf8d6a25ea090c019024245fa45ec99d2282264a45dc35f1d9122ae0dc8836845322ac73a82291bb122ae11f88aa914b144445245078c76141a45ccde12032433a45bc99f224a288a45ac481141d22ce12182351cdd11c638b91110a5611c4371464b8bf2172432548ad84be3c5c7f48209115a1632090c605024122c6288850f17a122be209840d0b42215a3d2c1e3022a3c1a231c1e30f49091638d885108c508c62428851121908b611682451bb208c473a48ad9f7a0e72249c4930cb3194432c8ec28f7306143dc48ab844e3742454c28d0b520a1a453c37b1535229624085848f3313c43cc48a387260e544e648a18576276a44fc8511251227627181d09137144c54d48978a1e2a5233ec0d9102513ee12f84fa8cf319e433e8a12912b0ddc4c3427d871a1a3413e4893871a178c38186e30e75204e40980c900411d0e38c825f0e85223e1cb9184828b0e2c01086fb028a065a2b5c611202903c629a80f0819f186c2b580ce911b27d427189f0861b0e64411830d105d22164fe8a030b2e277a43fca2109c6285a33eca1f0cfa279a43dc09902f921de1d1850313292146311861d0739204e40980209097144c2878a14848b091411648498d22385a419c677096120b60038cac9033178c2f4839c902710247c941e584be079201ec03d05f1203e37180ce83cb0e2c0f247e384be3c1c0468cf70fc502360f1808d226120061b98fdc8fff20bc3c491848df7031437d47f185a6073a3f1c0c500411f6e2408a0a80370e2c00d47a5822a437c180478d8752044a3bfc5c9055501ee295807a8efb08147ec47799a4e408a3bbc2130bc11d4681e80888dcf1b9c21d474d903a0e7239ec08923191bee06a80208dd3163415642d98a56051c3488ff7223e0be203dc6fb07660e3c0c087171aa21d5c374855b22221a0434680570c2e1784355807b05b2455c17c46e9871e1d5c2ad8f630de61a0437446ff840a437237dc757207a1e9480886e98c2e1b248c643e78eae0f9a372c28101dd1b8e310861b073919ae18b866b1b4115b62b68f6e87d30fa4261420382d6080c365912e84ab130c38c854504ea09522ccc1750b3116ae38c841f1c96150488e850a8aeb15d42d544eb8a26154479784ea875b0e140c182cd02d60eb47298c330f1a20b219cc5df06721bea122c2451bd519fe14088c6886f0df421b45878cfe21442c340d78e363dda01bc0d7006d1b1606b87788013035c004463181ae1dfa2dcc0d70fb516ae06b88008b4f035c419456781ae159a2c3c0d70ffd15d606b877c8a93035c3bb448f8a36123c29f40e1a0d612742c6406180c203847f28e6a8a6f24d42d544ed86f6463a26dc84b0e49135e10283dd01d230720dac38d0369044e2a0811288731d5c81e81138ea21b1408944379db23cbc20743e782521e9217ec1ef05f90f663ef882310c20ee41ec86f121410f2e1bb8e971dce415a1e1c09d02450f0634885b884ef150413b43bf8ce212b20d9c3a90aea06cc08943bd85aa18c21a6c4891f990d2e33890f28693107c3f84347875e1b3c3aa427d8c421cea12ac3e707d20a041a6884082571b8c39240d781ae21241a388e28237121448640d78236035c28788df0a2623ac095851111b640642c388d68257035c09582548237035c12a811b02571384473411b81ae21dc0df88d70236))) (q (q (ReplayFast.packedGroup 6 0x45c48c890309c214d4289854f104a20bc779878912360e14535837721421a1c16190570ce218143eb815d095a19da48dc5350a26153c4128ef30056294a48cc1b710f3275c2a381c51206138429a85130a9e20947798147070e1c7c43c90f30ce242847d487850c2230dc5c048798a6a144c2a788251de600ac4118eef136e30dc3cd8b770ad62de208bc1170ff706fc22dc1b912ed045e2cf8903022e116c2708b9688b7138426e8b93189e00c45c8887916f9045e2cf8903022e29d40db89d8822f045c0db87fb12322324041891702c606dc1618a6d14d228fc24082cd0062116c5374919922e18940698c79036e0b0c51f4917836e21aa3fdc117092b06dc5354117939e045c4eb84950c5a2324041816305861fec2318031161d1fee16187fb059a274c4e889a50902116a24ac547028e14ac3168919122e1a7426089cd092a086248bcb8d122d24660a382f90a560e2483980ad0506047a48bc083121f058c4e648798a2208362408878822f275c2a3890f0c5a1bcc08b88870ff60b0c10689a48ff729bc2348a68815b0b341c48181028e0be46e382fb1d1602b43fd490f986e18b2481c98f11d306dc51448cb813e12440698122913f0dd447447859712144c3c2802b168121e60b1833e90d70b0452948638a4e062a42fc6130615118e40d814f070a118a42cc4dd13f9204654d8a59152a1f460158f2f108908c613a82308f4f1b2c10d459f835a167a34cc4e10d31167e2cf81af0f4d1eee26e84e115551e9e0d4897c8cef293433b8a488eff261c4ba89030be51d3e4c3802b12e9167e0d6859e8e6b1204743426184c23e4a382c89f07391bce2938625023d1ad62898a808d331acc6e7467f80763fd231bc50f1555182615989c48bd72a8c42c8aaa83bf1b041f7881103bd170637e867e8b3f06a47b645918576276225fc697205a12b4387870905a23bb222dc1e3070a0bec2e181310ce2153222cc521097d0f163d3813d01250d962b684a0801f059c846400b801e002c0b94095812a1cd2040c71701423bf407c808085a71704304404b80960b140df8698858b034c312852710d5093e07a9144827b0b4c09e90e882e30b342cf85f10e62172c41e404b835a012a0b7c3550789012e0b7804b037e2d72025c04b02de116a025c24f02de05c40df891d037e18dc293816f009615cc5e5891710c5012e04e81bf0c6e149c0b78bc700962f2c3b7811f111618645d588cb0d6a0824219825701d21dfa025c1bf07121c5c1ac83b3175611a45df869d029e0c14220804b06c60d9407a80f90fa1093e0b7845b058a05c40df816f123a05bc31b824f175618dc2b98cb11795093e04e8527040a454476f824f0bd614240fc80cd0b2221e42fc85ff08b11646487839c858b05bc162845b837e2bba162c171037e05bc5ce8bc7058a16445d542c5858a05bc48e43e789222f6a162c63702de0b1422d8bca858b0274102824f04ae168c86187050c2e1eec3794171837e05bc15a8b8482df06b4160816f16a205c41f38b6515ae0d346588b6e82df05c41f382c116ca149c0b7817105822b5c1628b6f08b6217a162c2c107ce2d941a68171858224620b7c2f3091205c40b780931f923f0c1f182c4823f0e247fb811e86b3149c166835922ba34cc48d805086b30e241d9869b06b11c1630f891b22321df430b87d8898b1d5c7b1857d0d1e3d841a983511f0a1864044839d0e9e172438243598d121a0430b8f7110f2084c251404b87660e242208d631056149c38b863f0c8a012c30b877b078e126c7a0874906b213141b280a48e7b20ac2a085271f9a2024321804b05020f1c7dc82748de714bc3ec46818a4e012c43c852e869b150407e834c8ae70ecc3ab8f630ae61bcc1a986810c2e21e41ce46818eae1a047c245738ae6191439e491b8c32187c29741d38e6e3cdc2d281d2869b19241a643e7876e0f9a48bc2cd0d22222c6994049871e14ac88a80488e770d6c337c36305a201ca21fc43f077118de1f389170c6e19bc5e9873b17760aec5c788df05862cb234cc3e70d32245e0d68af68d330f9c5dd869917a60aec5c782c116ca175439dccb117691a661f3866f8cde2eec88082bb171d19be1f3863797760b045b243e787ce19ba07dc0fb00410f9e0d681b7146a18dc1f3873b036e24940db89151fa62acc34c8a8a87cf06dc1f38a96918b15d4257486399622eaa1f3c63707ce17040d6886305862b1a431c85f0baa0b0c6588b2090bf0b0448d43e78c6e1cec43183e68d57200466787de811b1a4404686ab10be147a431c8df036e06b451a8cb11515217e00e873287cf06b442f845b19620f9a42fc2c115ad116e22d88628e7706dc48f41ef871a097c1448f0f07661c6461381ef0326191431f864d09ee1e52094c75702510bf6166838d0da214bc25182fc8653148c39d832904c7098c63143bd8eae0ef23a8c3af20051cd604580208d57097c355421b875e3dc4859821b0ea91cce09d814b0041007e3ab801e86270b1c18947078eae0724348861b0ea21c22355c08d11890ef669f86cb0d5613e427786450c7e0ef41ce868d0e0e1cca31bc6370cdf06dc54b4637836e245c4918ab48c1324845c245c18586249a21cc26122150f9e1608b50825340f41c6812908720f9c1ad85c11f12217c39a45c189e2186c371872f0ea219ba12dc4190c6e) (ReplayFast.packedGroup 6 0x3f240bc828f007e0c041b888ca807f06bc29886d705e605a4644810b0022151c3b580e307620a4446587e500c604541589047043a173c23b847f007e0942031c1af11961f94345869f02160ec40c1800705ee0bc42f083f120fa331c866403fa0d200fc2b28edd09963ad2006c011035e0ec40c18547001a042c1798c890eda018c63884590d5e1a14432830111d6314c35282a680c70bcc0b48165083e32242a1810b0762060c0f98d6710f20d8c1aa836b04ca099c08a88eb1d1634ec7b58da5112620ec22a864708be331a01ac12500c63ce401a42259d1e39a411d82251d9a092c73b400d8022003464486d70a6211642d1830103d61abc868858e8b4700443f2822688b3150c0858840844f14c42c740598a262ada006c3b1001a042c179816502d2359c1aa8898801b00440d785470ed60ec408582f3191205940b4805910f2355c006836306aa0454745855f1886115422c847f0f56089c397425184a208ae3fd8550844f426c747822b044e08cc7668e771cd2168c39840118e2e0e2400882cd02d6341c3da8ff304ca084c39982fe8023004434888cf18a60bcc644828f0b7e31c40098fc8919f004434883890762042c179816502d22262465c5310f56440c2a788231dd625f44c4847d87de11f44fa47fb90463bac3fd47e98a1e211424b8f328f57151c2708e1c8e5f421439747379362138c4d6472f8aa608264118eeb136226d473d89a680230e2438b81af0762151c3b7881b00221cdc071810b05e63f241478c5318961a6c34483630d5e0ac410487e90f561cbc0d2473790360e2438b873680230e241d8810b05e632246b3816502d205e41b1826504ce045444c80211a7600442af86890d5e0aac82385cf0821108e38c83b3184e0e14069842322fe1d0a211c38504be034c0618705051a22a446580208793056c1e4425784ae2942121caaf19622a22115c22b048639dc64b8de68187099407a8423018602d2465c0f90cdd23263cd8a8e8237107c08d4775890a104a37ec10302121dd2073c69501cd07263ab81c881cf1bf430b80e691271a1417b889291671a142f047a79bca37042698dda807f37fc742803f1bf11b366bb86cc8b6722cc2d9403f807e3a6a37ec6950d0a1bf43d348c583d6185a44ccd5710f20d8c71f48939eb6178243cc9011aad20c671684d31d4d1cde293873705e6107c0d247e58d3e1a2c35741a5830606923bac7750fca1d623fdc9a707de26d217fc3b1030635dc25182fe8fa7436446347a78c2e231a3bfc2091de91c461bf8ee280b301646d2470584be0e145b142538a8e094a370c2651f2511ee38c854108f51af636886cf0e0919ce3ad881a84b317bc12c4603873e26144c084e3217646048a0815b0d5a18a44bd45f5856a289a2c7c9870b1e26022d8c77f1311163e4ba84371309161e4de843713f915a64e084e3138912562898a3886fb184c1be891088632a642718a9485970aec0fa421785760ad456941f5803607d40db8a6683eb272c00dc7fb00350656166902c822f12044e840a78ebe10c200dc1170b3e085c0fa82cb092a234400d8195014d147e32a865b0809029e05383850e3e151c3b684bf13a5029e0538195836e14d41bb85130e3e23d437c82c314da067c51f80d3091203a41e14071861a30b403840a78ce6211416688251de6428433885f712ed006e165859f022e085c0fa849511a20ddc1c285130dbe23ec571853300362b840a78c810d2e40b48af8c2903c612b41b182d115b6241c3708569014e366c30285f50b1e1f7c31986031dd60e748ac85b10d7a161a00dc8e906ee13741859091145218140ca801a8597167c08b821703ea0b2c24a87d30a3e1c445bd8c8103c60b0c5874711842e167c0fa82cb0e22125228fc51f036e1f4c3d38a688fa714d428985b702b61be42aa47a7872e144c26e90be8ce70e5c28984dd121e42ea28fc5130ce613744e9814f03ae1a5c28f87a7139a1c4629a85130d0f1be43cd4673872e42ec0ad81630b6e273224ac495139d0cf60a7889885972b741bb8531231e2b7c61b8a2883eb20c408b81f5042d09be1cb83770a6a05fc289871109ba211446790bb1046209415e816302be3bcc19e90a10d0e1f4c339826f059507d60fa89170c5920c62cf88e68f0b32ec8a741f58a6a1c7c5a090490f0a2e0c64083070b5e01340fa90b9231e273c23f8b81013a01723c2c5350e3e13743c24217822e167c43c88cb042e06dc53a4217836e0e143488707145220c40a7902d1036148c018846305a2224c04f875d0e16056c10b86ad19c63ffc58a48318e0e06dc42488c914522314418456f904a15bc89148c5872e14d40bf88c9118229bc53b8a6d1206137424b88450e260f0483f90bb0a0643ac83a88250262016c0af86bb0d7e18d4054880b118920c629a817f109225045c18b810902141441188251dde202c4188b8b0e260e8c7008ddf00fe1f0402d86390c6a459c26e84970d76057c1e09075026202a446248319062428a465c8cb11fd240e53b8cb114d123fe4358a6a91cf23fc56e48cb836e21e62cf8f790c5a045c16c89d888b71a5c60a82d109fe0e1c6408307009a15f46fe829700ae2fdc8ba4117822e06fc22d81168cef153c4738824822f045c289859f120614d443c8677170e0e5c1bb82c10df2463c5a2819f172203a446546778b3e)) (q (ReplayFast.packedGroup 6 0x8b453283ef14ad00fe29a811514ba205c411880d00da29841018a6500e229641618a3d020a00fc52b4203822a298452e850f045504560068203022a080c00681bf12e108b61c4871701fe0f02101c2c104062a540df89808407080c036822d047606fc54e84dd037e143c1d18dcf21761ab40ad909919622a1211dc38912fa1d94771422d8a1e080c11d81bf045908ee54e843115320e8c6e7914121761ab4542823582b64262116c50f131200f44c2888b09c643ea115c3a30d3108a640c870a84070b040368071152a01b40e482030862138c0df89848407143c0e485350a9e208c4068203037e2a642348a85007e0afc52241c987661d5c3488aff0ae60724277875320aa1c3a113c1051751080e4be80718eb61c42036c06d00e200345134071844e080c29a806d219225d453281bf14b243041618a3d111601c452b4227840614d40368975037e2964860918f069a296a112c3b704a5087626e8b5a841313744e0420394c601b6006820300da432429a854f104a3bcc104874f037e0b0454d420980da432429a8676840725c40df8115858228ba036c0e7037e01b2073c4dd130101b6160881080a307a4010404384a628ea01fc2cd00a20f241fe403d807e01b401e814f1bfa1a746d58300807b01b401f8547007a010c70e806d007e00f42708042807b1c5c1c480e70079010e01f806d0e2e0e24073800d106e010c08a85350a9e208c777811f8f3625ea08ac98b133a264c45e833313421d6c7474043807e01b438b838901ce003408a88370a6a153c4118eef00861e6c4f682bd134d00f60a382f91a820d6c1b18c9d007a1bf2021c04303aa208c08f8eef0f362d4a0eac84514b9047e4118eef0f3628f419d89ec80db01b408f81d5037207fe2708a0083ab047c0d2c4e1130905c62898a6282d313742708b66823f01b4006811f028e06e45018995137a05a428985350a9e20944028c18823f00340b88971130e053c41b85350a9e2094779811f12e905c60b885350b1d05c6006897082d300440b2c5351329047e08f917a824b2d345af90f116c1039e16680ff1bf501d65768ad3086e2bc2036c03f024a051c073807500d9039e60c869f11861d6401d801280db039c0928147070e0edc01f854702ca143403681970eb205a460c82cd05e21dc411241698a1e144c1db854717aa094c19d876b1d1d059683f80e91bf60d6c1b182cd193904961db800d1ef1047e3388c1881cf0edc08a40438a62010c86a80e7112e02ee2a788231dde427a021c531008602ea03ac0750e6d045600690d482172ea45d8850f0a9607fa082c39b02c6086427490ba81cf039c1cb853102c642ec123850f06ea2702073c2bd1375010e0218b1b165211a459240438a6201b41cb90bb03a2058c02140bb95862b1455e8ac10726227a03ac2bd0ad1018e0b1824680870dd4581403f8a8e003403a8147038a0e9c0218717007e03fc0ba814b029e04ec03180e70dae1e0443c813f07e6045203ac0630086039c2a3817d017606e417c852b0ede1d6408f8229059a049c03a81248177151c006803f0086018c0e28105074e1c5c1668d0721e641cc0b88d3b0d12338c032877680c7010c38b8547001a00fc0738063029e03fc05d816517ae13746588b1e80c70034021817d00c6042a0b2cac509c62b22085c547001a042a031c7170a8e00fc1d582cd006243cc8398d3b1a821a242af82f9038a05c42088063094617846338f8b210a3622031c2130bae20f2021c547001a00fc0738043074e018a09fcbd715f213742708cb1176d04566ea8115212a04fa021c0430a8e003401f81c5028e0416082817c824b08742e785b2821700fc082c00b1afe0d6c16781048087151c006803f00860eac2a380e700c5010e1668547001a00fc07381c50ed6051c2fb81551a7635fc3508c250c5e010c6f68e991da208fc84240ff859a341c02f873281cf00342a380ff021638441d981c5028e0be4295875906c60b44073410b81fe151c006803f0766094c085813b02963d0c3248e4b0f023adc43c82ab06c60854495866317d5045611a87a6821703fc2a3800d007e0ecc0be86491c96393c1548363001635fa082c00b02e635fc8498075206903fe2a3800d059a341c01f871900be1ccc69d90731c9601942c140e798b2191431f8617094642a43ca40bb959626b4104881680c71d9c1dd405f830e23ba01fc3871ec900465008587140500360d68011001a042c01f8203076202ec0b48175060223ac6ab8c71009f0ab4153863f04920224385403f8d0a039a008c1a9001a00440d7854702163102008c00d009e0e24008803f017605940b4817500be018c46386450c7e128c17f830105a22312031c0bb02ea0e244958dad00c603fc629877f094503fe0b481650762060c14786ef04ca14da031c3890a8a0ec465f81d505fd017e05d83890762226434d86890c2e1f4a027c1af04a6003201fc0ff020a1ccc85b4011859a05ac68380bb216e03fc399400d8352306c00680e3007e0bcc7e48179051e07a412c803f05e600340718fc9051e32240bc804f00220f94113403f991200fc4758d66807f06bc00882f302f20454644810b0a8e003401f81f30a5a435c34a86850bb21abc0d28425073a178c298870d00be175c116806308ed04562a3876c80c711fc115403f801a038c0d782f31912) (ReplayFast.packedGroup 6 0x17d201fc2db001a006c15a82db001a00fc0db801b0216045615d8a58807f1eac08582db001a006c01f850f022a055e15989fc822b00fc28789c0807f0b6c006801b0216004c166839f071214c4498854f01d2208c406803f056625f450089fd028e17dc34c84971a761a24502872b050202b42a086ad07da330a01fc2db059a003400d8975007e060429585f7015a1744416847a8027004c287824913e1004e1cf90bb0026058c15989ec821706fc08540f98f7603e485d8163151a1a64548410b837220dc16d800d003606e43018453131103e6274850f0c6e08645444075873e42ec0b1897a80e701d4579405985b60034027c2b5003500fe1cf89c50d322722009c39f02d20722006c00d009e004c0df81b7145e00f61608a268027003401f803d03e632040f581e9009e004c4b8404388b608ea01ec04f007e003402c83b7007a06dc5138a3706ea01cc24a8a390256010a039c1b7146e151c0188a2d07260cc427086b905de01cc2ef8a24807b01641db803f029e00342a3803d01f204940e240f9809e00344ce8059044e013c00680f90a26267a07cc4e10a620edc2a7825302150166027800d00b206fc0db8a2e80b3013c006899500a306e44b8404f807e014402c81f301f2041404b8c8103d6053c34b88eb037e003408a8173059e40b41a888730a8e1db407e804e81f3053c34b88eb01f2081c87382a706b640b208acdfd0b7e0d6c16790f70cdd041604e914e80b30414160810500a206dc02c88d4820b00fc02881b7037e0414018889b022a460c54c4115807e01440df81b700b2041416680310756055c4118825188a3bcc129811482af226c2a38771029e2c145af82030bbe32f42708ecc820b01440db81bf01eb2a641338a8480db1e6c5424059807e01440db81bf029e151c04e8073012e0164160853500da30242aa4097859a08147a98d07012e008407a826503b9016644d8535020a01640be815b02ae00ac4308eef033a0e6c8c18bac82af460c5e64059904a0164779802b02c62eba082cb5f04ce2d32039c1bf029e1a7440d8dfd08820c1463e88eb0ede0d6c16882cf03d6185c039824f11b501b60b886f914c5016629a88231dde15540ce839b1509014601f80510d2e32040f9830503d60164009c8c30026352202cc547001a00fc02881f3038a32040f5814f0d2e23ac182837f074e40b416882cf00d9014601e8247007e053c028812500b20414160803f048e00f4028814f024a01640ab851316e2099c5aa4157a3062712082c1b91402460c2708513020a2eba02cc82300b20b044118059007a01440dc824704a6089202cceeb1dde00fc01e80590aaa056c0a78f7a80b300fc0a7803d00a204940dc824700b104961c38209000e41ca02cc253024901460ab803d048e00fc0a785470496162c3b8837f00b241cc02f82cd1ea6341c028405984b2144c02c8a8f04cf13840824259a3062612125c00d0a8e099a0abc00d0a8e055c4128ef310463bbc01e82470a6a00342a3824b051e222c08a8259038904562a387670e220452147c24b10463bbc41282470f363bcc0158a8e84cf1c440e2425986fe23e2125c8231dde00f412385350a8e26f41bf8711049623e43b3424b90463bbc3cd89ba824b151c3b387110249091e01f824708b6089a123c03f001a151c113823ba0320712113c03f0d3a053c01e8305088231f4475835b05a20b3c0f5806d8d5e1ba201fc03f036e01b2085c8231dd626841f7899280db0034036810b05822632085c00d00da042c01f4209870e0b347a9805f1a0e315c010410b8372265205dc39b1962058c2e28bc480e332c40b1824b217501b601f81b701760b0401f806d021602ec10680710412089a0fbc1f7139108360a3838703020b341d586cd21e507de65889ba817700fc0db80ba827f2d341068b58817700fc036810b027e07dc0dc823b10b202ea11dc3b30e32051c1c38181059a13d48798d3b116507de01f806d021604fc0fb81b9046a208c4128eef1de61e6c08a8eff13d908d642289fc844b208c4128eef1de61e6c08a888b13d907de01f81b916c208741d18dcf196242ec3568235169904fe0dc8bc28217051c29582f90d2207dc2df8ff71ab616a4009406d80da08ec112823b021601b401f8147036e04fc01e8169048e1214334424786ea14d412c850f0a2222c45d9833101463024123425986ea14d4051817d02b6091c446833f06621f6a11dc10b007e06e4840410b84760b040854249820a284a11dc10b072e01b429a803f047601c42a790bb104a3bcc0db815b007a058c37f90868477042c036803f036e04fc113850f16ce04145a74227872e072685d81631375042e085806d007e06dc0dc813f0176143c1138bc0817714d405d413f836e0d64056410b80da00fc0dc825280db00fc03681b70216003401e888b027d042e01f81b710fd01b6036803f036e06e401e82c1140a222c658810a80db00fc0db806d007a0e5c4e4888b19622d3c287823a822b00ac5e740718a26143c5b4406d807e06dc01e81b916c22d6c445850f00e100fe01f800d022a289a01fc06d0492072401f422d89ba297201fc06d049208b401f811504a3092c26e8cb1169d092e26e8b6a849300fc08a816884772d5c34c8b5284072d7c1158b6080e345c45af403f8a6a04540368a5d102e208c775803f0392)))) (q (q (q (ReplayFast.packedGroup 6 0x14d4004800d01520b040b88a5514c604fc2ab855114c211fc04f805d11a902a60548009058213840288a60815300fc0ab8009015214441608a5a815302a4027811502df14445184115801a013c08a82c115aa12042a98825105e3bcc3c4856b10022b6456885230756075c51d82c3157a3d5410281dd07ba21d4155816f0641075e4008ad1073243ac6e782c30c661ab43ec8abc82af00fc004803d0152055c160817100a20d34530859314c905a66d483f3094905661f983c4815305640ab4009801205a4043c1a514b100260b4800909ba2a52004c169152a05a444b804f001228bc29a854f104e1e1c4128ef3001a29ec52c8a93026e021c7258f430d5a1d5c54c867b057e1bdc522832d11ee2a12043c1690902296430a88970a6a153c4128ef3026e00344118eeb0a8e2a7422286ad013e123475f8ebb0ede1ca40a18a452232021a004c16900122a52011ceef1dd6220c700400989ba030c2148169112e013c4698a95145e05fc29a881710463bbc775834d153a1c4c0c887c11c02111431a805b0d5a125c021815f20ea039405485bd004600220c5ca59031629ea0eac32b00c5072629a81570582296c282813f904620bc777878905861554400813e82d300f40b482c1045904fe0ad813e82d305a40ab41a5856a29aa0c5c1f1148900f6027803c82d3056428782c114b905661cb853506e642ec0e8815b06560cd409f4157801a235a09fc03f027e3d5446c413f858228f208ac2c1159d044e0ac81851c79039682783ab001e0082044c1830a8a09d41da80890d26170408940898306148423d849d076a09541f4859880eb164c505407194061aac4fb4059931225e44be85931309015e7178ebd099a3aa2028c68f013e0f9c1ef849118da187c25e404f835206b402781af12f9013e0d6919680872a741f78a84807f0aec435400b801645cc7a880e48027061424e847a8023058c0ef400d85b6003401f80110b3e004a01fc1bf001a00442cf80508027085c00d401185b6003400d8013007e004428981b90349004601f81b700ae01d4021804f007e051c0098011001a016416d8071003501d6021804f05b600fc0098011001a006c2a3805700ea06dc0384075870e1db425f407189ba055a02bc043009e0b6c01f8147070e004c006801b073e14c485d854f02c6209477982b3036e280c4f6834b0aed010e01f8057008606dc26e803f028e004c00889c100b31a5c0eb8c81060e07cc46183091a9223ac0f5849b06b63fbc1408be301121d52021c057007e0b6c006801b073e004485d815b0b6e06dc0214057807e06dc02b84dd007e00444e084ff03ed015e16d803f001a006c298854f104606dc1fa89c8809f06e401fc013002200fc864833d21ad00fe16d800d009e0b6c006801b073e004401f80570b6e1b2c0ad90bb00b20aec10e883f03e501661bf88f080af00fc00982db001a006c008805900e2151c3b682bb00ae0872038c03f00b20b6c006801b0a62153c4118eeb05761a8c5b04059859a00441bf902d03aa0e941668823188a299201fc03f00260b6c006801b002201640388075029e1a5c15d8773027d01d626e8531043a2da43438b4e80e30e7c85d816305762d3202cc0a70021010e1cf81c8807f010c00982db0022003400d85470eda00fc02bc69710e607ca021c1bf03ed00fe1cf825100e2015a009c01105b600342cf801b0a8e004c0a381b9036e35441e08043007e143c0ab89c0807f00fc26e807504a1004e02c801280eb0acc05d8ba880270b6c0068013022a006a02bc50716ad004e008818b09ee13bc43187650af61a4438b87090e1e17a482a857f00ae18ac2bc85fd00aa1b72008c011001a167c009801105b600342cf85f50035004e0db81b92159004600982db001a00442708075003606dc3048a0080270b6c006801109c201d400d801305662a62009c01109c22982008c07500260b6c006801b0022144c0b481a5836e271c1598a0282d3004403a801305b6003400d889b056605c2008c07500260b6c006801b073e0044298854f217620940b18ef302d20e1c0db81a50566280c4f683bf22f506964dd89bd138e23b4256416985b60034298854f104a3bcc00d807500260454159813780562a6a03ac1bf00ea06e40d24075837201d40df883680eb06fc16d800d0a62153c4128ef300360dfc00881b9002601d4256867112ea45ec4c3410b89c22a62009c2db0022042c0db80130062003400d80f50566295c1338a608217004400982db001a006c08582b3026e099c5004137806227b2085c0110216099c4e2410b806226ea01fc39f2176058c01f89ec80e70acc500403f856626ea009c1bf05b6004433981b900621a74006801b073e053c298801309c23064606819d0f5a21c42f98ab8802720dc1cf90bb02c6141c4fc4011801a14c42cf803f0022004c0858073036e423a009ca33146e289c21b8a38802300fc0088137002606dc3dd4137836e4322009c01102160b6c006801b007e14c42a788251de606dc0098aab156e29841378a988027004c15988108027298c52e813714b100463d582db001a006c0858013059a00fc298858f002217dc1598671138a137c4e3410b837e00fc29881b90b1d00fe16d800d0b3e006c01f810b02d206dc8628a2e82d3042c01f800d0b3e42b2085c2db001a167c01f801b0372) (ReplayFast.packedGroup 6 0xe8c4c288370d31066e3af81b28317002408581b9203200ac0b8874f10c23bbc0c5875f0f3630ac4bd418b8216002480c802b03721d3c4308eeb130e184c006897906f220dc0b885b1131225dc20284450c661ab40c5419189da25fa0c5c3ef057e25ec3ec897282e3013c00481b902e1062600482770217062400481bf12ea00240dc810a831306e4004410b821600ac4c0410b801206e4006802b0216062409b898683131f444f44171805625c2014d1510052066a085c009037200ac0858171001226142298535081e208c7759187131105c6015804f12e1042e015800903720024006804f12e225e426e85350eca0e0c287800d0a9e208c775810b10e63c8c34686ad088a1e344c4410b92e639c408541698a1e14c43fa85ec82cb279c8c389ea82af3c9c4298a388217076473440bb87b23c9a015c1bf001100465478abb00222ab2004c1570176055c004810b03fe0594015810b02ae013c4ca85110a6a153c4118eef09020afc15a89a9139e099c2b889ed140a0eac26b8f4282cb042c0048157140104ce33d849902661b6a024c6f5108e41e2014c6ad225100260ab80bb02ae013c015810b001212040b284ea8013042c0048157140500262988009071e00ac01481490d1e3e3417c84c30c0a02dc1e6803789021b9c28240298012055c085801f13fa05a442288231dde209440184dd0012055c015810b02fe05c400680490a221854240843b087a106420d8029095628141d181e1032218e470086bb02be058401b8e691cc61ca47324029908a2094405849709ba14442588029108a209440584dd092e144425783d1079e12c44118eef1006120421e84190836062470381c703162e7c1748e0a83170e8c0f081910c72380435d856702be0584318402985f237d40bd81751b7e37c40148df682e314c428880b705f227f4098884509ba125c240854d10462094338880b0ab610b43ab87cb0e2628120b4c10b02ae013c4ca4159874624c426784328057055c015810b13f5055e0ac810b02ae0b040b4837302e105a608582c102d105c61cb85350a0a208c4178eef0f1215540cf880122c6056c07489bb066a18b47aa89a282d300344dc4159858200ac08589be82af0b04027810b13190456299811480bb0e5c29a805c811f14c4047413d827a27a20a9c38f0af904fe4cc8137133d01d603a89e0818f14448c1408f89c221f2015c10b02ae26f4015808f02ae042c0048531108a04fc2948a0313fa150400990b9029211fc1a487730236031c6d283f31dc904fe015810b011e055c004804f108a27f40a482971402422423f81528057042c4128ef310463bbc04781570012013c006899513be00ac3cd8a0313da0e3c09f81491056033417c80c70c5a1a04827413f90463bbc4128ef30056280c3a28a010f3627b429489fd09ba19ec3f483cd090a408c30f82b50806273a047c157011e02ee08589bc811f013c0ab8af5021600242a38995140a056405d8a010ede44440b488710fba103c4fe8149027e0be4224844f196227b4066808f18d905a68c38a0082b300344ef8379140600ac309886100460c2a05dc1570216002414b89fd0176208c42240bb82ae042c0278995140a002414b89fd0a1e3bac89289cf1dfe02ec4f6415782b20b040858009009e00344c689b90a6a0e5c0ab89c902d205c44e28557230a271c3ef838f1dde067c84480e908fe1cf20b8c16902160b040ab89c9009e263429a800902b2052426289c70a26154423f89c70a26013c4c683970a6a1be40cf8541023603a43b98d371f9905a608582c102ae2724027898d072e00344dc88e5104620bc77787890aaa20048c283b902b626ec4e283350d960c944d182050c59055e160810b001a26e4004815902ae271c14b85931389055e08582c1009e26340ab8535001a2394289855102cf144c28f41598582042c027898d13820e5c0ac89c9108a00344dc8825105e3bcc3c48597230a271c4e285730c5905664e0884502af0e5c29a800d11ca208c1868eef1dd626ec0cf834105323bfc4db41538302150413a841f071e0be40a9882b0dc904fe1c791110c321dea09ec1d513ed04de2548844822b0e640e840918bde0242085c1b7001100fe1d1839f17150026004804f1ef1002601f8a59001203f40d240cd82ce04f2061c789114d00fe027803f1ef1021e5478597151100fe00480fd007d01b6436856e8013013c2a380090389017619b889c807b435c5528aa702562a8a004c009007a021a028c16d02f900260668535007a00240068a7b14b20de402e8051069a2a4c8c785051536208c777806d021501461bc8a9d01862a4c0288a9b026e226c2448613080a21843198eeb0692010c0ac8476818714d428884810a0a377c4118eef099e3802028c4e100a22a6202ec00d007a29ec52c8379019a14d402e8a93231e141454d88231dde1f34061806d15320afc52288f7055e392c54281fb0d5a0e6c164832d062101b61de806c818700f4066853500ba2a4c2828823153a3bac77f804280bb0d34006803d14f629641bc8a9d00ba217c54d405d81860024290811508fe107c04f83df0692046c636805d08190456066803d153a0e8c29a800d0aa6208c7778eeb033a056c244818b1eaa010a066c03d009e28ba02ec0cd0c3205a43d780e0807b00f402e81c881531ffc282405d807a)) (q (ReplayFast.packedGroup 6 0x3d34725864901f60ffc090802b0e85046629891830fb6154207dc25f07020ea438c854110d2392c324810907fe207445686270f463e8c311818e81f327d425d89f6814f0024053875b06c1029e0d781b901f2029c0fa8137097600444eb819b13a5029e07c8011001225c41cf811912f2029c008811912f2144c1c083a9130a460c13384e1104a25ec49890bb10160b34074815b064603ec6118981026205c208cc011097604dc4c2819b130103ee0a7838107521c6483980cd01f607b42048021030e015207dc2cd02da0c8c07a831e81f300444c340f5859a150417d8d3b03c614bc10f87b304c503b64cf84bb1339030e01587c88153151c00f81c481431494825409f86a645da04ec86109b5022e2a0808a81073e6c16b4011837e0042040c0c101f500460db8009002206b451785350102020c44d8a9b0d8e13b454980d3026e028454a854f0f623dd2041c083010200440d68a2f00124404535839f0a6a00241628a930a0a208c777819d104a144424080f101da03ac0948a9902fe234c0af84e101ea023415c8a95148a05a404e81350d8a12346e98bf905260b9416e4083810200440d68a2f0a6a002454e808311362a6c2768a930912034c04f8a6b0142141a041ca9d0012020c53588a5058a2a4a041c0090a6a097c08c8a9303161412040c011035a28bc29a800914f60e1404080a9152612042828823104a3bbc77980831536463c30883431f520674338815b0f362a142db84ad153210ac54a40838a6a02a4549850510463bbc53d8009032e1c1c0fa80f5073e0ebc0ce815b010502a653d800901a6108c0fa839f058a226c24480a1126242ec074815b02c6202454283af0d7a42ca050c4dd06922a52040c009002229ec1c281ad145e14d42a38a9d0746020444d876d01520284549850510463bac61e8042814300440048a7b070a06b45178a9d0746020444d85470eda0284054ca9d14f607d4283869909ba2a6425f8a94814312240cf8008813f03f40d3408180222a740d68a2f0a6a00242a386f3152622942828a6b10460204775804281171b2c3a8863d0c861a0c838822880230024008808b013e028486b80d306924322050c0110116027c00480a10a220b1407c40a18012097c08c85110a6a0dcc2ea80a0813f14d4054809f01860aec53a84ed14d9030e04f80a9057600240698a75069204dc537409f8152027c8808008813f027c15d8a75007a29da04fc009018611fc24080fd013e048c0698aa5007a2a9a061c5352116154407482c3105e1e244008053151e00f454840a9872e14d400480c3220204a416282bb14da02a453940c380120e5c29a8373009e030c16280f90902141484582bb10462094414882f118229dc77787891bbe454c0ce80cb22c503e615d8a6c818700241cb853506e6013c148825f0232175406184810a0a422c4118825105220bc7778789033a458c40088cd1522377c8a980cb8b7618d432986510e26016c0bf84d102be1aec3c1841b01e61e8412e85a70a920d3c1e981db05be166a061c53506e602860ea8a868117004404582bb035a28a2045c009035a0dcc0458a39034a06b4299918f058628c407e8489144a034c1e1408b834a097c08c8a310a66141441785d50185020e0e390b2802305bc0418011059614d428288251de613644118009220200247778abb187a2322008c08302de00240088a81059603e401ec3770a2614d40b387bc8023020c0b782cb0012004488080090196097c1c2803d01a63c3c454917f050e001c47080fd0912028439d81230d5e022c0bd81791f82204a008c0090a8e0db4880876d0021067e07e80d3034d028607e825f01a612247838db0802300241c28535097e432400882430df221143cd882505861f5a041c083059502361c6852303a623cc1c68328810705bc29a80830a0a208c2888481211603a404680a081f3440454140a19dde0024050879b14f1023600485110902422c07480a10a6a141441183970a8e065c046876f103603e2046c009032e422c07480a104be3bac7778691011a067c8a98ddf1f76111c31986ad06b6411c2df80c1198e41f4399915d17de0854371419f85862942041c009058a29f40cf81f503662a9c3838aa309c2099c54382cd00620ebc881808302b60c8c0e3c72d04c60bf20d9c5f3196221c454387dd0062211454f419f8012065c0408aa719622a1a0b7c1ad145605bc15d801a82df00240b78a3906ee067c518918f0a6606968808a3a833f097c0698f07058628920b7c00904be04640cb8081146205bc51d8a2d09021b0474341978e320ecc0658c2703de237430286210e76006477d418b904620947758ef300863e842ea8a9a831313743f4418387562e8a0b8c515106502f61c580bc8057182c0154125828e0492009c521002500fe1cb803e8197032c382414d830a1fc2085c18309f503be0fa8b74809f09b402740e18192098200dc2db003503060608438817f0e2c5b981970a4a434c14340bd830211c2015c3630cd5000e05f8003017900260278009037200ac4ba404f809e00ac0c481710a6a00240dc800d032225e2027c10b07be00ac0cf81890e3e062c00481b9009e003415f897301461504242841f0692046c20a86611e361dcc89380ef029a03820c4c0090372067c0c4802b130d067e0158009031605c40dc89890372) (ReplayFast.packedGroup 6 0x13f2016c01b0a6a00e465888a50d4618ec4388c010fba056c4228a0713e200b450a803d13fa06e44c040398036007c15d8989006f06e4502402d801a007c2a388491c2e1bcc3448561107218a2011c08900bd000e011800303ea002401689d9026e274c2f38976805b21544bb4003804614d401680030d4621c43ee884513c600242f38978800700b40118429006e00fc289813706f61c4c1cf853502fe1a8c31d837d0b0a141c436886f10e23bac6008405099e13342648ef3039605840af81590c1a181c32b87c30e4a03ac20e85bd0cea1e5c3ce86310fda16e400183d50b8e0a6c0fe834f00020b8c1708038807f007c45b88710fba211450a80090bce261a01bc03702e220da01bc5350d4621c43ee88450c763004389839f02fe161434c850708fe13243e184170012149c214862508ae036c4c08fb30bd500b6011801f13d600b4511801f026e285c00485e7131100b6004801f10aa2622011c535004600b40fa84ed13a100b60168037037225fa01bc0230a6a229400f8a0f09da27aa016c2bb00bd008e29a817f003e00fc4ed888913b2274408b8713074600241c685050a2203c40f0807f1046209435d86bf0c6a3bbc011880b1c0205840af84d120ea106c07987a10a92169c30783d3006e02dc0168977095e02844e9403f807e022c05382bb00be22e480c80a9114a141c26e8a068153007c04440a7803e28844528a0a807f007c01f89db022e15c2045c01f14462294506403f807e22ac1cf803f003e1a64044c1b9131100fe36f801f007e017c03a85110d32228203ac075141d017e00f8a0513f622944e7402ba13e2652014c9f709b227ba00fc01f005200345f380a70022151c01581c480b70e1402f80ff059a41cc68389128057007c00680290e320ecc61381810fc63bf4015800d04be0ecc05382531c961924364402b803e0034014871903020ecc6138905070a1c1c26a858d0111007e0088009005200ac00f8be7132100ae298801f0056022c35a805b0052029c2a389e90df21e6c41089dc81170044004802b00b600a404583b304be1c641c5801f0a6202a45b987b90a5206042f385aa815306a457288e315d1022e0148181011614a45b985e7027216aa045c05b0a62007c0458377231e2782045c531005600a400f80a70a8e2e8428288231dde20843cd8b9a80570044004802b003e25e2015c02900f600aa044ce4b0c92030a02dc011003e029c4ef40298052007c16540298022029c2cf89950112007c04580090a6200a40538bbd13be27ec282882312fa3bbc02d879b09ba27b427f89fc811700a42cf80a7015100a600880290113029c4be801f014e002461b89de8053167c05380090a6225f401480fb0232208c7778995014e07fc02dc38b003e07d4053839f0f3624c40ce89df13da03a40ad8147075e335c07a90b28053167c053805b132a007c053826713be02b44f6401f803e022c067800917ce0044298802909da04a404482bb13a104a600881370576274a067c011001200a40948be70b21022e00f80a70022002401481290116022406a408b814e00440048029025214c4098401f802205bc00881a9001214c400f85e7026a022c2768996811714c4067837303aa13b4014808b13dd007e004801f027a14a40c0847b0052033c5b9813902ea12840a98137133204dc298837303aa27c200fc009027a14a40c0847b0052007c29880cf06e60b6c5b9813902ea12840998153875e0baa09ec531026a04dc2768a06826b00a400f8531019e0dcc16d80a70a8e16444108133827a267a067c0110a6200a40678153014e00242f38131940613b44fd40cf8052007c06740d5940604dc4fe40cf814e08d405382db104a3bcc44240298022033c0148984819f06a406780d50052016a06ac0090a620dcc0148135133a075404689f4819f029c7bc818f02de14c401488b1026a0b6c08c8823105e3bbc3c4805b057620044eb8009071e06043a18e4b0c92023c0618aeb01d21fda047ce4b0d9e1b44324838f0302033c3a1814d0e5a203c29780c30b1a16b406a828a80b7029c50040298022002409a813302620dcc02d8029106e023c0468be7114504ce008805b0266059e4228980826720bc3c4813100b600248c2839500522f9c4bb413180b6029c4be405b835200a6008813502de05c4004813500b613842988029066e0dcc09889970a2207441c9808d132504c61b9839704ce023c288808d13dd016e0048029026a05bc024c4e10a620cdc1b98de1230607444138391072e0e4c3c389971332264c16184810cf63d642a6898b0d5a04c402482f88053065c014813480570e3c0c0874304be0ecc725864900560aa2024c00f0df605b41054029814e13842988995112227ec133851113da460c1d78823104a209c777880b0f0e059c4fe867b02660ce44d480a3009200a44e7404983120f4424b85112306209c3c38823101a3bbc24084e1073e096c3fc86d900b603ac31887fd00921ac435b8574832f05bc0c7c1710269062e2f3800882e32154004416f814e3de20b4c3970a22023a0b3c0a7132a0024133808d13d904d609a80a704a504d60b38011026a12ec15d89d682cf04d405380110976280209ac011143e04d4053833709c2151c3b88e8e826b029c0088a0281f72ef45e185e71135029e0088009014e2f9c05380090702))) (q (q (ReplayFast.packedGroup 6 0x208c79482891dd63bfc02281930c661cfc8c786ad14620324072405f8036261a028c0030012216c298825f019a0eac00d801f1576144c1bd84bb0a9e2ae44128ef300be1c9c39286050ce23ca41f480c901ca0084380821100d6375412b4037805600dc299801b106e00e62a788231dd60fbc4bd4037806200ac01b9019035e006c41b8985045625c201bc00900561c7c018801b0006007c41b897d01160e6428190eb0d5a18cc01c4031803600c4864802b0a66153c4128ef310463bac01b83ef010d00de0158031003643240018009006e0dcc1cc811521d60cd43198fcb00a100de00d90c90a66153c4118003006e2a5477f81af146500de00d8003003e214c54d8eff035e055a018c02b006200dc021c6ab003625ea01bc043006e208a021c01b02cd00de001800904be006c00f8eeb00860e9c7dd81af017500c60018031006e00b202ec01b1ef100de1c1801f0012097c3618e170c4a44fc75181e720b21df435340318036000c88180370a62153c41188251dd63bcc01f83ef001200c41b98399022a43ac19a863300a23f2c04340518036292409b8a4e806300dc00d91030a62153c412803f10463bac1f78ef3009e00c4043404f803625f2018c03f003600c201fc01b007d00de00d9103005614cc2a788231dd600dc1cc850321d61ab431983ef003625ec00180398306084c1d58009001e0e3412f812101ae1b8c14688fd051100de00d802b006e25f41c18003074e3e64001800904be006c88185330a9e208c1d38fbb035e22f201bc02d0036440c01585330a9e208c018c003035e3bfc4b8402d8036000c2a38c3a8057006c01c40299de61362011c181028e41cc00388e08037004400d8181000600240d485310372008c0158037009e00a44c8899f186e0ddc8c78996805300dc0018181001206a40dc8023009e00ac6588029007a00b2014c0371962000c0c08009035206e4011804f0056212c0188ef300a230dc2ae802880a300f44f4404f93be26542ae8cb113d900de01580090372008c298801f13d6288c5028c3706ee463c507402b800600240dc80230352007c295827d05b227ac4c88cb100922772011c04f005606a401186ab00a200dc4c981a9004600ac02780510316433c01b86ab00623bcc014403780120e2c05080c502921494001825f006d014609f86ab07320dcc004800300a204dc4f88fd3087e0cd44d640518012000c0388fd310960dcc50a89b309ba0cd408a4023809e00ac00481a901aa008c4ca404f805614c400180090352097c1c5801f144626841bd8137142e14940dc81490142281406281d513f200de1d580cd028a01ac028402b85b6000c00481a9071614ac0dc827d0f6e00ac01b86ab009e1a3c0a480a11f1a03147fe80b9093a02640a2809100a20b0c4d3404f8012000c0d487b700561aac02780491325013e004800303521edc0158de10d560e641b9804913de27c426e811521760e641b98713006205fc0e58531009e000c14884810a0a07848a9908b019620a2024c8430a56097c1c581810756053406b81cf028a1abc10881090f9100de004800303721edc29581a913f626542888cb10902377c4f686ad029a210c8278144805714c4001801f140a268445a8a0f06e614440ea908b13f20b0c07485951369006e0088037003606e429881a903020124015818b219e01745008a0b11c6287a02ec4e10d6621dc34c402b8a8e007c3b5853100121eac425854f104636340154049800600240d4825f0716060400f89eb144628845028075028e137c1b380071691006e0dc8037000600240d480ed071601241d18cb101f20eac00d85250142033406281450422325200dc2db003e006c425813700d9012602e8048806f004401b81b9071e1c5c0c08003003e151c004825f03521edc03a802b1046029c06889e1018e279a053c7ab1bc20c3a015c003003e3bbc775802b1dfa05944c840758006007c4f58a211342238413389f8806f00440dc8171006e14c400181a900ea26745058cb10a0a27d477f882280eb164c4ca89fb090215c201bc03700bb0b6c00f8a21140a06a40c5837300ea05a44d04049803e288450b8a050352143c1b9805d134100de00881b9006e007c2a3876f0ab644442d282db0d4e199c89f801f003621144118eef1dd60024001810b04be02f41d5802b88fa00aa01bc01f144200240d48855009200da045c9871f660162001c59f000502264bd8e5302d603340838101094a21ea03fc01112f901b634c8a1e80bf007c29884ed154d00fe00f8011131100e600f89888007004400140318a6a01b2016c9f709fe27a2011ccb107160284062814913da033437d809900a1006e4f18a13142e164c4fe40038006007c4d09169131e2294351899710e21f7400d8991001a21144cc879312e1006e00f91690006263c4d086a310e21f744368ef3114a265c42289990036267c289837b0b0a11fc26d401b8006007c8b4898f13421a8c43887dd108a266445289970742007c4d0800903163ecc41b86991339000e001801b001a14d4016814f004632c445286a30c7621c460087ad0fba056c3e0901b01d200c4070887a806300340188385219e27bc0ca8118806300c444389ee804700b40068535003e00e451180230f262622011c01f141e463c1bb80228073003400f8031110e27e450788b502c6) (ReplayFast.packedGroup 6 0x11bc03d844b00e10156026858100fe390c04383151976434c00383f700f208e401080ab01620c9c044850900aa0bdc3858011221601ce4e2807313ad0226055827b203a146c07b803880ff001c0268581011601fc1fd817d000e01342c0808b00f208e40d1808908ce12cc24e817300120c743858011130902260268079011203f4721408b8a3200e407e804d0a3200e403c8e4301130334484408785420c647214085825a45ba040c49f08de1d3203fc4b508cd01ee096846680b7016c20a404b8096147401c4075800600e6004803880db070c032406b8146046c24283df18da181400c823080cb06e40df803880971474025405d846608dc73f40498a36107c024405b98da17c2029c7d51d0501461d7890a808b132c2668e34806300c41ce40438732205201fc9750382014201bc11b094100b6243851b0ef20472002c00500ca0da41ab80190c0a20d2001c1b7037e000c880804f057600b2006c6d50fbd000e0db81bf009e000c00681b7035a01ac025805d007a014c02283770a760f2c02d8037005a01b421f40378a760f2c02d8377098e00dc76c803e800700340db81ad0006012c03a805d0086014c02283770f160aec616802d06da016a03ac1b7037e013a038c6590926195432e8ed68007000c006c1b7037e0032001c0c101a601d407e8489037e01c43d2800280eb12240918179012a04bc278885d07f6419a038c0c1029604ec04a8081024500de0a7838520e6078c15b803680db0cc419d805b012e00da001c00305a5012e001804a80d7000c57e406380061faa02fc003090501760018ab280b7000c5454053800628d2028c00314bd013e0018a96808b000c55a404380062a8201fc003155100f60018ab08073000c4c140378006292a016c00314e1008e64f8d79099a352a00fc769037a1d9a00dc51d0ec6156200ac71b0e3a0e72006c003152e000c0e0804b1566000c0e08a7f001a07040d6800306ee28d40228a8a801b000c00681c10096208448f400d800607040258015174a2f641b98399035a2bec15d800d172a10fc19a8b390582237c5b64015800607040d6801b174e0b0400a82bb168e03bc46f82c31631006e0e081ad0036000c57e8377156a28d415d8a7101fa10fc19a80531229006e0018ab5146a0214545400d80062e94006842f177100560018ae719622e62008c01111760d7c74886eb1db50046338881f06be3b2c3788e92801b000c64340098372000c0dd89ff0086000c01f814716e600240d48011001a08340dd89ff133628244f983770a2e058c00a8a1d007a19c468985f7135e0b1c1978f4a802b000c01f81bb001206a44cd89ff072e003410689f302c614e4008814716e6282401c81a101d230a40c083b30c9a3d22008c011037600b2008c03f0012003410681bb0e3e06a401b400d8352000c01f81bb001a00b4008800913fe28644cd801f072e0b340928155135e24345084011801a00fc0dd83870012097c0d48023003e00b2006c03f0376051c004871f0e2e06a417c800d0022005416681250eb1005600181bb0e3e06a438b801113860dd400d4011807e06ec00481811dfa004400a403f837600fa024c53d0a1500fe01f800313c900fe0dc8049001a00fc00189f306f606a4022899a809300340018009058626bc7a981e50085011629c81d4807f000c50d804f001a00fc0d48003133602144f9403f801a0114004852b009200fa027c003007e0024027805117b2317c00183730a7220840ea8bb880a30024001807b1439012613e8048809f000c5e4807b179500fe01f80031432164c4ff403f8352000c50d89ff143a00fc022c00300870b044e1403f800627fc1b9899b0a7200fc0ea89f2807f0024046808e807b334c392403980521ea201bc003005a35444cd89f319622872016c0031435007e006800306ee006e4cd8a1913e614e41988062802b000c0a3899b143628644f98a1108c60be419886b906260c0a008c0031336286423489f2801300240dd800313a9002615d8008801b000c4ff4009800606ec0dc89fe8007151c00f8009001a000c00a803d0e3e1db401c803f0a2604ac12f8011005a0ec401b8385003625ec4c286c1097e039c281403d807200fc004800d0006097c008802d076200dc00a801b003e151c41b898712f61bcc360873512fd00e6004800d0006004400a804e806f0e141d687b502d6193c3058cd6805b0024008800d0006005402e402b8e2e053402d40098022006c4bc8011005a002401b80390056010c02f837b007a06bc00183a70a26097c00d897104023eec23f809c807b017c00d897d0d5600f404489708087137400d8980807300dc02f85310036064201bc01100720e0c00183a71f32010c01684e1007200dc00d8a8d196206bc51b4043805a138401c90270036261201cc011007200fc021801b00fd00e6008802d09ba006c004803913020e34291868f1f1a09f430d84e520e21c2c2f186e28073006c00f8058806f007c5104031878e41c2016c011006e00b429880030012097c00d803100720e9c02f85130a9e208c7758fbb07de06bc5164039806214c400d80450a2600e2022ca9b0d562a3a018c5310036007c5488abb0a26153c411882f1dde1e243cd88011e4d00b601680370062000c00481af0a620e0412f80cd0756006c028805f0a260dec185854f0c0a)) (q (ReplayFast.packedGroup 6 0x27404d8007083e101c0bc802305da002c1208030804700bc011401f810602140448087013a026c00f840d007a40fc05685c90489007e04180850112021c04e809b008e349c00f841300ce0f847f38647048a014a00fc0890136020c0438d27008e01dc042809d011616842e48857002a08c4050804900a640a400b84a08037026c048808300ee08840c38185086a181480680b1008e008403780670826168400f865b00a9003e1f08014800f088405d800707f2088400380bb208e087c1d580790106022c03b80b11f861674038823d009201ec00f8731001e006c38180330d520fa406c836480673c6c237867c800f088400380bb208e087c1d580790106107c0458077085206ac03e83fb01623f0c034803b0112021c0bd8179016e01ec026809f0fce00d402e80630b6a08dc3f78e891c1a388c0198e9080c7391c7248e031c8a1bb40314035846609047268e1b1c1200d473640078176001c05c40bb8136213c04e40b98162049c03240b780ee36a4261822f093613e43cc80210b4a01640a88fcc813f027c191800f01ae0d9c65a405b8942016a05acd8f12e102ce4c486c112f502c603b80832045017602e8e40815f272c7cf89d8815b00ec03b809b2046019c7f3859d000a014a02dc077030e3c32001c05b0005016602c800280a7014c00140498092000a016c02d0005006e00d8002815306d400140a79102000a050c53f000502763e28002813713cc001409787b6000a04ac48b0005024e22e800281230934001408f823a000a046c4610005022e29e80028113070400140858362000a041c487000501fe3b1800280f7156400140778a36000a03ac0030a7a1abc39c808280e7127c14040718b3a1732032cf3d000501863a487470435000e043800280bf088c11f827080b70f7c06f84150b3a016a02cc0b301563cfa01cc039037625fa02bc2c1009f00e40dd803e800700e40278003007d013e03282c1009d015602b8831099e132c71340538b1a012403f87c4809b099412f80dc800300043c8880700bd00c63df80311d02134c7464031899a014a013c027006216247694045858625f2018c4cd099638e2005c031001500f6087867e806f00543c74031808a38c42698eca804f3ae475784cf1c55007e2e58110801738a475584cf1d65001e02685af00f20fec1fb80550016390c00f8123006e0fac00380cd08e5001e0058e430a120b342d7804d006e0fac0188055000e16041fb83fb003e048c01380790472033408281c1036e008418c8cbb04d20dbc7b986d3002200f201bc007009a16041fb805507f6007c09180790472024c2278071010a11ac77c4031800e01342c083f700aa16bc2ed83fb003e048c0058e4300f208e41ce8031006e024c226849f0a1611ac2278070806f01342d783eb006e14243c290d0806f16bc02683eb0936001c13c809b04fe179419380770eb900c62ed85af073a01342c083f700aa0fec00f81230016390c03c82390a02110c057802108ca01c42d7804d07d602e40188cbb2035007e0058e4300aa01342c083f70bb601e411c85af007214f400f83d707d601c423c85010bf60e7416a8427004200c465d831b0f3e09ec0fc403185aa16bc02683eb0bca434403b81f91fae0c6413d401f807214f42d7804d1fbe16041fb8559001601542ed80790472007c018839d19e6123c3b0874708ca11ec7cd849f0022204c0394031803e00e429e85af009a3f7c2c083fb0af217e48a48085006d007e01c853d0b5e01347ef80070b020fdc2ac800b1c86015401385db00f208e41f5803100b218042ff9149096e127401080b51012018400f8e570fe50186003809b062e0634071401f8286004400f898480b30e7424d8df2806317e42e9820f0062126c390400b80aa001c026858107ee009c2d783fb040a01d403d83eb00b2002c01c8fdf0a7a1d02005c5af009a0fac0d6812301720a0c043800b020901662d7804d000e0fdc02a807500f6009c1fd8059024602e4141808707ee0fec09181ad07d60814005914e80b3001c2d7804d07ee015403a807b047200e429e80590506018202cc0551b2e00e429e85af009a3f7c003858107ee015403a807b07d6176c03c8021093a142c2fd839d01120d441ae9109076609cc0fc808b094a130434180588117050405f40899e920ab4284835504e501ee2c083fb00f2113c09186e10072008429e80a5093e174c1eb4075800e16bc026823900f60fec043808b03f201d47ef853d011205f40468465022502362c083fb02fa14f423284b88113001c2d7804d04721604013820500f6022c0fc80751fbe06c403c80888117001c2d7804d0b020fec013808704720154102807b05460a7c1fb80790e2a0bd40be808b035a048c005844d0111022e2c0807900723f7c0d8808988d611948058172810f06dc004407f893e1aba03dc3f700e1015602a85af009a001c2c082a500f60a7403f90d30842176c1ce858d01fa127c024803880f7015403f90d3000e01342c083fb0896119c042858c80ab01fc003804d04721604869805500f60fec03c8467010e03dc8b78020810f001c0268581047201fc869807b08ce11b42378e4301d201e4043801d020244742508665068e1c2c0088a21133a275c31d8d8e810f043401c407b87ee112c237807080ab01fc8698007009a16041fb823900aa) (q (ReplayFast.packedGroup 5 0x4600b8015073a0fc404e400b8112015c0174005811200bc02b8085001600bc00c800307e2214404386230c3a00143028083012601dc05080110112261c044867900361c8c4338789002702244b88985111e25e2008c08b00320fcc00b80910e320044009817700a20734030401382e605f2008c08b0112107c00c800300ee139c00b83f107e6020c050800702961ccc5a5881300b200dc7cd83f90b8600444d8400b8112188c00c809d002a026c0178003000a020c20683e30ac61dd42ee8077014222bc32480910e8e18cc00786050126001c214800100aa197c0128175109a07347798679057602ba002c0890032000c041809300ee0284048841f0e32004c04d809d232a019c3a386490e96001400f801d0c46214400a86650cda002c03283e308120dbc1c28179004d007678d8feb0815004e044808b0032000c04180930e320fcc1f883fb00ca00ec009856d010e037400e805a8027032442880170041000e08d808b011200640098083012601dc050841f005e0d24018803301560264160800300d6013a019c08b0692020c20f8fcd08ea202414083f305ce2d2c13a403187be020c2d2859d1e02130a00dc0891129006604480190012262200cc085003202240438970803300bc1608087007e00c400c80e900360364045808901063f343238641083e11d403b83f31026001400b807510a20f84058401b8116020c7e68641083e11d403b8065003645fc03a83e307e6204a00cc0890116021c018808300ee02d421986330ca23f3404e8019020600cc032801b0f8e114405283e30b1a0fc4040403381121ab406c80e5016500c6017802d810e00b2017c06d0112021c4be402d81123db200ac1850029007e03b847a8037020c14a4017830a006a007c775013a107c041808b08ea024420683e3003e003c0c28b010b1a3812007c08901060274048801f115e1724206800f07c60f8420f808b08ea01dc0248053005e0214004801709423e6c336902901261d2c0198031011e00b47f3806f02ba009a018c0890ada00c41b783850cf100ce6f18def09963772013c0890cf2009a018c0891942395401390f50cf1007e04e85c901061034048800f07c60f8403b80a10e0217bc018808f1602007a018c09d083e020c04584750c0a192c00c8052805f0274041809108261c048224023811222fc4c4401b8e36127c024401580ee01cc23d400b84d60a12003c01500160fe41fd800719c5005600382210172129c11080b90016001c200805e8017006c04e809b010601dc110801f201a0a54032800b0826417c2e480a107c60054029864a8017020c03b82210036007c8068065052a) (ReplayFast.packedGroup 4 0x448009011201b44be808701120004001898480030004025807f012900060428087011200040018039130e25c44c284d910c23bbc0028097023d00160448989011225c40008039130e13644308eeb224a25dc00d83b7008a0b046168973007e3f4c4bd4003810a022402b8089010e25c4003802d00060b0c2288973000a3f4c4bc804112f50016044808712e200b400281770015001e0448087131200160448003010e001c7b68089076e01141608004800f022436f8087000200e44bc801306e61f84779878b130e0aec4bb83b30152015a002c04f1e4a25ca001c0050112000404380e300060e1400682cd1d163f6c003833b12e616547b64007811200040718397000e0aec0158976801b02241cb8001010e038c001838512f60cc4003800b014e3db2005c089010e25ec1988989004614ec222804310de0d143e78abf058607ec4b980a321e9000e0448005072e000c000808701c625e419b8007001625ec046898905763f4c4bb400b8dbe021c0028199001a004a002c089010e0012003c0890036000401c83b90fc200a44c34005810a25c2001c087058602244b94001803210a400380830122000c00280b1011e0f841f1800b04c60324008802101320fcc04d809d001e01bc3a3800100a9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31729 : (runProg 6 (evenMask 217) (s31729,get4 s31729 0) p31729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h43 h56 h64 h76 h80 h92 h100 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u107 := (R u43 Z2189 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31729 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z959,(R Z4856 u8 8),Z959,Z959⟩,⟨(R u100 Z1854 100),Z6006,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2720 113),Z7165,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R Z3988 u8 8),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1139,(R Z5125 u14 14),Z1139,Z1139⟩,⟨(R u56 Z2044 56),Z6218,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2973,(R (R Z7698 u92 92) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u103 Z341 103),Z4236,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1357 u92 92),Z5314,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2322 109),(R Z6500 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3083⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4761 u8 8) u14 14),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z5533,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),(R Z6640 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,(R Z4902 u8 8),Z989,Z989⟩,⟨(R u109 Z1905 109),Z6048,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,(R (R Z7346 u92 92) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u100 Z186 100),(R Z4024 u8 8),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1191,(R Z5160 u14 14),Z1191,Z1191⟩,⟨(R Z2133 u107 107),Z6274,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2993,(R (R Z7753 u64 64) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u80 Z397 80),Z4296,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1408 u92 92),Z5358,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2360 109),Z6536,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z750,(R Z4783 u8 8),Z750,Z750⟩,⟨(R u29 Z1568 29),Z5623,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2551 113),Z6674,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1007 24),(R Z5075 u14 14),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1956,Z6106,Z1956,Z1956⟩,⟨(R u103 Z2829 103),(R Z7512 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z276,(R Z4133 u14 14),Z276,Z276⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5196,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2185 u108 108),Z6380,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u43 Z3018 43),Z7803,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z492,Z4377,Z492,Z492⟩,⟨(R Z1439 u12 12),Z5420,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6570,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4806 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5735,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6772 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R Z5099 u14 14),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2011 103),Z6172,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u49 Z2895 49),(R Z7545 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z296,(R Z4164 u14 14),Z296,Z296⟩,⟨Z1316,Z5228,Z1316,Z1316⟩,⟨(R u43 Z2248 43),Z6420,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3054,Z7846,Z3054,Z3054⟩⟩,⟨⟨(R u43 Z530 43),Z4619,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1492 93),Z5463,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2494 49),(R Z6604 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3300⟩,⟨⟨Z907,(R Z4829 u8 8),Z907,Z907⟩,⟨(R u100 Z1750 100),Z5966,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2652 u36 36),(R Z6863 u108 108),(R Z2652 u36 36),(R Z2652 u36 36)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z4871 u8 8),Z969,Z969⟩,⟨(R u100 Z1863 100),Z6014,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u56 Z2737 56),Z7209,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),(R Z3993 u8 8),(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R Z1143 u88 88),(R Z5131 u14 14),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2060 103),Z6242,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2979,(R (R Z7712 u92 92) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u103 Z345 103),Z4252,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1368,Z5322,Z1368,Z1368⟩,⟨(R u109 Z2326 109),(R (R Z6508 u92 92) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u80 Z708 80),(R (R Z4767 u8 8) u14 14),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1533 93),Z5540,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2524 49),(R (R Z6650 u64 64) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z995 24),(R Z5059 u14 14),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨(R Z2782 u120 120),Z7364,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4040 u8 8),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1196 u88 88),(R Z5173 u14 14),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2152,Z6350,Z2152,Z2152⟩,⟨Z2997,Z7774,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z440 65),Z4314,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5370,Z1412,Z1412⟩,⟨(R u109 Z2364 109),(R Z6544 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3195⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4788 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1583 93),Z5656,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),Z6682,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,(R Z5081 u14 14),Z1019,Z1019⟩,⟨Z1966,Z6130,Z1966,Z1966⟩,⟨(R u103 Z2833 103),(R Z7519 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z283,(R Z4139 u14 14),Z283,Z283⟩,⟨(R u29 Z1255 29),Z5205,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u43 Z2193 43),Z6390,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3030,(R Z7820 u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u76 Z498 76),Z4452,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1472 29),Z5440,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2446,Z6578,Z2446,Z2446⟩,Z3245⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4812 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5745,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z6800,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),(R Z5103 u14 14),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2019 103),Z6184,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2933 113),(R (R Z7551 u64 64) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,(R Z4180 u14 14),Z300,Z300⟩,⟨Z1322,Z5245,Z1322,Z1322⟩,⟨(R u45 Z2298 45),Z6428,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3061⟩,⟨⟨(R u76 Z543 76),Z4672,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1496 93),Z5492,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),Z6612,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3312 u120 120)⟩,⟨⟨Z923,(R Z4836 u8 8),Z923,Z923⟩,⟨Z1756,Z5980,Z1756,Z1756⟩,⟨(R u100 Z2668 100),(R Z6873 u64 64),(R u100 Z2668 100),(R u100 Z2668 100)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,(R Z4884 u8 8),Z979,Z979⟩,⟨(R (R u100 Z1868 100) u108 108),Z6022,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u56 Z2748 56),Z7285,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4005 u8 8),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1148,(R Z5137 u14 14),Z1148,Z1148⟩,⟨(R u100 Z2069 100),Z6254,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2985,(R Z7720 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z381 80),Z4260,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1382,Z5329,Z1382,Z1382⟩,⟨(R u45 Z2331 45),(R Z6516 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 Z713 80),(R Z4771 u8 8),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1553,Z5556,Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z6656,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,(R Z5064 u14 14),Z999,Z999⟩,⟨Z1937,Z6080,Z1937,Z1937⟩,⟨(R Z2786 u120 120),(R Z7377 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4048 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,(R Z5184 u14 14),Z1200,Z1200⟩,⟨Z2159,Z6362,Z2159,Z2159⟩,⟨(R u43 Z3002 43),(R (R Z7781 u64 64) u108 108),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z459,Z4334,Z459,Z459⟩,⟨Z1420,Z5388,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6552,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3202⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4796 u8 8),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1593 93),Z5662,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,Z6690,Z2575,Z2575⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3847,Z88,Z88⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5087 u14 14),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1971,(R Z6144 u108 108),Z1971,Z1971⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7532 u108 108),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z288,(R Z4144 u14 14),Z288,Z288⟩,⟨(R u93 Z1287 93),Z5210,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2205 43),(R Z6400 u64 64),(R u43 Z2205 43),(R u43 Z2205 43)⟩,⟨Z3043,(R (R Z7826 u64 64) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z502,Z4512,Z502,Z502⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6586,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4817 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1730,Z5799,Z1730,Z1730⟩,⟨(R u113 Z2612 113),(R Z6817 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1107 24),(R Z5110 u14 14),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2023 103),Z6198,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2946,Z7559,Z2946,Z2946⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4187 u14 14),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1342,Z5265,Z1342,Z1342⟩,⟨(R u109 Z2314 109),Z6436,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3068⟩,⟨⟨Z555,(R (R Z4751 u8 8) u14 14),Z555,Z555⟩,⟨Z1500,Z5506,Z1500,Z1500⟩,⟨(R u113 Z2510 113),Z6620,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3316 u120 120)⟩,⟨⟨Z930,(R Z4842 u8 8),Z930,Z930⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5992,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R Z2676 u120 120),(R Z6925 u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R Z4895 u8 8),Z984,Z984⟩,⟨(R u45 Z1879 45),Z6030,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2768,(R Z7313 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4013 u8 8),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u24 Z1158 24),(R Z5145 u14 14),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2090 45),(R Z6266 u108 108),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2989,(R (R Z7726 u64 64) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z388 80),Z4277,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1403,Z5347,Z1403,Z1403⟩,⟨(R u109 Z2356 109),(R Z6524 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z724,(R Z4777 u8 8),Z724,Z724⟩,⟨(R u29 Z1557 29),Z5593,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2532 49),Z6664,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3373⟩⟩,⟨⟨⟨Z61,Z3773,Z61,Z61⟩,⟨Z1003,(R Z5071 u14 14),Z1003,Z1003⟩,⟨Z1946,Z6088,Z1946,Z1946⟩,⟨(R u56 Z2792 56),Z7395,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4126 u14 14),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5191 u14 14),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2180,Z6370,Z2180,Z2180⟩,⟨(R u43 Z3009 43),Z7794,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u76 Z486 76),Z4344,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1428,Z5410,Z1428,Z1428⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6560,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3208⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4800 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5700,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),Z6702,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5091 u14 14),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1975,Z6154,Z1975,Z1975⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7541,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z292,(R Z4148 u14 14),Z292,Z292⟩,⟨Z1304,Z5220,Z1304,Z1304⟩,⟨(R u43 Z2212 43),Z6412,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3049 u107 107),Z7835,(R Z3049 u107 107),(R Z3049 u107 107)⟩⟩,⟨⟨Z510,Z4596,Z510,Z510⟩,⟨(R u93 Z1488 93),Z5455,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2482 u108 108),Z6596,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3293⟩,⟨⟨Z894,(R Z4824 u8 8),Z894,Z894⟩,⟨(R Z1735 u36 36),Z5868,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2616 113),(R (R Z6838 u64 64) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3980 u8 8) u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,(R Z5115 u14 14),Z1127,Z1127⟩,⟨(R u103 Z2027 103),Z6210,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2959,(R Z7622 u64 64),Z2959,Z2959⟩⟩,⟨⟨Z332,Z4196,Z332,Z332⟩,⟨Z1353,Z5295,Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R Z6448 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4755 u8 8) u14 14),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1505 29),Z5523,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),(R Z6632 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3320⟩,⟨⟨Z934,(R Z4848 u8 8),Z934,Z934⟩,⟨(R u100 Z1847 100),Z5999,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2708 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,(R Z4857 u8 8),Z960,Z960⟩,⟨(R u100 Z1856 100),Z6008,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2731,(R Z7204 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R Z3990 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1140,(R Z5126 u14 14),Z1140,Z1140⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),Z6224,(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,⟨Z2975,(R Z7703 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u103 Z342 103),Z4244,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,Z5315,Z1358,Z1358⟩,⟨(R u109 Z2323 109),(R Z6502 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3089⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4763 u8 8) u14 14),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),Z5535,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2521 113),(R Z6644 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3329⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u24 Z990 24),(R Z4903 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u109 Z1906 109),Z6050,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R Z7347 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z4031 u8 8),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1192,(R Z5162 u14 14),Z1192,Z1192⟩,⟨Z2136,Z6278,Z2136,Z2136⟩,⟨Z2994,Z7761,Z2994,Z2994⟩⟩,⟨⟨(R Z402 u88 88),Z4304,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1409 u92 92),Z5360,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2361 109),Z6538,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 Z755 80),(R Z4784 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1569 29),Z5635,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2552 113),Z6676,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1008 24),(R Z5076 u14 14),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1957,Z6114,Z1957,Z1957⟩,⟨(R u103 Z2830 103),(R Z7514 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z277,(R Z4134 u14 14),Z277,Z277⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5197,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2186 u108 108),Z6382,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3021,Z7804,Z3021,Z3021⟩⟩,⟨⟨Z495,Z4378,Z495,Z495⟩,⟨(R u29 Z1468 29),Z5426,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6572,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4808 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5736,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),Z6793,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R Z5100 u14 14),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2013 103),Z6178,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2921 113),(R Z7547 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z297,(R Z4171 u14 14),Z297,Z297⟩,⟨Z1317,Z5234,Z1317,Z1317⟩,⟨Z2254,(R Z6422 u108 108),Z2254,Z2254⟩,⟨Z3055,(R Z7848 u64 64),Z3055,Z3055⟩⟩,⟨⟨(R u43 Z531 43),Z4620,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1493 93),Z5474,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),Z6606,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3302⟩,⟨⟨Z920,(R Z4831 u8 8),Z920,Z920⟩,⟨(R u100 Z1751 100),Z5974,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u100 Z2662 100),(R Z6866 u108 108),(R u100 Z2662 100),(R u100 Z2662 100)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,(R Z4873 u8 8),Z970,Z970⟩,⟨(R (R u100 Z1865 100) u108 108),Z6016,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2742,(R (R Z7241 u92 92) u108 108),Z2742,Z2742⟩⟩,⟨⟨(R u76 Z172 76),(R Z3994 u8 8),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1144 u88 88),(R Z5133 u14 14),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 (R u100 Z2061 100) 103),Z6244,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨Z2982,(R (R Z7715 u92 92) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u103 Z346 103),Z4254,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1369,Z5324,Z1369,Z1369⟩,⟨(R u109 Z2328 109),(R Z6510 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u80 Z710 80),(R Z4768 u8 8),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1534 93),Z5541,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),(R (R Z6651 u64 64) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z996 24),(R Z5060 u14 14),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1930,Z6070,Z1930,Z1930⟩,⟨(R Z2783 u120 120),Z7367,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4043 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R Z5175 u14 14),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2156,Z6352,Z2156,Z2156⟩,⟨Z2998,(R Z7776 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z441 65),Z4316,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,Z5383,Z1414,Z1414⟩,⟨(R u109 Z2365 109),Z6546,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3197⟩,⟨⟨(R u80 Z806 80),(R Z4790 u8 8),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1590 93),Z5658,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),Z6684,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R Z5083 u14 14),Z1025,Z1025⟩,⟨Z1967,Z6134,Z1967,Z1967⟩,⟨(R Z2835 u120 120),Z7523,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z285,(R Z4140 u14 14),Z285,Z285⟩,⟨Z1278,Z5207,Z1278,Z1278⟩,⟨(R u43 Z2197 43),Z6392,(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨Z3032,(R Z7821 u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u76 Z499 76),Z4496,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1475 29),Z5441,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2456 u64 64),Z6580,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3246⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4813 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5746,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6805 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,(R Z5104 u14 14),Z1091,Z1091⟩,⟨(R u103 Z2020 103),(R Z6192 u92 92),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2934 113),Z7553,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z314,(R Z4183 u14 14),Z314,Z314⟩,⟨Z1323,Z5255,Z1323,Z1323⟩,⟨(R u45 Z2299 45),Z6430,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3062⟩,⟨⟨(R u76 Z544 76),Z4708,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1497 93),Z5493,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z6614,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3313⟩,⟨⟨Z924,(R Z4837 u8 8),Z924,Z924⟩,⟨Z1763,(R Z5986 u92 92),Z1763,Z1763⟩,⟨Z2669,Z6876,Z2669,Z2669⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R Z4886 u8 8),Z980,Z980⟩,⟨(R (R u100 Z1869 100) u108 108),Z6024,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u56 Z2749 56),(R Z7286 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z179,(R Z4006 u8 8),Z179,Z179⟩,⟨(R u24 Z1151 24),(R Z5139 u14 14),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u100 Z2074 100),Z6256,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2986,(R Z7721 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z383,Z4264,Z383,Z383⟩,⟨Z1383,Z5335,Z1383,Z1383⟩,⟨(R u45 Z2332 45),(R Z6518 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z714,(R Z4772 u8 8),Z714,Z714⟩,⟨(R u29 Z1554 29),Z5569,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2529 49),Z6658,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1000 24),(R Z5066 u14 14),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1940,Z6082,Z1940,Z1940⟩,⟨Z2787,(R Z7380 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),(R Z4122 u14 14),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1203 24),(R Z5185 u14 14),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2170,Z6364,Z2170,Z2170⟩,⟨(R u43 Z3005 43),Z7785,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z469,Z4336,Z469,Z469⟩,⟨Z1422,Z5389,Z1422,Z1422⟩,⟨(R u45 Z2385 45),Z6554,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3205⟩,⟨⟨(R u80 Z812 80),(R Z4797 u8 8),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1594 93),Z5673,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z6694,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),(R Z5088 u14 14),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1972,Z6146,Z1972,Z1972⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7537,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z289,(R Z4145 u14 14),Z289,Z289⟩,⟨(R u93 Z1292 93),Z5211,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2209 43),(R Z6406 u92 92),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R Z3046 u107 107),(R Z7830 u108 108),(R Z3046 u107 107),(R Z3046 u107 107)⟩⟩,⟨⟨Z503,Z4528,Z503,Z503⟩,⟨(R u93 Z1485 93),Z5451,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6588,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4819 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1731,Z5810,Z1731,Z1731⟩,⟨(R u113 Z2613 113),(R Z6831 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1108 24),(R Z5112 u14 14),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2024 103),Z6202,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2952,(R Z7582 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4188 u14 14),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1343,Z5266,Z1343,Z1343⟩,⟨(R u109 Z2315 109),Z6442,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3072⟩,⟨⟨(R Z564 u107 107),(R (R Z4752 u8 8) u14 14),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u29 Z1501 29),Z5514,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),Z6624,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3317⟩,⟨⟨Z931,(R Z4844 u8 8),Z931,Z931⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5994,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨Z2681,Z6951,Z2681,Z2681⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,(R Z4896 u8 8),Z985,Z985⟩,⟨(R u45 Z1880 45),Z6034,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2769,Z7314,Z2769,Z2769⟩⟩,⟨⟨(R u100 Z183 100),(R Z4015 u8 8),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1160,(R Z5146 u14 14),Z1160,Z1160⟩,⟨(R u109 Z2115 109),(R Z6268 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,(R (R Z7729 u64 64) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z390 80),Z4280,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1404,Z5352,Z1404,Z1404⟩,⟨(R u109 Z2357 109),(R Z6526 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z746 u16 16),(R Z4779 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),Z5596,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2548,Z6666,Z2548,Z2548⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,(R Z5072 u14 14),Z1004,Z1004⟩,⟨Z1947,Z6090,Z1947,Z1947⟩,⟨(R u56 Z2796 56),(R Z7490 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4128 u14 14),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5192 u14 14),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2182,Z6372,Z2182,Z2182⟩,⟨(R u43 Z3011 43),(R Z7798 u108 108),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u76 Z488 76),Z4359,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1431,Z5415,Z1431,Z1431⟩,⟨(R u45 Z2398 45),Z6562,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3209⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4801 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5720,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2586 49),Z6704,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3864,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),(R Z5093 u14 14),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1976,Z6156,Z1976,Z1976⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7542,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z293,(R Z4155 u14 14),Z293,Z293⟩,⟨Z1307,Z5223,Z1307,Z1307⟩,⟨(R u43 Z2215 43),Z6414,(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R Z3050 u107 107),Z7840,(R Z3050 u107 107),(R Z3050 u107 107)⟩⟩,⟨⟨Z512,Z4603,Z512,Z512⟩,⟨(R u93 Z1489 93),Z5457,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R Z6598 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3294⟩,⟨⟨Z903,(R Z4825 u8 8),Z903,Z903⟩,⟨(R Z1736 u36 36),Z5954,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2617 113),(R Z6849 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3591⟩⟩,⟨⟨⟨Z139,(R Z3983 u8 8),Z139,Z139⟩,⟨Z1128,(R Z5116 u14 14),Z1128,Z1128⟩,⟨(R u103 Z2028 103),Z6212,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2962,Z7625,Z2962,Z2962⟩⟩,⟨⟨(R u103 Z333 103),Z4197,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1354 u92 92),Z5305,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6494 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4756 u8 8) u14 14),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1507 29),Z5525,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2516 113),(R Z6634 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3321⟩,⟨⟨Z936,(R Z4850 u8 8),Z936,Z936⟩,⟨(R u100 Z1848 100),Z6000,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2713 113),Z7029,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z967,(R Z4858 u8 8),Z967,Z967⟩,⟨(R u100 Z1857 100),Z6010,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2734,Z7207,Z2734,Z2734⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R Z3991 u8 8),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1141,(R Z5127 u14 14),Z1141,Z1141⟩,⟨(R u103 (R u100 Z2057 100) 103),Z6228,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨Z2976,(R (R Z7704 u64 64) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z343,Z4247,Z343,Z343⟩,⟨(R Z1359 u92 92),Z5316,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2324 109),(R Z6504 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4765 u8 8) u14 14),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5537,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,(R Z6646 u108 108),Z2522,Z2522⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z991,(R Z5057 u14 14),Z991,Z991⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6058 u92 92),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2780,(R Z7351 u92 92),Z2780,Z2780⟩⟩,⟨⟨Z194,(R Z4032 u8 8),Z194,Z194⟩,⟨Z1193,(R Z5163 u14 14),Z1193,Z1193⟩,⟨Z2150,Z6284,Z2150,Z2150⟩,⟨Z2995,(R Z7762 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z408 1),Z4308,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1410 u92 92),Z5366,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2362 109),Z6540,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 Z757 80),(R Z4785 u8 8),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1580 93),Z5645,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z6678,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,(R Z5077 u14 14),Z1009,Z1009⟩,⟨Z1962,Z6118,Z1962,Z1962⟩,⟨Z2831,(R (R Z7515 u92 92) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z281,(R Z4135 u14 14),Z281,Z281⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5201,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2187,Z6384,Z2187,Z2187⟩,⟨Z3026,Z7808,Z3026,Z3026⟩⟩,⟨⟨(R u76 Z496 76),Z4388,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1469 29),Z5428,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2424 109),(R Z6574 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3237⟩,⟨⟨(R u80 Z827 80),(R Z4810 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5737,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6795 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R Z5101 u14 14),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2015 103),Z6180,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2927 113),(R Z7549 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z298,(R Z4172 u14 14),Z298,Z298⟩,⟨Z1319,Z5238,Z1319,Z1319⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6424 u108 108),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3056⟩,⟨⟨(R u76 Z539 76),Z4656,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1494 93),Z5476,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),Z6608,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3303⟩,⟨⟨Z921,(R Z4833 u8 8),Z921,Z921⟩,⟨(R u100 Z1753 100),Z5976,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2663,(R Z6867 u108 108),Z2663,Z2663⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R Z4874 u8 8),Z971,Z971⟩,⟨(R (R u100 Z1866 100) u108 108),Z6018,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u56 Z2745 56),(R Z7242 u92 92),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u76 Z175 76),(R Z3996 u8 8),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1145 u88 88),(R Z5135 u14 14),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R u100 Z2063 100) 103),(R Z6250 u92 92),(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,⟨Z2983,(R (R Z7716 u92 92) u108 108),Z2983,Z2983⟩⟩,⟨⟨Z347,Z4256,Z347,Z347⟩,⟨Z1370,Z5325,Z1370,Z1370⟩,⟨Z2329,(R Z6512 u92 92),Z2329,Z2329⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u80 Z711 80),(R Z4769 u8 8),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1535 93),Z5552,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z997,(R Z5061 u14 14),Z997,Z997⟩,⟨Z1931,(R Z6074 u108 108),Z1931,Z1931⟩,⟨(R Z2784 u120 120),(R Z7370 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4044 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),(R Z5176 u14 14),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2157,(R Z6358 u92 92),Z2157,Z2157⟩,⟨Z2999,(R Z7777 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),Z4320,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1417,Z5385,Z1417,Z1417⟩,⟨Z2381,Z6548,Z2381,Z2381⟩,Z3199⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4792 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1591 93),Z5660,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),(R Z6686 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,(R Z5085 u14 14),Z1031,Z1031⟩,⟨Z1968,Z6138,Z1968,Z1968⟩,⟨(R u56 Z2841 56),Z7525,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z286,(R Z4141 u14 14),Z286,Z286⟩,⟨(R u93 Z1281 93),Z5208,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u43 Z2198 43),Z6394,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3034,(R (R Z7822 u64 64) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u76 Z500 76),Z4503,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1476 29),Z5443,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2457 u16 16),Z6582,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4814 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R Z6807 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R Z5106 u14 14),Z1095,Z1095⟩,⟨(R u103 Z2021 103),Z6194,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2939 113),Z7554,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z317,(R Z4184 u14 14),Z317,Z317⟩,⟨Z1327,Z5261,Z1327,Z1327⟩,⟨(R u45 Z2312 45),Z6432,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3066⟩,⟨⟨(R u76 Z546 76),Z4728,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1498 93),Z5501,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z6616,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3314 u120 120)⟩,⟨⟨Z926,(R Z4838 u8 8),Z926,Z926⟩,⟨Z1765,(R Z5988 u92 92),Z1765,Z1765⟩,⟨(R u100 Z2670 100),(R Z6877 u64 64),(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z981,(R Z4887 u8 8),Z981,Z981⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z6026 u64 64),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u56 Z2750 56),Z7311,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4007 u8 8),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u24 Z1154 24),(R Z5141 u14 14),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2083,Z6258,Z2083,Z2083⟩,⟨Z2987,(R (R Z7722 u64 64) u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u80 Z384 80),Z4265,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1400,Z5339,Z1400,Z1400⟩,⟨(R u45 Z2335 45),(R Z6520 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z715,(R Z4773 u8 8),Z715,Z715⟩,⟨(R u29 Z1555 29),Z5579,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),Z6660,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1001 24),(R Z5068 u14 14),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1943,Z6084,Z1943,Z1943⟩,⟨(R u56 Z2789 56),Z7386,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z244,(R Z4123 u14 14),Z244,Z244⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5186 u14 14),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,⟨Z3006,(R Z7786 u64 64),Z3006,Z3006⟩⟩,⟨⟨Z479,Z4342,Z479,Z479⟩,⟨Z1424,Z5401,Z1424,Z1424⟩,⟨(R u45 Z2386 45),Z6556,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3206⟩,⟨⟨(R u80 Z813 80),(R Z4798 u8 8),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1595 93),Z5675,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),Z6696,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3857,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1039 u92 92),(R Z5089 u14 14),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1973,Z6148,Z1973,Z1973⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7539 u108 108),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z290,(R Z4146 u14 14),Z290,Z290⟩,⟨(R u93 Z1293 93),Z5213,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2210 43),(R Z6408 u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3047,(R (R Z7831 u64 64) u108 108),Z3047,Z3047⟩⟩,⟨⟨Z504,Z4548,Z504,Z504⟩,⟨(R u93 Z1486 93),Z5452,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6590,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4821 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1733 u36 36),Z5850,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2614 113),(R (R Z6832 u92 92) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3978 u8 8) u14 14),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1111 24),(R Z5113 u14 14),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2025 103),(R Z6206 u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2953,(R (R Z7587 u64 64) u92 92),Z2953,Z2953⟩⟩,⟨⟨Z329,Z4192,Z329,Z329⟩,⟨Z1350,Z5267,Z1350,Z1350⟩,⟨(R u109 Z2316 109),Z6444,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4753 u8 8) u14 14),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1502 29),Z5516,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),(R Z6626 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3318⟩,⟨⟨Z932,(R Z4846 u8 8),Z932,Z932⟩,⟨(R u103 Z1810 103),Z5996,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2682 49),(R Z6952 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R Z4897 u8 8),Z986,Z986⟩,⟨(R Z1894 u39 39),Z6038,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2770,Z7318,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z184 76),(R Z4016 u8 8),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1186,(R Z5147 u14 14),Z1186,Z1186⟩,⟨(R u109 Z2116 109),Z6270,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,(R Z7730 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z392,Z4285,Z392,Z392⟩,⟨Z1406,Z5354,Z1406,Z1406⟩,⟨(R u109 Z2358 109),(R Z6528 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z747 u16 16),(R Z4781 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),Z5603,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),Z6668,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,(R Z5073 u14 14),Z1005,Z1005⟩,⟨Z1948,Z6094,Z1948,Z1948⟩,⟨(R u103 Z2827 103),Z7493,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4131 u14 14),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u24 Z1212 24),Z5193,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2183 u108 108),(R Z6374 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3012,(R Z7801 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z489 76),Z4364,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1437 u12 12),Z5416,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6564,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3211⟩,⟨⟨(R u80 Z819 80),(R Z4802 u8 8),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5723,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6710 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1065,(R Z5095 u14 14),Z1065,Z1065⟩,⟨(R u103 Z2009 103),Z6158,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7543,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z294,(R Z4156 u14 14),Z294,Z294⟩,⟨Z1310,Z5224,Z1310,Z1310⟩,⟨(R u43 Z2243 43),Z6416,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3051 u107 107),(R Z7842 u64 64),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨Z524,Z4615,Z524,Z524⟩,⟨(R u93 Z1490 93),Z5459,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2492 49),(R Z6600 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3296⟩,⟨⟨Z904,(R Z4826 u8 8),Z904,Z904⟩,⟨Z1737,Z5958,Z1737,Z1737⟩,⟨Z2628,Z6853,Z2628,Z2628⟩,Z3613⟩⟩,⟨⟨⟨Z141,(R Z3984 u8 8),Z141,Z141⟩,⟨Z1131,(R Z5118 u14 14),Z1131,Z1131⟩,⟨(R u103 Z2029 103),Z6214,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2965,(R (R Z7690 u92 92) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u103 Z336 103),Z4212,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1355 u92 92),Z5306,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2320 109),(R Z6496 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3079⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4757 u8 8) u14 14),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1509 29),Z5529,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2517 113),(R Z6636 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩,⟨⟨Z943,(R Z4852 u8 8),Z943,Z943⟩,⟨(R u100 Z1850 100),(R Z6002 u108 108),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2714 113),Z7087,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z968,(R Z4869 u8 8),Z968,Z968⟩,⟨(R u100 Z1860 100),Z6012,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 Z2736 56),(R Z7208 u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),(R Z3992 u8 8),(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨(R Z1142 u88 88),(R Z5129 u14 14),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2058 103),Z6238,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2978,(R (R Z7705 u92 92) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u103 Z344 103),Z4248,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1360,Z5318,Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R (R Z6506 u92 92) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4766 u8 8) u14 14),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z5539,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2523 49),(R Z6648 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z994 24),(R Z5058 u14 14),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6062,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2781 u120 120),Z7362,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4039 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),(R Z5164 u14 14),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2151,Z6286,Z2151,Z2151⟩,⟨Z2996,(R Z7769 u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u65 Z434 65),Z4312,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),Z5368,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2363 109),(R Z6542 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z776,(R Z4787 u8 8),Z776,Z776⟩,⟨(R u93 Z1581 93),Z5646,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),Z6680,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,(R Z5079 u14 14),Z1018,Z1018⟩,⟨Z1963,(R Z6126 u92 92),Z1963,Z1963⟩,⟨(R u103 Z2832 103),(R Z7516 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z282,(R Z4136 u14 14),Z282,Z282⟩,⟨Z1254,Z5203,Z1254,Z1254⟩,⟨(R Z2188 u108 108),Z6386,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3029,Z7810,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z497 76),Z4436,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1471 29),Z5438,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2435,(R Z6576 u108 108),Z2435,Z2435⟩,Z3242⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4811 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5744,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2600,Z6798,Z2600,Z2600⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R Z5102 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2016 103),Z6182,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2928 113),(R Z7550 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z299,(R Z4179 u14 14),Z299,Z299⟩,⟨Z1321,Z5242,Z1321,Z1321⟩,⟨(R u45 Z2297 45),Z6426,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3060⟩,⟨⟨(R u76 Z541 76),Z4664,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1495 93),Z5491,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),Z6610,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3311 u120 120)⟩,⟨⟨Z922,(R Z4835 u8 8),Z922,Z922⟩,⟨Z1755,Z5978,Z1755,Z1755⟩,⟨(R u100 Z2664 100),(R (R Z6868 u64 64) u108 108),(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,(R Z4875 u8 8),Z972,Z972⟩,⟨(R u100 Z1867 100),Z6020,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u56 Z2746 56),(R (R Z7277 u64 64) u108 108),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4004 u8 8),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1147 u88 88),(R Z5136 u14 14),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u100 Z2067 100),(R Z6252 u92 92),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2984,(R (R (R Z7717 u64 64) u92 92) u108 108),Z2984,Z2984⟩⟩,⟨⟨Z380,Z4258,Z380,Z380⟩,⟨Z1380,Z5328,Z1380,Z1380⟩,⟨(R u45 Z2330 45),(R Z6514 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u80 Z712 80),(R Z4770 u8 8),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),Z5554,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2527 49),Z6654,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z998,(R Z5062 u14 14),Z998,Z998⟩,⟨Z1936,Z6078,Z1936,Z1936⟩,⟨Z2785,Z7375,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z227 65),(R Z4047 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),(R Z5177 u14 14),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2158,(R Z6360 u92 92),Z2158,Z2158⟩,⟨Z3000,(R Z7779 u108 108),Z3000,Z3000⟩⟩,⟨⟨Z455,Z4326,Z455,Z455⟩,⟨Z1418,Z5387,Z1418,Z1418⟩,⟨Z2382,Z6550,Z2382,Z2382⟩,Z3201⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4794 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1592 93),Z5661,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),(R Z6688 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3467⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5086 u14 14),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1969,(R Z6142 u108 108),Z1969,Z1969⟩,⟨(R u56 Z2843 56),Z7531,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z287,(R Z4143 u14 14),Z287,Z287⟩,⟨(R u93 Z1286 93),Z5209,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2199 43),(R Z6398 u64 64),(R u43 Z2199 43),(R u43 Z2199 43)⟩,⟨Z3038,(R Z7825 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z501 76),Z4504,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1483 29),Z5447,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6584,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3259⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4815 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1729,Z5752,Z1729,Z1729⟩,⟨(R u113 Z2605 113),Z6812,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1099 24),(R Z5108 u14 14),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2022 103),Z6196,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2942,(R Z7556 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z321 u8 8),(R Z4186 u14 14),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1341,Z5263,Z1341,Z1341⟩,⟨(R u109 Z2313 109),Z6434,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3067⟩,⟨⟨Z550,Z4732,Z550,Z550⟩,⟨(R u93 Z1499 93),Z5502,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),Z6618,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3315 u120 120)⟩,⟨⟨Z927,(R Z4840 u8 8),Z927,Z927⟩,⟨(R (R Z1788 u36 36) u39 39),Z5990,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u100 Z2674 100),Z6881,(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,(R Z4888 u8 8),Z983,Z983⟩,⟨Z1871,(R Z6028 u64 64),Z1871,Z1871⟩,⟨Z2754,Z7312,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z181 76),(R Z4008 u8 8),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1155 24),(R Z5143 u14 14),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 (R u43 Z2084 43) 45),Z6262,(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,⟨Z2988,(R Z7725 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z386,Z4270,Z386,Z386⟩,⟨Z1401,Z5345,Z1401,Z1401⟩,⟨(R u45 Z2337 45),(R Z6522 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z722,(R Z4775 u8 8),Z722,Z722⟩,⟨(R u29 Z1556 29),Z5584,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),Z6662,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1002 24),(R Z5070 u14 14),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1945,Z6086,Z1945,Z1945⟩,⟨(R u56 Z2791 56),Z7390,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z247,(R Z4124 u14 14),Z247,Z247⟩,⟨(R u24 Z1206 24),(R Z5190 u14 14),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2179,Z6368,Z2179,Z2179⟩,⟨(R u43 Z3007 43),Z7789,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z483 u12 12),Z4343,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1426,Z5409,Z1426,Z1426⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6558,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3207⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4799 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1606,Z5690,Z1606,Z1606⟩,⟨(R u49 Z2578 49),(R Z6698 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5090 u14 14),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1974,Z6150,Z1974,Z1974⟩,⟨(R u56 Z2852 56),Z7540,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z291,(R Z4147 u14 14),Z291,Z291⟩,⟨(R u93 Z1299 93),Z5217,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2211 43),Z6410,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z3048 u107 107),Z7833,(R Z3048 u107 107),(R Z3048 u107 107)⟩⟩,⟨⟨Z505,Z4552,Z505,Z505⟩,⟨(R u93 Z1487 93),Z5453,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2481 80),Z6594,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3291⟩,⟨⟨Z883,(R Z4823 u8 8),Z883,Z883⟩,⟨(R Z1734 u36 36),Z5851,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2615 113),(R Z6833 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3979 u8 8) u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,(R Z5114 u14 14),Z1114,Z1114⟩,⟨(R u103 Z2026 103),(R Z6208 u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2958,(R (R Z7617 u64 64) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u103 Z330 103),Z4195,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1351,Z5280,Z1351,Z1351⟩,⟨(R u109 Z2317 109),(R Z6446 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u76 Z593 76),(R (R Z4754 u8 8) u14 14),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1504 29),Z5521,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),(R Z6630 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3319⟩,⟨⟨Z933,(R Z4847 u8 8),Z933,Z933⟩,⟨(R u100 Z1845 100),Z5998,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2705,(R (R Z6985 u92 92) u108 108),Z2705,Z2705⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z988,(R Z4901 u8 8),Z988,Z988⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6046,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2777,(R Z7344 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4023 u8 8),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1187,(R Z5158 u14 14),Z1187,Z1187⟩,⟨(R u109 Z2128 109),Z6272,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2992,(R Z7747 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z394 80),Z4288,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1407 u92 92),Z5356,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2359 109),Z6534,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3158⟩,⟨⟨(R Z748 u16 16),(R Z4782 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5607,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),(R Z6672 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1006 24),(R Z5074 u14 14),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1950,(R Z6098 u64 64),Z1950,Z1950⟩,⟨Z2828,Z7495,Z2828,Z2828⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4132 u14 14),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5194,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2184 u108 108),Z6378,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u43 Z3016 43),(R (R Z7802 u64 64) u108 108),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z491,Z4368,Z491,Z491⟩,⟨(R Z1438 u12 12),Z5417,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2411 109),(R Z6566 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4804 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5733,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6724 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R Z5097 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2010 103),Z6162,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7544,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z295,(R Z4163 u14 14),Z295,Z295⟩,⟨Z1311,Z5226,Z1311,Z1311⟩,⟨(R u43 Z2245 43),Z6418,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3052,Z7844,Z3052,Z3052⟩⟩,⟨⟨(R u43 Z525 43),Z4616,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1491 93),Z5461,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2493 49),(R Z6602 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3297⟩,⟨⟨Z906,(R Z4827 u8 8),Z906,Z906⟩,⟨(R u100 Z1749 100),Z5962,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u56 Z2646 56),(R Z6856 u108 108),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z3986 u8 8),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1138,(R Z5122 u14 14),Z1138,Z1138⟩,⟨Z2030,Z6216,Z2030,Z2030⟩,⟨Z2970,(R Z7691 u92 92),Z2970,Z2970⟩⟩,⟨⟨Z340,Z4220,Z340,Z340⟩,⟨(R Z1356 u92 92),Z5313,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2321 109),(R Z6498 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3080⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4759 u8 8) u14 14),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5531,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),(R Z6638 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3327⟩,⟨⟨Z957,(R Z4854 u8 8),Z957,Z957⟩,⟨(R u100 Z1851 100),(R Z6004 u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2719 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31729 ok31729)
