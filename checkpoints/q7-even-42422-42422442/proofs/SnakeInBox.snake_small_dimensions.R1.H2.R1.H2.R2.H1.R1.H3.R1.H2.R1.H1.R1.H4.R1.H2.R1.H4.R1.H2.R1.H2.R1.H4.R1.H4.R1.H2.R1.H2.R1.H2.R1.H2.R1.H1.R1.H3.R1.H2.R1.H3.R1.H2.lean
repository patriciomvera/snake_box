import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s38954 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304358953199) (lf 1153052360986968152) (lf 90117)) (node (lf 990878240020267148) (lf 819754099167117364) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 7527172397661583638574) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 5534689831825006821388) (lf 1827027) (lf 1827027))) (node (node (lf 1140924421) (lf 3211559) (lf 1140924421) (lf 1140924421)) (node (lf 11611234443) (lf 131951059927056) (lf 11611234443) (lf 11611234443)) (node (lf 14430052551) (lf 1062934733338279944) (lf 14430052551) (lf 14430052551)) (node (lf 7315726437) (lf 8559964871516177481748) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961448974183116652550) (lf 3342673) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131954281644176) (lf 918817892505059352) (lf 131954281644176) (lf 131954281644176)) (node (lf 100344827939109294114947140) (lf 140748495478820) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722662989) (lf 8781478931584518651940) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10256632912558071889926) (lf 13087408144) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802102669463) (lf 117659421818926) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 8707493781512778776584) (lf 65426915254343) (lf 65426915254343)) (node (lf 1108019665060905138) (lf 7969876246530466807864) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1597579) (lf 17248952513) (lf 1597579) (lf 1597579)) (node (lf 1297089473536000016) (lf 112163272949836) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 4228309039) (lf 8265006136212335362102) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 1153011673955860492) (lf 15101304989) (lf 15101304989))) (node (node (lf 900803498022609030) (lf 3391797) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739125901) (lf 7527172381168909221904) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745223) (lf 140747891376140) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 7969822183543728963604) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898505) (lf 3539291) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 131951865233436) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062970472097464460) (lf 972878684984377400) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 8707755005684329529380) (lf 1957999) (lf 1957999))) (node (node (lf 963870386017198214) (lf 13087506460) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772813337) (lf 12214501430) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 8707538817509052563464) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 1153040264211398712) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 10000375941) (lf 10000375941)) (node (lf 810742502000967812) (lf 5756068777307456864272) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 141300197728441) (lf 8265060189303468556360) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510338129) (lf 8781623033578455236620) (lf 6510338129) (lf 6510338129))) (node (node (lf 42333143965709) (lf 3375425) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328850567594852390) (lf 7379400274593406222360) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119310502125765) (lf 882790749048438804) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 738672807629848598) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 3309935) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 7896107269240841109532) (lf 134702859493557) (lf 134702859493557)) (node (lf 44535388905489) (lf 972886381565771846) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943791) (lf 9076770951952484466724) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945329673) (lf 12885426211) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974297) (lf 131954818023496) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 828737103596027912) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986815033) (lf 8560262135479863541828) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4764917767) (lf 3195157) (lf 4764917767) (lf 4764917767)) (node (lf 2617548809) (lf 7526974222785304559632) (lf 2617548809) (lf 2617548809)) (node (lf 97926681079912863791333380) (lf 9372026976508780085344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 8560027918612425900046) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 3260743) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 8264916047727113371672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663051) (lf 1107970730551590934) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 6789149506826970382372) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 98967589650476) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 1071986464089030764) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 1153022670817132582) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 972861642219094152) (lf 14362894422) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564861) (lf 139654083887216) (lf 1564861) (lf 1564861)) (node (lf 1008925627905540248) (lf 9076689871766028861448) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248985277) (lf 1044953867785797712) (lf 17248985277) (lf 17248985277))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153061708850118878) (lf 9076861061328427384936) (lf 77978150488493595035746308)) (node (lf 1946361873) (lf 864791194952532022) (lf 1946361873) (lf 1946361873)) (node (lf 12953559197) (lf 8855446057362144362542) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 6051207673089068548108) (lf 1728667) (lf 1728667))) (node (node (lf 4899151881) (lf 3424553) (lf 4899151881) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 7084333429808762830864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 698140415009931276) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 7231862348601457147924) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956875) (lf 3473749) (lf 9731956875) (lf 9731956875)) (node (lf 7717969971) (lf 1143997876692221976) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939107644646129676) (lf 91269867634726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 110016382146554406048989228) (lf 7305793448880598712356) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10256777044238822162438) (lf 1008913528579162128) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 100067638165556) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 8559928836122088685576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724904574675183108148) (lf 9076680890955053170744) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 872488965) (lf 3162371) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 1080976068271767619) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 9371954895824997842998) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 1153012773467504652) (lf 1826911) (lf 1826911))) (node (node (lf 2885804043) (lf 3522869) (lf 2885804043) (lf 2885804043)) (node (lf 12684992653) (lf 8855337954478412857360) (lf 12684992653) (lf 12684992653)) (node (lf 57729796874309) (lf 738675560569667598) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 8560181044298291658772) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435957261) (lf 3440993) (lf 5435957261) (lf 5435957261)) (node (lf 93089501971846011145191444) (lf 7084333436405832597532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040681615) (lf 891820483057057819) (lf 16040681615) (lf 16040681615)) (node (lf 69826438324271) (lf 1153030367264423972) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13745439023113) (lf 1008895937198424092) (lf 13745439023113) (lf 13745439023113)) (node (lf 466999) (lf 139650191573046) (lf 466999) (lf 466999)) (node (lf 9076770979996205891734) (lf 7969732104954111623176) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 9076843020541638803512) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 6641512492847125954576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 963882476215369804) (lf 565315) (lf 565315)) (node (lf 141302345474265) (lf 9076842996352382992396) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 81000833945388945089052676) (lf 3506497) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 94568200896536) (lf 11745452199) (lf 11745452199)) (node (lf 119310502125705) (lf 1044920335634071572) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 8560036930209727168534) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 3441009) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 8265060165114212745244) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192777) (lf 129752774836304) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 9003056033251550101540) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 48932092846089) (lf 13422362659) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495992472) (lf 123158993305676) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973385241) (lf 9076626821371245559816) (lf 5973385241) (lf 5973385241)) (node (lf 7852466233) (lf 9003056050843736145988) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 11208302727) (lf 3277079) (lf 11208302727) (lf 11208302727)) (node (lf 7046750217) (lf 8855139796094808195088) (lf 7046750217) (lf 7046750217)) (node (lf 112713432342661) (lf 698140414741495816) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 9076536752677232869390) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3424585) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953444497) (lf 7896017195049270280216) (lf 12953444497) (lf 12953444497)) (node (lf 15772262603) (lf 828752501791981604) (lf 15772262603) (lf 15772262603)) (node (lf 131957033566408) (lf 7969741127546529169444) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 112161729380396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 1108016360619688046) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177961) (lf 1044926379995037734) (lf 16175177961) (lf 16175177961))) (node (node (lf 237595) (lf 16107462768) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 1107960283043332104) (lf 761931) (lf 761931)) (node (lf 16443613373) (lf 1099005860212703312) (lf 16443613373) (lf 16443613373))))) (node (node (node (node (lf 1335429) (lf 1148553160883421374) (lf 1153056760107286632) (lf 1335429)) (node (lf 6509797393) (lf 105558753960000) (lf 6509797393) (lf 6509797393)) (node (lf 1548469) (lf 7527136372163099492404) (lf 1548469) (lf 1548469)) (node (lf 6510321749) (lf 7305649320498383061004) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370119) (lf 3440941) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068316684945203691532) (lf 7379517363785671557136) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1646665) (lf 828747552983023628) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 8560027921910960783380) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222795) (lf 3408215) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 98966515908636) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871693) (lf 1071947981182058534) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177957) (lf 8707745998485074772004) (lf 16175177957) (lf 16175177957))) (node (node (lf 118207768879239) (lf 10201096216) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 12080283700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 666607517010395144) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 1044936275599687736) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 117658683621460) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 918839882737614912) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 8707691942095406694412) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624254603) (lf 3522871) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 8855355968876922372112) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 972862741193359374) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 1153040261795479572) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956873) (lf 3539297) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593222676) (lf 8264952078723155656732) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130856783528134) (lf 972885282054144068) (lf 130856783528134) (lf 130856783528134)) (node (lf 140203907735787) (lf 1071946878650286116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3825410071) (lf 11678277678) (lf 3825410071) (lf 3825410071)) (node (lf 3825639449) (lf 117660629778496) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348821) (lf 6789149491433807593480) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280365750) (lf 1153056756886061112) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1006706695) (lf 3260685) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 7895891089861657165840) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 8855446073854818779212) (lf 1614019) (lf 1614019)) (node (lf 140752589668572) (lf 6051198666989325418510) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 95117487743115) (lf 3195205) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745419407) (lf 105563317338136) (lf 11745419407) (lf 11745419407)) (node (lf 128106595131529) (lf 747682760361295894) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161893) (lf 882787995705966614) (lf 7584161893) (lf 7584161893))) (node (node (lf 46732801155093) (lf 3539313) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 1080949679992766492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078755400) (lf 1098997066737025112) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 1153051257985663012) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715094462601) (lf 13691543628) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 15033172052) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 7969876220142187741192) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693418338862694456) (lf 972886377069412422) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 13355835527) (lf 13355835527)) (node (lf 7046897673) (lf 98965710602256) (lf 7046897673) (lf 7046897673)) (node (lf 1026930679425286276) (lf 882780298318929928) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892515) (lf 8560117990604973473806) (lf 1892515) (lf 1892515))) (node (node (lf 7526974222789667537028) (lf 3391821) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174817453) (lf 8855256894083166552088) (lf 16174817453) (lf 16174817453)) (node (lf 1679437) (lf 90170356006948) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 9076545771971115532324) (lf 16040960235) (lf 16040960235))) (node (node (lf 810731505810817156) (lf 3383707) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957927) (lf 131952938975276) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 5534653800828964536328) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 1153040263003439142) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286173) (lf 17046683715) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 1008900880974118956) (lf 1466523) (lf 1466523)) (node (lf 1007711) (lf 8707908112678497615880) (lf 1007711) (lf 1007711)) (node (lf 140753327849660) (lf 8707908156658962727000) (lf 140753327849660) (lf 140753327849660))))) (node (node (node (node (lf 1335431) (lf 141304358904033) (lf 1153056760375722092) (lf 1335431)) (node (lf 6510092313) (lf 1144019866924638272) (lf 6510092313) (lf 6510092313)) (node (lf 1564735) (lf 8265060178308352278580) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 8707601870102859120652) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187435657) (lf 3359023) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532865973856010252) (lf 864770298930003984) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 40136939708425) (lf 1044920335097200652) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1153011674492731412) (lf 16443613413) (lf 16443613413))) (node (node (lf 9346855575561) (lf 3359067) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 112160655638556) (lf 1482805) (lf 1482805)) (node (lf 130306960629901) (lf 140748629434406) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676909) (lf 1153029267752779812) (lf 15906676909) (lf 15906676909))) (node (node (lf 819738705199775878) (lf 1080947480969371672) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653868811560468630) (lf 139650057355316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 6789077433839769534472) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 1107986671322398776) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 139648916504660) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 9371909865326282195008) (lf 12953575609) (lf 12953575609)) (node (lf 17114587351) (lf 1153029266142167052) (lf 17114587351) (lf 17114587351))) (node (node (lf 1155085) (lf 3473723) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 9371954874934276915216) (lf 61026049810471) (lf 61026049810471)) (node (lf 57730333745161) (lf 698140415546802196) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 6125057705276382412822) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 3359083) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 864776895999770652) (lf 134702322573477) (lf 134702322573477)) (node (lf 130856783495310) (lf 1107993270875504708) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114734831) (lf 8560262117887677497380) (lf 17114734831) (lf 17114734831))) (node (node (lf 1677893641) (lf 12080144436) (lf 1677893641) (lf 1677893641)) (node (lf 532537) (lf 112163608428616) (lf 532537) (lf 532537)) (node (lf 6510288983) (lf 8707610875103090622472) (lf 6510288983) (lf 6510288983)) (node (lf 7986913385) (lf 972885277557784644) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 1543626759) (lf 1543626759)) (node (lf 1035923583015338118) (lf 6420169578360718196752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 1080987063388209236) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 7231862345302922264590) (lf 876645) (lf 876645))) (node (node (lf 112711552835723) (lf 3342661) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040452239) (lf 117657945423896) (lf 16040452239) (lf 16040452239)) (node (lf 1044945627757707400) (lf 972862741730230294) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 860233) (lf 1044917583902015510) (lf 860233) (lf 860233))) (node (node (lf 83418980840614172431630340) (lf 3309943) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 9371909845535072895004) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1071984265065775208) (lf 1728595) (lf 1728595)) (node (lf 1657386792527921232) (lf 8560118003799113007142) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 119307280490633) (lf 688195) (lf 119307280490633) (lf 119307280490633)) (node (lf 516139) (lf 131955757547606) (lf 516139) (lf 516139)) (node (lf 123159866687688) (lf 891787498379329544) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007731) (lf 8560262136579375169606) (lf 1007731) (lf 1007731)))) (node (node (node (lf 7305658333200028598407) (lf 3244321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 112159850332176) (lf 1400875) (lf 1400875)) (node (lf 12027664485213765386246) (lf 85221278613512) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990851) (lf 9076861011850404134926) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980976582788) (lf 3539277) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131954281660588) (lf 8265006119719660945432) (lf 131954281660588) (lf 131954281660588)) (node (lf 59928820162629) (lf 1062939682415673380) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 828752496758816804) (lf 16040943787) (lf 16040943787))) (node (node (lf 47830433718291) (lf 3506559) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015777091735) (lf 105564793733166) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400518164) (lf 7231754255613330292744) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662515) (lf 1153051258119880742) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663780156267462668) (lf 1080958476085649452) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 8264952088618760306734) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 9076861008551869251592) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529086) (lf 8781713147352444665944) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 155653) (lf 141304358953183) (lf 1153055659521900632) (lf 155653)) (node (lf 990895282651873428) (lf 864790095440904244) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 8265060175009817395246) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 6051198665889813790732) (lf 1827019) (lf 1827019))) (node (node (lf 1677795333) (lf 3227943) (lf 1677795333) (lf 1677795333)) (node (lf 15772000427) (lf 139647641436176) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 1098963530357309448) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 8707538824106122330132) (lf 7852597349) (lf 7852597349))) (node (node (lf 1215997189231337482) (lf 3375445) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 1466419) (lf 8855355973274968883224) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 140748495216676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 9002839860469435924516) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256777027746147745798) (lf 864770297789153296) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 100617327796375) (lf 123156980039726) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 6051171642093026263048) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 8560172056890246201400) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 17248821441) (lf 1597587) (lf 1597587)) (node (lf 10625756967207180632080) (lf 963882476215304259) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 8523341879) (lf 9371810780636921724982) (lf 8523341879) (lf 8523341879)) (node (lf 1810637) (lf 6789149493632830849036) (lf 1810637) (lf 1810637))) (node (node (lf 900803498022609028) (lf 3424565) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12684992677) (lf 900799095949033488) (lf 12684992677) (lf 12684992677)) (node (lf 48933166964745) (lf 140746884603916) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 8560117993903508357140) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957263) (lf 3318163) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 139648446742556) (lf 31339638464533) (lf 31339638464533)) (node (lf 1062970472097415308) (lf 1044936279022436408) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856929839) (lf 8781541981979301953572) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 963870385950048390) (lf 810737553593761820) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 117659958689846) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 6125057697579801018376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421687) (lf 8707908139066776682552) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682631049378) (lf 83572547584016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17248559293) (lf 8855355999663247949896) (lf 17248559293) (lf 17248559293)) (node (lf 6510288977) (lf 1153040261258608652) (lf 6510288977) (lf 6510288977))) (node (node (lf 42334217707533) (lf 3408193) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328842320922066958) (lf 7895909108658213191704) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128106595147973) (lf 891797948303196180) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 7969732112650693017622) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 8265042150715703230492) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 1044943975603830854) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 1153040262869221412) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410057) (lf 12886237248) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719513) (lf 139651399532616) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 7969822176946659196936) (lf 6510288981) (lf 6510288981)) (node (lf 7986683961) (lf 8781623064364780814404) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4765048839) (lf 3277077) (lf 4765048839) (lf 4765048839)) (node (lf 7046750245) (lf 702640712344371216) (lf 7046750245) (lf 7046750245)) (node (lf 97926681115941660810297348) (lf 698134917183275016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 8707601871202370748430) (lf 1925349) (lf 1925349))) (node (node (lf 112710479126669) (lf 3293511) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953444525) (lf 8264925054926368129048) (lf 12953444525) (lf 12953444525)) (node (lf 7181279307) (lf 140747891458070) (lf 7181279307) (lf 7181279307)) (node (lf 1080992019110461640) (lf 7231871364596804927524) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86321931657349) (lf 3473785) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258023) (lf 100067101294636) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309182611) (lf 1099008061853302892) (lf 16309182611) (lf 16309182611)) (node (lf 16175194345) (lf 8560172046994641551398) (lf 16175194345) (lf 16175194345))) (node (node (lf 972878684850667668) (lf 15033720928) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548467) (lf 8264925065921484406828) (lf 1548467) (lf 1548467)) (node (lf 123159866572952) (lf 972852292208951304) (lf 123159866572952) (lf 123159866572952)) (node (lf 17248919773) (lf 1071975465952673872) (lf 17248919773) (lf 17248919773))))) (node (node (node (node (lf 1106053) (lf 1153061708850118846) (lf 1153051262549065832) (lf 1106053)) (node (lf 4362313753) (lf 900827140743299136) (lf 4362313753) (lf 4362313753)) (node (lf 1581245) (lf 9371954891426951331886) (lf 1581245) (lf 1581245)) (node (lf 1663131) (lf 6125057699778824273932) (lf 1663131) (lf 1663131))) (node (node (lf 79791760533807327459983364) (lf 3457321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 810727103401459728) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 738675560435449868) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 7305649324896429572116) (lf 7852564549) (lf 7852564549))) (node (node (lf 96216999387271) (lf 3490133) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405043) (lf 8855446045267516456984) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114897932) (lf 972868789379727398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177963) (lf 882795692287361060) (lf 16175177963) (lf 16175177963))) (node (node (lf 100615582834835) (lf 1080943082922860560) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 105565196386356) (lf 135802505322663) (lf 135802505322663)) (node (lf 103366625961301253300994070) (lf 8707502788712033533960) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662517) (lf 891813886658396216) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 1080976073842098252) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 7527172407557188288576) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 7231952416195958210572) (lf 6510338135) (lf 6510338135))) (node (node (lf 5033287691) (lf 3359031) (lf 5033287691) (lf 5033287691)) (node (lf 15906349229) (lf 918813494458548240) (lf 15906349229) (lf 15906349229)) (node (lf 44535120437257) (lf 747682759824424974) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 1044916484390387732) (lf 7986864231) (lf 7986864231))) (node (node (lf 5435957257) (lf 3473761) (lf 5435957257) (lf 5435957257)) (node (lf 93091568025198314593337380) (lf 8264925057125391384604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966907023) (lf 891820488761327684) (lf 14966907023) (lf 14966907023)) (node (lf 69826438291503) (lf 972867685371740196) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31337759301653) (lf 11544059948) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655833) (lf 109964048269376) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 8560027915313891016712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 1153049060304551992) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 7379382255796850196496) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 1008918473160163404) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 1153049057351761932) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81000834017446539126980612) (lf 3522881) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452175) (lf 95667712540696) (lf 11745452175) (lf 11745452175)) (node (lf 128106595147913) (lf 1062934734143586324) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 828744800177422358) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46730922074131) (lf 3457393) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702322458773) (lf 9371864809538799108124) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 1044953871208480856) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 9076843009546522525732) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 13423108168) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717040857240) (lf 131955086458956) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510288969) (lf 1153022668803866632) (lf 6510288969) (lf 6510288969)) (node (lf 7047159865) (lf 9076843027138708570180) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 13355786375) (lf 13355786375)) (node (lf 3825508361) (lf 9371648630159615164432) (lf 3825508361) (lf 3825508361)) (node (lf 1026932878649893058) (lf 738675560167014408) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925351) (lf 1153011674090078222) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3457353) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174817455) (lf 8264952076524132401176) (lf 16174817455) (lf 16174817455)) (node (lf 13758980235) (lf 882795697320525860) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 8560036937906308562980) (lf 1925227) (lf 1925227))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 11543412780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 140753998102555) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248952557) (lf 140748629082150) (lf 17248952557) (lf 17248952557))) (node (node (lf 1286299) (lf 16107044931) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 7527172396562072010796) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 140746615816200) (lf 761883) (lf 761883)) (node (lf 140753864851676) (lf 1108013059601662032) (lf 140753864851676) (lf 140753864851676))))) (node (node (node (node (lf 1597573) (lf 17249067249) (lf 9076870070726705397868) (lf 1597573)) (node (lf 6510092317) (lf 107215269298240) (lf 6510092317) (lf 6510092317)) (node (lf 12684992669) (lf 8265006135112823734324) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 738667310071709708) (lf 6510321741) (lf 6510321741))) (node (node (lf 84122371432581) (lf 3457325) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532865973856059428) (lf 8264961079325340647440) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120453701) (lf 882790748511567884) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 8781388850795878055956) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222791) (lf 3424599) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 100066027552796) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629957) (lf 1098969578946330662) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175177933) (lf 8781532974780047196196) (lf 16175177933) (lf 16175177933))) (node (node (lf 118209782161559) (lf 13087473688) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 117659824472116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 7969660047360073564168) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896983) (lf 1062950674377605176) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 123156241842260) (lf 1351717) (lf 1351717)) (node (lf 1144019871287656622) (lf 7896125303430559924288) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843423) (lf 8781478918390379118604) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3359035) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 963849490866536464) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333810761) (lf 1044920335231418382) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 9076843000750429503508) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731940489) (lf 3162467) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 7896026204447548293148) (lf 101716973740197) (lf 101716973740197)) (node (lf 122059348295822) (lf 1044942876092203076) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194347) (lf 1098968476817162276) (lf 16175194347) (lf 16175194347))) (node (node (lf 5972893719) (lf 11677491246) (lf 5972893719) (lf 5972893719)) (node (lf 466997) (lf 123158187999296) (lf 466997) (lf 466997)) (node (lf 48934106603593) (lf 747672310303211528) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050111280234678) (lf 891820483728162884) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1543577607) (lf 3326221) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 8264825971336519286800) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 9371954907919625748556) (lf 1630403) (lf 1630403)) (node (lf 140752589668568) (lf 6051207674188580175886) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 112709673787531) (lf 3227973) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040452263) (lf 109961363914776) (lf 16040452263) (lf 16040452263)) (node (lf 128107668906121) (lf 828747553654112278) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161865) (lf 8560172038198548529174) (lf 7584161865) (lf 7584161865))) (node (node (lf 46732801187861) (lf 3506547) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 1144000075715477532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396644407632368042000) (lf 140751984590875) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1657386792662171752) (lf 1153052357497307172) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 119307280507017) (lf 13690830915) (lf 119307280507017) (lf 119307280507017)) (node (lf 499763) (lf 16107044948) (lf 499763) (lf 499763)) (node (lf 123709622509721) (lf 8560172030501967134728) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693418338057388088) (lf 1044943972181082182) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 11208417415) (lf 11208417415)) (node (lf 1333122668064718884) (lf 100065222246416) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1026932878448541828) (lf 882790748243132424) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990891) (lf 8781478919489890746382) (lf 1990891) (lf 1990891))) (node (node (lf 7527046280383705464964) (lf 3440973) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174653585) (lf 9371765728147973521432) (lf 16174653585) (lf 16174653585)) (node (lf 44535388921925) (lf 90168208523300) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 1153012775078117412) (lf 15906726091) (lf 15906726091))) (node (node (lf 810733704834072708) (lf 3408255) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957911) (lf 139649520484396) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 6051162634893771505672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395719213236274) (lf 8707908129171172032550) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1946329101) (lf 17047249022) (lf 1946329101) (lf 1946329101)) (node (lf 1400987) (lf 8265105209906579554348) (lf 1400987) (lf 1400987)) (node (lf 778267) (lf 8781695088973470040072) (lf 778267) (lf 778267)) (node (lf 134156258083004) (lf 8781695132953935151192) (lf 134156258083004) (lf 134156258083004))))) (node (node (node (node (lf 1597575) (lf 141304358904001) (lf 1597575) (lf 1597575)) (node (lf 6510092305) (lf 1144021520621748288) (lf 6510092305) (lf 6510092305)) (node (lf 4362592311) (lf 8265105214304626065460) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 8781388846397831544844) (lf 6241755165) (lf 6241755165))) (node (node (lf 684626317392527492) (lf 3408175) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234469) (lf 8265006115321614434320) (lf 11611234469) (lf 11611234469)) (node (lf 48933703852103) (lf 1062934733606715404) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 6789149498030877360148) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140973581) (lf 3391835) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579237) (lf 10469670940) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062970472097464516) (lf 882806692436803640) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307497500845) (lf 891802891542118436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963853893275631750) (lf 10469269532) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 105565330604086) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 675614716265152520) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 8560262128882793775160) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 1080981565829988419) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744825) (lf 8855446067257749012544) (lf 141300197744825) (lf 141300197744825)) (node (lf 2089183) (lf 972854491232206860) (lf 2089183) (lf 2089183))) (node (node (lf 24740152582155) (lf 3506491) (lf 24740152582155) (lf 24740152582155)) (node (lf 34637770711055) (lf 85772107743256) (lf 34637770711055) (lf 34637770711055)) (node (lf 99135754527527676485877828) (lf 738675560972320788) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 6789140491931134230550) (lf 15638257863) (lf 15638257863))) (node (node (lf 3422740499) (lf 3195245) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573461) (lf 8855301932278463594524) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071978770662473870) (lf 140750642249755) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203907735727) (lf 8707836070477622345764) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3825410069) (lf 13087703092) (lf 3825410069) (lf 3825410069)) (node (lf 4362543129) (lf 13422461000) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348761) (lf 1153012773199069192) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986913369) (lf 1044942872669454404) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 2617368583) (lf 3260687) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981061849222) (lf 6641530507245635469328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 1144037459110920276) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 7305649321597894688782) (lf 942181) (lf 942181))) (node (node (lf 86321394720901) (lf 3162439) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 123155503644696) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 1044920335768289302) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 9076770944255903072278) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 83418980840616371656237060) (lf 3375481) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772698647) (lf 8855446047466539712540) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 1099005862830047336) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 8707691956389057855526) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119309428007061) (lf 14362001443) (lf 119309428007061) (lf 119309428007061)) (node (lf 516123) (lf 139652339056726) (lf 516123) (lf 516123)) (node (lf 1008925627905540248) (lf 7969885227341442498568) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007723) (lf 8781623065464292442182) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1122313) (lf 3277089) (lf 1122313) (lf 1122313)) (node (lf 3154485291) (lf 9664364560) (lf 3154485291) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 972852292208517128) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990819) (lf 6051207677487115059220) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3178833) (lf 1171471) (lf 1171471)) (node (lf 131953073684624) (lf 7527172385566955733016) (lf 131953073684624) (lf 131953073684624)) (node (lf 44535388872717) (lf 1062939680268189732) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458493610) (lf 7969822192339821985828) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47832447000599) (lf 3539327) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 109962840309806) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 7305541231908302716936) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1153056755678101542) (lf 16577880275) (lf 16577880275))) (node (node (lf 103914386137229) (lf 819750800632234030) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575917) (lf 8264961095818015064110) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1153056753664835592) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 9076861052532334362712) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 155659) (lf 141304358887647) (lf 1153056759033544792) (lf 155659)) (node (lf 990895282651873420) (lf 1008905279020490804) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 1008901980485746734) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 6789068428839538032652) (lf 1826971) (lf 1826971))) (node (node (lf 1677860873) (lf 3309863) (lf 1677860873) (lf 1677860873)) (node (lf 11745452171) (lf 8264916043329066860560) (lf 11745452171) (lf 11745452171)) (node (lf 13490512007) (lf 1107970729612066824) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 6125057704176870785044) (lf 7047258181) (lf 7047258181))) (node (node (lf 1215997189231337478) (lf 3391829) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 3691421747) (lf 963853888913047576) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 828753601303609382) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 59930162339885) (lf 9076626836764408348708) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 84023517546404981246148614) (lf 918813493921603600) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418983) (lf 131953073193006) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 6124958618387998687240) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852679253) (lf 8707746009480191049784) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 7158066364012550996100) (lf 141303419248833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 1008918473160097859) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 8265060179407863906358) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 7231871351402665394188) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 3473717) (lf 1138699) (lf 1138699)) (node (lf 11611185293) (lf 7896107262643771342864) (lf 11611185293) (lf 11611185293)) (node (lf 57729259986953) (lf 698139315632504846) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 8707691946493453205524) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 3375457) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864341) (lf 7084324429206577840156) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681671) (lf 1062950677531951160) (lf 16040681671) (lf 16040681671)) (node (lf 62129856897071) (lf 9002902910864219226148) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1253401) (lf 864780749122306076) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 123157516910646) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 6789140484234552836104) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 8781695115361749106744) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284114751620) (lf 6346364587667236257808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17248559289) (lf 1008916274136907848) (lf 17248559289) (lf 17248559289)) (node (lf 12986944728738600517712) (lf 8707908114877520871436) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217805837) (lf 3440961) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 8264843990133075312664) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 110514274869385) (lf 85222083919892) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 8560027923010472411158) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 9371846795140289593372) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 1062958374113345606) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911023) (lf 8707908128071660404772) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893705) (lf 12885450816) (lf 5972893705) (lf 5972893705)) (node (lf 106115288703129) (lf 13690896460) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332377) (lf 8560117987306438590472) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852597337) (lf 9076770969544670511172) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 9597689991) (lf 3162391) (lf 9597689991) (lf 9597689991)) (node (lf 3825524745) (lf 7895909104260166680592) (lf 3825524745) (lf 3825524745)) (node (lf 97926681115943859833552900) (lf 698136016694919176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 8781388847497343172622) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3342663) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468561) (lf 7084360455804573614104) (lf 11745468561) (lf 11745468561)) (node (lf 5167996939) (lf 747687708499165220) (lf 5167996939) (lf 5167996939)) (node (lf 128108541542600) (lf 7305658340891777351716) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339658901) (lf 3506553) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638307581975) (lf 105564659515436) (lf 34638307581975) (lf 34638307581975)) (node (lf 1089988771729391762) (lf 1108015261108060268) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952559) (lf 891803991053746214) (lf 17248952559) (lf 17248952559))) (node (node (lf 972878684850667656) (lf 15033172035) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548459) (lf 8264952087519248678956) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 1044909887320621064) (lf 778333) (lf 778333)) (node (lf 17248919741) (lf 140751984590928) (lf 17248919741) (lf 17248919741))))) (node (node (node (node (lf 1138821) (lf 1153061708849987774) (lf 9076870068527682142312) (lf 1138821)) (node (lf 6509797401) (lf 918841539252813888) (lf 6509797401) (lf 6509797401)) (node (lf 12685058221) (lf 8264961099116549947444) (lf 12685058221) (lf 12685058221)) (node (lf 999920077649821850) (lf 6789140486433576091660) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 84122371432583) (lf 3375405) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 8264952072126085890064) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 738667312957390860) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 738671708118220820) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956871) (lf 3539285) (lf 9731956871) (lf 9731956871)) (node (lf 12148170899) (lf 94568469331996) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871749) (lf 1044926383417786406) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 7969876235535350530084) (lf 15906726093) (lf 15906726093))) (node (node (lf 118207768879251) (lf 734172511369134104) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 109963242962996) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 6789068426640514777096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 8560181064089500958776) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 1144026463994478659) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 7896107289032050409536) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 828739302619283468) (lf 8523620447) (lf 8523620447))) (node (node (lf 9597722763) (lf 3424567) (lf 9597722763) (lf 9597722763)) (node (lf 15906218125) (lf 7896125277042280857616) (lf 15906218125) (lf 15906218125)) (node (lf 57730333745221) (lf 828747553117241358) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 8560262109091584475156) (lf 7449927751) (lf 7449927751))) (node (node (lf 79724190736521) (lf 3490145) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 7084360458003596869660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040648847) (lf 107762542051396) (lf 16040648847) (lf 16040648847)) (node (lf 13503584177088541573222) (lf 1044925280483409956) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 48929945346069) (lf 11543273516) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543157) (lf 112163071557696) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 8707601867903835865096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 9076861034940148318264) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 7231862348606289805445) (lf 3195149) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691372583) (lf 7526956208386795044880) (lf 3691372583) (lf 3691372583)) (node (lf 614467) (lf 8265105227498765598796) (lf 614467) (lf 614467)) (node (lf 123709958095064) (lf 9076861010750892507148) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 81000834017453136398098436) (lf 3547567) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040452267) (lf 98966247473176) (lf 16040452267) (lf 16040452267)) (node (lf 128107668906181) (lf 1107970730417373204) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 7969822184643240591382) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 963856087936303132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843385361) (lf 1062968269717995608) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 1153049058962374692) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094462613) (lf 13422362691) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532897432) (lf 139651667968076) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288921) (lf 7305793433487435923464) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338862825560) (lf 1153049061109858372) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 10134610055) (lf 3391773) (lf 10134610055) (lf 10134610055)) (node (lf 7046897701) (lf 94567664025616) (lf 7046897701) (lf 7046897701)) (node (lf 918844288368394372) (lf 747682759421771784) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990887) (lf 8560036925811680657422) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3490121) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174669969) (lf 7084369463003828371480) (lf 16174669969) (lf 16174669969)) (node (lf 1925323) (lf 891802896575283236) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 8707610890496253411364) (lf 7449976939) (lf 7449976939))) (node (node (lf 702645114753925252) (lf 3416479) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104703966975552176150) (lf 117659287601196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 5239505895649074839560) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952553) (lf 8560262118987189125158) (lf 17248952553) (lf 17248952553))) (node (node (lf 1269907) (lf 16107724912) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 8265042159511796252716) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 8560262102494514708488) (lf 778323) (lf 778323)) (node (lf 140753864851644) (lf 140753058463824) (lf 140753864851644) (lf 140753864851644))))) (node (node (node (node (lf 1138823) (lf 17249067233) (lf 9076897092324469669996) (lf 1138823)) (node (lf 4362280977) (lf 963877535526600768) (lf 4362280977) (lf 4362280977)) (node (lf 1548461) (lf 8265042163909842763828) (lf 1548461) (lf 1548461)) (node (lf 6510321693) (lf 7969732107153134878732) (lf 6510321693) (lf 6510321693))) (node (node (lf 110510650499205) (lf 3506477) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532857727317475340) (lf 9371765723749927010320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166964805) (lf 85221547048972) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 9002749779680795328532) (lf 15638241477) (lf 15638241477))) (node (node (lf 783705509597364358) (lf 3490135) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308920467) (lf 105563585773596) (lf 16308920467) (lf 16308920467)) (node (lf 121509793800333) (lf 140748628738075) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177901) (lf 9002893903664964468772) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782145171) (lf 918817891968114712) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 123157382692916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 8559955857719852957704) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896951) (lf 1071957873766563896) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 4630683653) (lf 4630683653)) (node (lf 3557138469) (lf 123151745450051) (lf 3557138469) (lf 3557138469)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 9076626823570268815372) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624270987) (lf 3391803) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 8265105194513416765456) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 1062934733740933134) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 9076861015148939018260) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724123619464) (lf 3195235) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740181) (lf 8264961085922410414108) (lf 101716973740181) (lf 101716973740181)) (node (lf 130855441318030) (lf 1062957274601717828) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203907735783) (lf 1107975676206120996) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 31337759301641) (lf 13087653934) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639449) (lf 131954281152576) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 7969741112153366380552) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 7969885260326791331908) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617319431) (lf 3162383) (lf 2617319431) (lf 2617319431)) (node (lf 819750800901554310) (lf 8855121781696298680336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663171) (lf 1008923970718318676) (lf 1663171) (lf 1663171)) (node (lf 140752589652184) (lf 6125057700878335901710) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 95118293049483) (lf 3260741) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819226767) (lf 112160387203096) (lf 12819226767) (lf 12819226767)) (node (lf 1044953874296258756) (lf 882790749182656534) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 925801) (lf 891795194960723990) (lf 925801) (lf 925801))) (node (node (lf 83417800140907063963435012) (lf 3277173) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 8265105201110486532124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716465226405969936) (lf 140751984877656) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1657386792662171728) (lf 1153056755543883812) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 119309428007063) (lf 13691805772) (lf 119309428007063) (lf 119309428007063)) (node (lf 499755) (lf 17046683732) (lf 499755) (lf 499755)) (node (lf 119311441666201) (lf 9076680864566774104072) (lf 119311441666201) (lf 119311441666201)) (node (lf 1693417238545760312) (lf 1107994367903793222) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786177097736) (lf 105562780467216) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 1630279) (lf 891787497707888648) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 8781623034677966864398) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980976582794) (lf 3457357) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174817425) (lf 7379562404179991855128) (lf 16174817425) (lf 16174817425)) (node (lf 59928820162635) (lf 972867689868099620) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726059) (lf 7231952429390097743908) (lf 15906726059) (lf 15906726059))) (node (node (lf 810733705035423876) (lf 3441023) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802102669491) (lf 98967723868206) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974708232082422267924) (lf 6124949611188743929864) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577896691) (lf 1153049059096592422) (lf 16577896691) (lf 16577896691))) (node (node (lf 4093878293) (lf 918828892922937388) (lf 4093878293) (lf 4093878293)) (node (lf 855787295240175770) (lf 8855446056262632734764) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 680011) (lf 9076842994153359736840) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 9076843038133824847960) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204363) (lf 141304358772929) (lf 1204363) (lf 1204363)) (node (lf 1297071878934036496) (lf 918844286085726280) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 4362592303) (lf 9371954894725486215220) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 9002749775282748817420) (lf 15101305037) (lf 15101305037))) (node (node (lf 900799099506311300) (lf 3457327) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234445) (lf 8855301925681393827856) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874311) (lf 1107970729880502284) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 8560036929110215540756) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898509) (lf 3440987) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579221) (lf 117658213859356) (lf 31339638579221) (lf 31339638579221)) (node (lf 990904631520952460) (lf 891813891691561016) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906480301) (lf 7969885242734605287460) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870386017198226) (lf 10940022812) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 35737953558581) (lf 109963377180726) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441649815) (lf 7969669054559328321544) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975031351) (lf 8781623057767711047736) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 1144037459110920259) (lf 125905692565637) (lf 125905692565637)) (node (lf 17248559295) (lf 9371954901322555981888) (lf 17248559295) (lf 17248559295)) (node (lf 1843297) (lf 1044912086343876620) (lf 1843297) (lf 1843297))) (node (node (lf 42333143932939) (lf 3522875) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 6346382606463792283672) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754527523827993837576) (lf 747682760227078164) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 7231862349700968775702) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 9371810766343270563868) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395977) (lf 108862053679174) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 8781623046772594769956) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893717) (lf 12214362166) (lf 5972893717) (lf 5972893717)) (node (lf 466969) (lf 117661166649416) (lf 466969) (lf 466969)) (node (lf 5973401673) (lf 7231952413996934955016) (lf 5973401673) (lf 5973401673)) (node (lf 7986913337) (lf 1107993268392165444) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4764852231) (lf 3326223) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 7084252365015470014480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412128261) (lf 8855446079352376918102) (lf 46734412128261) (lf 46734412128261)) (node (lf 827459) (lf 738668409583337486) (lf 827459) (lf 827459))) (node (node (lf 95117487743109) (lf 3211591) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971431) (lf 131951596797976) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874296258696) (lf 1062934734277804054) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388489) (lf 1153040261929697302) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321931657363) (lf 3408249) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 9371954881531346681884) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718215763) (lf 1108013062084804712) (lf 7718215763) (lf 7718215763)) (node (lf 141303419363565) (lf 8781478932684030279718) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 119309428007049) (lf 14362632278) (lf 119309428007049) (lf 119309428007049)) (node (lf 417835) (lf 131956428636256) (lf 417835) (lf 417835)) (node (lf 123159866687640) (lf 8560181037701221892104) (lf 123159866687640) (lf 123159866687640)) (node (lf 17248985325) (lf 9076843028238220197958) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1140924423) (lf 3260709) (lf 1140924423) (lf 1140924423)) (node (lf 7181033515) (lf 117657408552976) (lf 7181033515) (lf 7181033515)) (node (lf 98531217821732469624815622) (lf 972862740790706184) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 6789077440436839301140) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9961448974183116652550) (lf 3211601) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1080969475363537040) (lf 900803493995544600) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 59928820162573) (lf 1071946881670430756) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 8560118002699601379364) (lf 1941613) (lf 1941613))) (node (node (lf 47832446984211) (lf 10939924496) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 112161863598126) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 630578719991365640) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880243) (lf 7305793459875714990136) (lf 16577880243) (lf 16577880243))) (node (node (lf 121506572181645) (lf 1008901984982138926) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575901) (lf 7379562416274619760686) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 6051171644292049518604) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 9003083083436616695896) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 286739) (lf 141304358887615) (lf 8781713156148537688168) (lf 286739)) (node (lf 8117414155484147122316) (lf 1080962874132160564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 8265105211006091182126) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 8559955859918876213260) (lf 1728715) (lf 1728715))) (node (node (lf 4899086345) (lf 3326247) (lf 4899086345) (lf 4899086345)) (node (lf 15772016811) (lf 6715398548333900709904) (lf 15772016811) (lf 15772016811)) (node (lf 127008023060679) (lf 140747891343368) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 6789140490831622602772) (lf 7852630117) (lf 7852630117))) (node (node (lf 96216999387275) (lf 3424597) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691405331) (lf 1008889885857841176) (lf 3691405331) (lf 3691405331)) (node (lf 100344827939109294114947084) (lf 882796796832153638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144620) (lf 1153022670682914852) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10256777044238889312262) (lf 1008885487811190800) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135801968418967) (lf 139649654702126) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 6789041405042750504968) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852433461) (lf 9002893914660080746552) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1089541) (lf 1157564758318907584) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 1080976071694614604) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 8265105215404137693238) (lf 12953575607) (lf 12953575607)) (node (lf 1810589) (lf 9076545758776975998988) (lf 1810589) (lf 1810589))) (node (node (lf 1006739467) (lf 3506485) (lf 1006739467) (lf 1006739467)) (node (lf 15906218149) (lf 8265042144118633463824) (lf 15906218149) (lf 15906218149)) (node (lf 48933703852101) (lf 698140415144149006) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 891794095449096212) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361882121) (lf 3408225) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 8264916049926136627228) (lf 64324987297813) (lf 64324987297813)) (node (lf 13624729743) (lf 1071957876786708536) (lf 13624729743) (lf 13624729743)) (node (lf 69826572574767) (lf 9076689887159191650340) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1677910037) (lf 918820090991370268) (lf 1677910037) (lf 1677910037)) (node (lf 4362543159) (lf 131953610063926) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571222) (lf 738665111048454152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 9003056044246666379320) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074183301) (lf 3260681) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682161262724) (lf 6420151563962208682000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620231151800) (lf 8265105225299742343240) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490649) (lf 8781695091172493295628) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 80999653353768227677749252) (lf 3473729) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142328850567594819598) (lf 8855139800492854706200) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906183) (lf 972862741596012564) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 9076536757075279380502) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 918820091528314908) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843418129) (lf 127553751547984) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718383) (lf 8781695104366632828964) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155865) (lf 13087801408) (lf 5973155865) (lf 5973155865)) (node (lf 105565532897460) (lf 117661435084876) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973385289) (lf 8707691939896383438856) (lf 5973385289) (lf 5973385289)) (node (lf 7852597305) (lf 1153040265016705092) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 10134560903) (lf 3211543) (lf 10134560903) (lf 10134560903)) (node (lf 7046897703) (lf 8264843985735028801552) (lf 7046897703) (lf 7046897703)) (node (lf 125907840344261) (lf 698139315229851656) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 9002749776382260445198) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3408201) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174669997) (lf 7379508360984463310872) (lf 16174669997) (lf 16174669997)) (node (lf 1679563) (lf 747687706351681572) (lf 1679563) (lf 1679563)) (node (lf 131957033582792) (lf 747687703466000420) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 99516071190661) (lf 3539321) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 109962706092076) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 1099009161364930670) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347177) (lf 972868784883367974) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 972878684850651272) (lf 15033983072) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548443) (lf 8264961094718503436332) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 1062924286098538504) (lf 761939) (lf 761939)) (node (lf 17248788669) (lf 1062977062656868432) (lf 17248788669) (lf 17248788669))))) (node (node (node (node (lf 1204357) (lf 1153061708313116862) (lf 1153052362060709992) (lf 1204357)) (node (lf 4362313745) (lf 105564055699520) (lf 4362313745) (lf 4362313745)) (node (lf 12685058205) (lf 7379562419573154644020) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 7231862344203410636812) (lf 1810525) (lf 1810525))) (node (node (lf 110510650499207) (lf 3391789) (lf 110510650499207) (lf 110510650499207)) (node (lf 59927477723149) (lf 7084369458605781860368) (lf 59927477723149) (lf 59927477723149)) (node (lf 8486466154191170060422) (lf 747682759690207244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 7969732111551181389844) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745239183) (lf 3359063) (lf 11745239183) (lf 11745239183)) (node (lf 16308936883) (lf 95667980976156) (lf 16308936883) (lf 16308936883)) (node (lf 112713566560397) (lf 1062940781927301158) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 8560172045895129923620) (lf 15906726061) (lf 15906726061))) (node (node (lf 100615582834823) (lf 10939990040) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 112162266251316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 7305577260705321746440) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706416615604) (lf 972878680488017976) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 117653516222499) (lf 1400995) (lf 1400995)) (node (lf 17114325175) (lf 9371846814931498893376) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 8560117989505461846028) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476770955) (lf 3473719) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 8265060158517142978576) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 882790748645785614) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 8781623037976501747732) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956877) (lf 3514795) (lf 9731956877) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 7379508363183486566428) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16040845455) (lf 972885277557686299) (lf 16040845455) (lf 16040845455)) (node (lf 13503521126143666995246) (lf 1062939679261327396) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1677910025) (lf 13087637548) (lf 1677910025) (lf 1677910025)) (node (lf 4362543157) (lf 12885590080) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 1153011673687425032) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365782) (lf 1153051259327840312) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 684626313834856464) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 8855401037858544992332) (lf 680003) (lf 680003)) (node (lf 1153045214564942040) (lf 1153056753933271052) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 86321394720907) (lf 3178821) (lf 86321394720907) (lf 86321394720907)) (node (lf 12819226791) (lf 100065759117336) (lf 12819226791) (lf 12819226791)) (node (lf 119310502109321) (lf 738675561106538518) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161895) (lf 7305793441184017317910) (lf 7584161895) (lf 7584161895))) (node (node (lf 46731190542357) (lf 3506545) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 1008892084881096732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192721) (lf 1071975468972752984) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 9076861023945032040484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307280507029) (lf 13423370312) (lf 119307280507029) (lf 119307280507029)) (node (lf 105565532881048) (lf 14362001492) (lf 105565532881048) (lf 105565532881048)) (node (lf 103971162662587912732344344) (lf 882780299124572168) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1693418338862825528) (lf 9076861041537218084932) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 11208351879) (lf 11208351879)) (node (lf 7046733833) (lf 95667175669776) (lf 7046733833) (lf 7046733833)) (node (lf 8412634141899923931268) (lf 828747552714588168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 7969822180245194080270) (lf 1892547) (lf 1892547))) (node (node (lf 6346382602072256233604) (lf 3375437) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953428113) (lf 8264961083723387158552) (lf 12953428113) (lf 12953428113)) (node (lf 1663115) (lf 90165322481691) (lf 1663115) (lf 1663115)) (node (lf 109412288176133265261412394) (lf 9002758795676143108132) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 810733705035423890) (lf 3359103) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93696104730989123407757334) (lf 123156845821996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 5460866824533992112136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 8781623047872106397734) (lf 1990771) (lf 1990771))) (node (node (lf 1269899) (lf 17046986878) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 8265060173910305767468) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 8781623031379431981064) (lf 778315) (lf 778315)) (node (lf 140753864720572) (lf 1108015258624950352) (lf 140753864720572) (lf 140753864720572))))) (node (node (node (node (lf 1204359) (lf 17249067201) (lf 1153055660864077932) (lf 1204359)) (node (lf 6509764625) (lf 1080969471201927232) (lf 6509764625) (lf 6509764625)) (node (lf 1548445) (lf 918833285667848244) (lf 1548445) (lf 1548445)) (node (lf 6241820749) (lf 8560027917512914272268) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187370117) (lf 3522861) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532865973856059404) (lf 7527136352371890192400) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259987013) (lf 972862741059141644) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 9076536755975767752724) (lf 15638241445) (lf 15638241445))) (node (node (lf 1187857) (lf 3277145) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 109961632350236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886822541) (lf 140748629696550) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 9076680879959936892964) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782145159) (lf 963877532842246168) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 131953475846196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653084887) (lf 8707529810309797806088) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800663) (lf 1098979471933440056) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 131948912214083) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 1008911876090396736) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827031) (lf 1153022669072302092) (lf 1827031) (lf 1827031))) (node (node (lf 7453250302387237781643) (lf 3440955) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 8855446040869469945872) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874249) (lf 1098963530759962638) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1153051256911921172) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 3309923) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 9371765730346996776988) (lf 134702591025331) (lf 134702591025331)) (node (lf 130856783528078) (lf 1098986071620747332) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194343) (lf 140748494864420) (lf 16175194343) (lf 16175194343))) (node (node (lf 48929945346057) (lf 12080930868) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543129) (lf 139650862661696) (lf 4362543129) (lf 4362543129)) (node (lf 48934106603545) (lf 8560036922513145774088) (lf 48934106603545) (lf 48934106603545)) (node (lf 1144050110474928310) (lf 8560181070686570725444) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4764803079) (lf 3211535) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981531652258) (lf 85771570872336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728707) (lf 1144031961552699476) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 6789140487533087719438) (lf 843877) (lf 843877))) (node (node (lf 112710479093899) (lf 3293509) (lf 112710479093899) (lf 112710479093899)) (node (lf 16040583343) (lf 10201235480) (lf 16040583343) (lf 16040583343)) (node (lf 972888033719779464) (lf 891797948437413910) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584161865) (lf 8560181045397803286550) (lf 7584161865) (lf 7584161865))) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 8855401011470265925660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716473473078722576) (lf 1062977065811017832) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1657386792662138960) (lf 828753596270444582) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 101715094446217) (lf 1335380) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 123159664394326) (lf 516147) (lf 516147)) (node (lf 123709622395033) (lf 1153029265873731592) (lf 123709622395033) (lf 123709622395033)) (node (lf 1040507) (lf 140750776565830) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13356032135) (lf 3178785) (lf 13356032135) (lf 13356032135)) (node (lf 1333122668064718856) (lf 109960827043856) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12027736550504451858498) (lf 891797947497889800) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925283) (lf 1153040261392826382) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980775231620) (lf 3490125) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564794618000) (lf 864774696976515096) (lf 105564794618000) (lf 105564794618000)) (node (lf 44535388921869) (lf 1044925283906158628) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 7305739405685070168100) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 100067235512366) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726246480931749908) (lf 6789032397843495747592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662547) (lf 9076861025044543668262) (lf 16443662547) (lf 16443662547))) (node (node (lf 6241361941) (lf 918828887084392492) (lf 6241361941) (lf 6241361941)) (node (lf 1548349) (lf 9371954890327439704108) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 1153049057083326472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902529118) (lf 1153049062452035672) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1335435) (lf 17248952545) (lf 1335435) (lf 1335435)) (node (lf 1297089471120080912) (lf 112155823800387) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 8523358271) (lf 7896071254737473241142) (lf 8523358271) (lf 8523358271)) (node (lf 1843421) (lf 9076536751577721241612) (lf 1843421) (lf 1843421))) (node (node (lf 900803497552822404) (lf 3375413) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15906218155) (lf 9371810759746200797200) (lf 15906218155) (lf 15906218155)) (node (lf 44535120453641) (lf 140746883817484) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 828743700665794580) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140973577) (lf 3490139) (lf 1140973577) (lf 1140973577)) (node (lf 29140480991253) (lf 123155772080156) (lf 29140480991253) (lf 29140480991253)) (node (lf 1062962225558880396) (lf 101165472284728) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855504637150434525356) (lf 8560181053094384680996) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7896026202252887867526) (lf 10469531676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 112162400469046) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 8559964864919107715080) (lf 135804250415255) (lf 135804250415255)) (node (lf 113039213249465437307715638) (lf 9076770962947600744504) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 1144046255204073539) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559225) (lf 918844280784126024) (lf 12953559225) (lf 12953559225)) (node (lf 6510338137) (lf 140746884251660) (lf 6510338137) (lf 6510338137))) (node (node (lf 24740957921293) (lf 3350935) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142112669538808283150) (lf 6420169582758764707864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 99135754527527676485861384) (lf 828747553519894548) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 7305649325995941199894) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 7527172387765978988572) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843418185) (lf 972886377069330459) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 9002983975657512042532) (lf 17114718443) (lf 17114718443))) (node (node (lf 31337759285257) (lf 13087719478) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719541) (lf 123158724870216) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401625) (lf 7305739390291907379208) (lf 5973401625) (lf 5973401625)) (node (lf 7986815065) (lf 140750642348100) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2617434119) (lf 3178773) (lf 2617434119) (lf 2617434119)) (node (lf 3825524773) (lf 7379400270195359711248) (lf 3825524773) (lf 3825524773)) (node (lf 97926090784102505085681668) (lf 9371954913417183887446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 7969732108252646506510) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787525) (lf 3227975) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 139648178307096) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296242312) (lf 1071941933532561430) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992019110461640) (lf 9076861016248450646038) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 99516071190675) (lf 3424633) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 95669054717996) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 140753058881640) (lf 16309215443) (lf 16309215443)) (node (lf 16175194349) (lf 9076626837863919976486) (lf 16175194349) (lf 16175194349))) (node (node (lf 828746454143238280) (lf 14362001475) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558540946620442) (lf 139653010145376) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311374549144) (lf 8707754990291166740488) (lf 119311374549144) (lf 119311374549144)) (node (lf 17248985309) (lf 9076861042636729712710) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 4899020807) (lf 3162407) (lf 4899020807) (lf 4899020807)) (node (lf 11745468587) (lf 123154966773776) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 1044920334828765192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 675621313334919188) (lf 1876069) (lf 1876069))) (node (node (lf 1215980696489771014) (lf 3244369) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 131954281660560) (lf 7896107267041817853976) (lf 131954281660560) (lf 131954281660560)) (node (lf 59928551661581) (lf 1107975678689460260) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 8707691955289546227748) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 47832446984199) (lf 9664225296) (lf 47832446984199) (lf 47832446984199)) (node (lf 135802102669479) (lf 11677630510) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 8559919828922833928200) (lf 52232775720983) (lf 52232775720983)) (node (lf 16309182643) (lf 882806687403638840) (lf 16309182643) (lf 16309182643))) (node (node (lf 846763051944411276) (lf 1008913530592428078) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 8265006131814288850990) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 8707502790911056789516) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 9076870059731589120088) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))))
set_option maxRecDepth 524288 in
private def p38954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125c8c08ee719e221fc8c2c4451e6d460e3d987b50d7e142a43fc2270892045c027800b002a0f3c1e6835906160dec87e840f07ea0a7407982f709e20ad4230887f049d46060d281dd03ae3cac746858322ff04e40c1517d889213fc8bdc461105720ac46751078d7e200488391798ce61d228bbc2ad01e613c428b8f0b005e11822ccc00b002a1a047978685055a3c2c28b80f28b2716642c9860ca2eb0e0479a517385aa445a0fdc2a903f644aa8b8c2270d52197a8b7c4490d16159c23150df917e239434645ab88a6131486f45a98b5218042d5516d8eea1a7c33e516b800a03fa8b4c56908c5459e2248061092e161c8b2d15722c745640c251618bc612042ee515f8d3e438281ac451206945763e587c51df20d1c799515b805a00a47094183889611f40c19159a27e23828abc6b10b0e11f28aac1d322a7019c04f43978d8a01ac2474395872a0fa41cb5151807204b488a514f80b2060a8a6c6930dc9452e02c80a70011220e441914992ae21628a3c6790cda45162ce848ea287003c0058198a283002c0cd513f927e21a21abc4d301450d4e1ab83e306a544f631b84810b4541b603b906ca27718cc32851398c761ce4404507d886241f289bc5f9085e20320d0c03901360054079419d8342005c0ce51358456010c1204ae5877a0ee4572513389ce14ca898c01d01ae40da897c61f103e1942449c94d112502d629c8531016a045244bc8cd112d44b613d82c4a25702b40775105a20a4322894c37b06ea0fd2892d12515b9449e4c782151385449610a8bb49cdf39bc0918f8ea24710b41c75121827a066a828d05107e9447e330911d8cc61d2288dcacb042e2e0a818c2c50fae40c27b2c6a70d523d9288cc13d02e1445e0568114a22b02b407947b78eea1e3a3d9c7b30cda1eda889c51708e5444656e910f842e2f7212ec22d0d8e0972886c61d2191442e2fc85fd0a614416228861d08e5195685d91048ca719542fc8652a21325ec45ec3df119a22f21b5c36b12ea22b64b088ac95e71e6c3cb8af2a20f1afc40087b0a20b2b6c1048b1ea2074404881821b15a1440e56d9101842e08545d950ff83d6081287ed0fd042a083c55d50fd95a2082458a50fb83de07ac07850f9845e0a0401250f79002209a4aac8010e9121f664187bb18f920ae41588db0d19201e00c867c8f131ad4346c44b08f511ae228846a85af0b5c4038748846f1a3411b878910fa24fc4aa50f586160fd2879c1d3216543c6024816ca1df05142c98564a1db18cc29950eb92d6210a874d0d311f5439e46d90e592d221024b7c96f12e2240a483c961120d438e3a381150a65438622884cf21bf00fc23850dd8cfa1dec30650db899a1b7a86cc6b70dc1435e4b4882892bf107421b48399072257a86ac44908c111de2258476a1a725a446d48d98bfe182c28e4837906e236273ec1b9035e070c73e4cb980ca01ac2994af595ea31a40d38c6695eb06e40d78cb89497292c57a50d180ee14ca867c4490d0a12a423050cd837a15a458350cb853e0fd2864c6330c99431e3bb860c81f304f40b640f581ea003407c50c58c721eac40650c38fae1e5c3fb50bf885618d440e880d0d7e102c30f87f10de205d2285c635217d141628285e90a15430630885c10c8942fe40e90bd8856203a85dc21704222aea85cc6230fe142de276863b0e7e203c1f586fa82eb1fbc3f887750d3219f20b7c16f001e05d285ac22b007a1a841a282468147028c00580a0a167019c05050b1809211b2857c009105f20bc41650ada0522492855c431102142a634a846aa14f08b41be825aa14b10bc40550a38b36123a850c22d0d7a096284fc76d0d261b8284ec6c50eea0e043da509b86260fd284cc30b0721425e0248170a12b04f40cf509388a208ac0258024a12325ac430508f8d46012c237508d8eea1ed257ec56915f9422e09f83f4816f07bc05b42cf859e0b241fa4917927e245a844c61d210f139c28e5085803a068a841c6c704b5420609e8198a0431884810507f8e8e14da833c1eb20cd41f631d8747101d41ee11686c904b941e6469884f92ae213a83bc86302b141960f59064a0eb2354839c93f10c522a630e851c907f20fc45450718c3e10443f8506f92d62342836c6c904b5243e4b8890ea0d70a4c493888f92da223a48ac92f122941a641c8912a0bf07ac82f50678c4a41962048204a047189481150639146258443750618cbe24ce49988cea0bf189c20b82049297252c3aa505d92de25c444f46e98d721b7a373c6e70cc21ba282dc9470eb1252e4b78971128920ee41d894aa0b30e6482bc3ef05c141560748204a0a708bc11883f4a0a3050c012487f90fe25a4467504f882a1c743f9504d8daa1d5a825c1e1066a0792436c96d10d9412646188a192da2282823c45508ae1832822c5b50ab615ca821c55b0b194106185903f84fe10341fa503d962e2b4c5c6903b881e05941015039841e29da525ca4b0416085452f4a4b9496083c5605037840a08042078170a06b1a7c238503392f610dc465c83f119540c63fe902f92ee22764a6889ca05b251444cc971113140ae09e8024a05325c44b7493392d224ca813c96f12e22302812c3d9052d408e0f580ed2043104c102483d907a21ca80fc6730cc6105c31382030fe605943c7420383d6080a80ec6fb07e6183280dc4ed0a61) (ReplayFast.packedGroup 6 0x1a2c799893b8fba3cda3cfc2cb053e02cc144465b9e6a015433f865b0cae3cbc34386891e663c2c8ef866d23ca3cac8c9858111c6236c491896912b2210449d91d90f3d24ee79a805506b20d9c49d8ec1011600ac7468347039a0f2a3cfc79f0fea3cdc222882723d3187c86451e588a21334373878f21521db420890b8a397471477382651df2015433f865d0cae1ae48f186e10dca3cbc3b687630d0e1a247998f0b0eea13342618f2b1e36479484687b10af618e485e847d078e0f3446d8347034a25a474688410056022a8e2c67f045a1af412d86e10dca0d648f48f35238a3be48538ec1239646ee785868923763cba8e5c4cd09863cac8658f1aa38b471479584c7239547a635e822d04b6478c1bf8f2f1df21a248e591b71e15479e3458f32a3af015c8c951bf8ef20fd28dec38507160fd2041c0831e59456e0db805323cd432e0db86b1239d020e041869121961aec8de50cb8106478c79a869100f63c6c02b86b1238e19bc33586bd1dce099477c87690dce432c889cf2b09ae464c47188db124625a44428841237e46141e681a50116009c889915aa37f3cac1138359049e0ad48c282f9055a456c8f450cb84ca3be4865893b237d432e3b486e7099a3c2c8d082271e6a1ac402b844b0d2233c41ac91bf23ae0ad4216824f1102221c4b588bf11a22394230915709e23b0438f83730556432a8ebd1d71e6d197e4b589350cbd1fa638f87e92195475e0d28cf1088a0be41e782ab053e0c2c1fa837923ad478e34886b9239b1da4370408381061aec8e68f2b23c63cd48ec86e10d261eec79951e3a36e3c2c0178f2b23c63b9c02a82651df246bc468896b108647a60e2808aa3c71aec11691e304b546de35d84c3236d478e795837f071a3be476081c900a6478c34a86931e163ccc8f3c02f22de43ae875808aa3c746a479b51cd810646762638707a3b21b9a041cf1b00ae3cbc8e58ef9239a3b9c8ce866d0cc21adc35c8f310dda478c041893b0e0e46b60e28f2a927706948ee47079e5e1adc79886ed0d723cd433786b5044e112c1ac878911ba238c4b58923127624d446888850cbe093c15a82bd1cba479c785846109fe384c8d6812f077e0bfc17b874b05161c1a8f3c7711e66133437391ad21521db41a090b8a3c73cd435a822700ae112c8df8f2b2326237446d896b12d224d4420865f01161dc40158f331d1a47561a3878ea37f015c8d091d2a33b3cbc8ea8f2b038a015c8f191cd1dce1ad48f2822700ae112c8ce808b00563a348df847d11ba238c4b58923126a25043b787b10e5a00bc37086951e151cb63fa874b0ec63cc4376872ca33b112c421884912d622fc49a88e50ede467423e51e5838a0d6402b91cf1d820e048f1cf352326236c4b48841011600bc785869523bf1b848ecc76d1e6d473e02b844b0b0611f446d88e112d224fc4208869239d47568ea81a523b247768c283cca3b347540d291a1239a3b9c02b91d923ba199c33486630d2a1a4c78591e11e6a3ccc3b88ee70d6a089c2258f2f08c2118c27f856d1c263a348f1865f23be24d28f1cf2f19e21bb479887631e6e010416b8445079e0c2c19f839907ea04f40578024a3c323448efc96b23b5477679786e10ec63cc437691cd1dce47548ec8f350d6a089c02b844b23b625ac49a865f0ee246b4799834703723a328edc8dd0f1147661c091d7835e3b028ead1a1239a3b9c02b91d3a332022a3b7c6650ede1b848cdc65f0ec6466a8e8cf350ec63cc437687930cbd473602b844b045a1af4853825b1d820d641bf8f3522ae161c46d88e112d224fc4208869239a3cac0db91cf8116000c0c251cd80ae46840d7808aa3973c6c02b844b04ca3b9c11686bd04b23d9416882b51e623974356847b11b6237c4b489571082216408080010386022a8e4c6910dc1471e34891bca38b1f0c79a51c389861b7a8e0c37f04b546fe2bd85831d8242560e69094a33f11448cf51bd8dc246ee3b38f36a3733cd43dd914d1e6546de34a86e4a35f1124017846322de15a48d78f33068e3a328dac7630dcd46ce14383f4a1d743ac46851b1805e45ba8d7c02f22de3ccc34987b6a35b1dbc3b88f330d261e3a8d5c57b0f5d467e024919ea3531af43b686e0a34f1af485351a590023cda8d1c22d04b54686013802f1e16114434a919f899a11c28cec57b0f69466e3768f30a333212445f88e50f11464e22586b10b0211f27b2c2d3214121fe08b887f1eca12448c98da700d63c6c2508f2b22be46628c9c11f094a39740388f1a9ecb21fc08b804f2326369c035806700d23c6c7608ee71eca112c1338ef92302028c2678f2b0366160c23e818311c204e449f8e8d10d2061c1ac915d0795466679987c71df2465e0ee80a2a32b0d641e6487f90fe369c8c9c11f1cba01bc1348ee6a3230aa414e83f4a31f4234799518da0de23728c5c2bd1e6121fe7858117009e33c403580691e363d947738497044e21fc01a80331d1a384c1338ef903ae461c79987b91e6a3cdc22283cf079a0cfc19a835906f60fd414e82f7056a437e12790df110d462645f88e4a30f002c00b917d868e05c243fcf0b00d63c6c24b80691dce019c7608f6508923cbc02782671df245f4709918110fe3cd41b387b922ae161c7998f3711c2111449f83cf10d20d1c0c481391d1921fe027806b1e3601a47b280671d82)) (q (ReplayFast.packedGroup 6 0x1a1a8e3c027007e45bc78551758076026a573ce8d1df23ccc1a9832515cd001e78d807d1b4e3cb48b98007034a45d476091a71dce471c26984d11e563c2c8e5809b007606f474651cb8d6a018c0d2844b012a06f4746813d0d6211f446e896b11a204cc709803322de45f479951c7a2ea3b040d291a71dce1b9c05188818d6a46bc4405175a2ea134c0d98f2aa2eb069404f803b065f069c74640079e5a01f46d391731e36001c26984d11e563c2c197813b03a2026c01d8e8d0ad2293a358c57b0b0245d40cf413b9e5601f46d38f1b08963b0403085830276089c35a847d11ba25ac468882d10c21ac404d8027007600e47468e13027215a40048157017a117a358c061230104ee78d8f2b1d82160c0308f2d00fa369c2258ee7027608b435e825b03ae0d641bf8e8d1e6a04e48b2432f9e5a01f46d38f1b22e6001c2688f0b09a63cac0998e1300660cbc8d38ee70d6a04c48d78f310d6e1d8c37086931e661ac48b74ae98d261d8486c432f9e5a01f46d38f1b22e6001c2688f0b0266384c01980950132134c795844b1d8201842c1813b0d6a11f446e88e112d624fc468886110d245bc79982751d1a0d1c1e58359030a04dc0b84275806604e42b481f302ad04ee78d8f2b1d82160c0308f2d00fa0e6c2258ee7045a1af412d835906fe3cd42d4915711c209d43dd893f11163ccc434894d030a229409d8139065e3a341a38ae8a313001407e47718d6a089c1ac8381049e3cd4443918923251ac672e805d23c1001e003809d014200fc01d81dd1e163a3479585691545001e0038ec103a2027c01f803b0072471a003c0071dce1ad403186b11c261dc404f803f0076471e7858afd9d1a466c57e8f2aa3373a347098cf103e62b0410086210bc51dc622581dd03ae024c7958e8d0b0604e401881f308fa23744b5886102ae15ac2b48f331e161a4c238c45108e11ac601c9181013d001e373844b045a1af4853825b0dca4534760835906fe19fc3488f3300c23cd479787710d62161c8ab88dd11c225ac49f893510d20614003919aa35f018c09981311c26397405382bd235b1a348d5c101230b452446f51739df21c1c830c4d320a33cac3e487c31e6e3ccc79a904b8eda292e34989438d721b824a0c6070c06168a49bc8d112d6018c8ed46878f7a3cd2154c0350ad204e42318185119e020e4b4886480fb3cb404182a900fa1aec8db8f0b0d12471c79742a9855246b40d2807d0cfe070c77c8125035e06e47098ec11d1a04f4020919f02e23c2c1a391e68cbb0cfc1e746598b3e0e040ce42a99e36015c03e811700f633c48e58ee704ca3be408f81251cba384c05689370cb23cd48d589431d8219bc3388f370eda111437382ff06020aa426b46599e563c6c02b867f0cba195c32c86b923c61b84797874b0eda1d8c3438f311e661dd44a08ec107021ec43da863922e6203a49bc2651df23c6c02b8cf1126e3cd48d58ec103aa250c8ee9117085a0dcc165919107ea10fc1e78301081e1b6c52549438cfe477a49bc67f126d25062c1847d11c6248c88b872f92820ad439749378d72478c3728f2f099a1a2478546b389ce14da32dce5d0232384a03ed1ed0102045c8e58ee7044e099477c865b0d7646dc785807d1e6a1acc8ce811f1cba24dc8c291d0926f3cac79a82d91e62477c22486930d223ccc797877122de1bb483048818ec63cc216ad07508c501f632d91b71e16472c77382651df201f403d91e321463cbc79591af11ae248c49b888505aa4712357c37506f6464216ad185214646dc78584490d76089c08b8881056a0b5416c8f310d5e1dbc1278359078e0f343da89430b42412a440c11723a1196e8e58ee704ca3be403e811700f633c478d811f1cba02b432d8f3523563b044408f370eda111437391f106020bfc26b866f0ce20aa6154829d05aa011482851d1a3b20bfa440cf1b1e6a46ac76081d523ba3c6c79a91ab1d821ad4225822719e20d641b983792322445c15a82cb049e0fd44408887087e25ac45f8301126a23943b4847d23a23cba8d5c6b50896089c1b3915711c6248c442872d849e0ad488b465b9e36099477c807b0d72478c79791ab1e561cb48f8876d0ec6196c17591168cb7099477c83810d72445c16a865b128547c637086e70d2a135a4a1ccf1232247d2396c6b90d6a112c1138ec11286160c23e88dd11c625ac491893511a225043b791af0f623c2c39686950dc146ae8f18f2f0d72099477c8cf1128646ac21f84450872445c16c82cb23e546ae1328ef919e246ac1e3911705aa47c48fad1d9060147ce1fa865b8efa1ec432d87b4a3e31ae4173903f0dce1df42ea87b4928733c41ac837506f646444a1843f07ea0b2c88b49438d721ad42258227128546ae1328ef9079a0d641e7830b0d6a112c1138cf10d72478c1bd8f2f2322250e17b8301056a093c440888712d622fc49a88e512861dbc23e872d235547be18c833f06823a34799856d027205628f6c1251c25451635d8453098e45128f5c2d12141479633786710049472e85082d1238b047c72e51c3803a003c07751bb8d2a470a851c4530d72131c85151139e622566356868c8cb718e440740839e5a020c33f865b0d7646dc8dd86e08cb7472c79a91c51dce099477c80550cfe195c03d8f1b0cb6471c3b4866f0dce444c1328ef90cb61da437384cd1e16) (q (ReplayFast.packedGroup 6 0x1942376c00503011abe12c8687821e028a09dc4910dc901f64b888b307bd013e434893f108d001e7968007009e01c472e806b1b4e01d476086bb233a3cac8ef811f00f9028635d91ba809f001c0278f2d1e36112c050813b00ce01a47608ee70d6a46043438f2b0b0611f4470893f10d206cc0c3835923b91a1e26983570dce045c4404159827206b42b4803502b107ee8708f0a82773cb400380a11b4e04ec7738f1b0d0e07ec357806d009e002c00b81b91d1a1bb48ee472f8cd61b82376c35906f20dcc37683bf02e11bb635a822721be397467882b5057a3cc43b182ff05f2464409a46af83f601b472e868702763b9c6d380a1009e1abc08f86ed11b625a44208f2b1b4e3c6c045802f1e161a5479b84450eda0f3486c918b0ee11bb67958f1b2326256479a8f310d721d8c8f846af9e3646848cc82f7823e022a0fdcda71d8206bc09d8ec11e363b9c35a82270142112c02781fb1e56160c23e88e3124622143978f1b0d6a3cac3b78da683f704ec7608f1b1dce1ad411380a10896013c828811703f63cd48ab836711c6248c4428ae683f7369c82881251c26045c09d80791d821a1c78d8ee70d6a0284225804f0016005c67881fb0af6165c2c8847d11c6248c442917f1d1a05b40b881fd066a183417b83cd08724644273911485ef089c1ac86af077e093c15a82f683f71ae46d391a10d0e3c6c09d8ee70d6a089c050844b0032002c00a8cf10dda07ec830837b06ea1abc1fa811305ee0bec14484450ed219cc85b87aea0c3006400a83cb079a1ed419a84390ce646441fa82cb05111bb66788e8d0dda1abc89591150c4a080c21f840f079d41466d391a102763c6c773804f23a524ce3ba87ae8d0f069478d8da70142013c343806d03aa06440c781cd1cba3cac746811f0056022c42488bf11ca464c4ac8f351e6246943d946879e3604ec77386b5044e369c050844b009e002c76080790d0e3cac2c1847d11c6248c44289330e5f045c3978f3506ce2b9e1278f37056a11143b682fe9267369c78d86b51e5606943b7d1cf06ce3cd4397c6b923b247c2343cec1034a112c8d081db1d1a04e48cc808b024a384c3438f350b0e455c1b391628d0f045c0ed8e8d0272069435a822708961a1c376857b03051bb635c908d0f6a3ccc33286e50dc213343b48f0b1e5e15b4345876f1266118a343ccf10d5e44ac88a862505bb105c101413b9b4e0284027801900e601bc09d80731d821bb4795806f1cba028435e8f1b009e006408f8583036e33c4343856700023a3439783cb079a095c19a833f08520ad41fa82dd1e6224f68d589588e5f0d641bf90cb1e691bb60398ec1035e02848d0806f1cba01cc76086bd1e36013c00c811f0d0f112c678808b109222fc472915712b23cd4798837f07960f3412b840508520b741fa8335061e3a343da857b0acd04ee72e8ec10d7a369c78d813b23e2047c7608da71cba04ec79581a50dd9159e015821d8e5e022a09dc1a50d7a468408f808b10921cbc45f857b0b0e239479a895906fe3cc43da87b304ae199439d86e0814345cc78d8da70142159c77c821d00e604ea10ecef904ca3b9c77c8ec1036a4684225804f0016005c0378e5d023e022c42488450d0e22fc4ab88e510f2455c4ac816d1e6a3cc40f8821d043e10d431e8f370ec643da358c6910de21d6c38f46878d7a112c0278843109225ac45f88d111ca455c79a86b1099a3c2c397857b0d0d195e32b868c8e5f212445f88e508f3112c23c46b18d7a453457340a1814201cc7738ef904ca369a050cda701421ac2384c58706be4592358c6b103c91bb63a5807d0b061af422591cd0ec63cbc79886ad0dda473c23e835911c6095c491872e8d63013c77c8da71d820994773806f1cba1af40d280192342022c420896910aa2194358806f1cba013c1ac916b03011ac612b82b502091a1e74686871e661a2c2b684628d0f1a4c3ba878f0f6a0c2c208834c81433be4050813b84ca3b9a050c06f238901f634a86931e16456c79940079e5a01f46d38007022e028435d84cb0d0e4534051809d1e6606940e881dd03ae00fc01c8ec11e563a347858e13238e02ee83a82748143001c08b807d1b4e3cb478d844b01761c241ab80a101363cac268800f004e00ec01c8f0b1d1a384c2b4813b234e1ac477380630d6a11f446e896b11a2471c22f8f33127713fc49d8f2e827701f46d38f2d000e02ec08b8709013600ec74680a109a23c2c1ab8f2b1d8206b409d47099e5a01f46d380070176045c0d281d103ba24f404e84d10e1124f603e8da71e5a001c05d81d103ba069408b803f0e1304ec78540bb822e3be405d90610141159e8288ef881773be478d90611df202ec76081d320a102ee08b809d00763a3409c80391c2600fc785802700c2112c373874b023639743b4876323d63cbc7988ee709fe1a24376822708c2235c467892312d224f4414870901760022003c07d1b4e3cb42b3800695fb08b48364883910604022b3c6bb08a6132c2478567228a16848dc8f2a8acf1aec22984cb091e15ec7608687229a46dc3728f0b0cfe159c04f803b00723a348ce8f2b035a2bf22b3cf0b08923ccc0d281dd03ae3cac7468567027200d45518463119e23544b4893f10ca218c8a782751cba04b470946879df21aec26586e50d263ccc34387c91e551a1e7998ef92146) (ReplayFast.packedGroup 6 0x118c1c0859f11aa0f2c0cf893f063204dc83b447b9d1a013c79590811e1600d400386a7089611ec23e88dd12d6013c8408f0b000e1a1422588d108c213c40ee8cf10dd60de41b9865b1276384a375c04f03ba477223dc04f1e5607742bd847b06b21e6c1e68f350eea460c2ee447b8af6013c79590811e1600d40ee80070d4e112c578838106f20dcc79a87931e6e1bac4b588dd08f51bae0038685009e33c449a88d122e2118437584f10cb6384c27f8f2f0d321dac3f44af1809e019c00383cd033e1b540078af105ea026a840c03f099e45526d3c6f12035236e19f8007009e01a48728f3523be013c19f80691e36001c0ee88db0922125c04f803f1e15236e027833f00d2439479a8e8d000e3c6c353887f1d8204e42c3818290ff001c027806921ca3cd43dc8f3303ba08b4678837d04aa096c1e583cd0d86101419b842905b70fd416d8534867f0cfc8e747098f963caa19fcef9000e3c6c027833f092e3c2c8af9172867f3be4003833f04ce3b9a19fc04f067e3b0400380671df216648b1465b826646440d04599845a0e34841433f9df23a3478d804f02720cfc79a835f1dce01a419a435f84ce001a19acf1b0d8e0cd219fc44b0e110cd6116825b04b20d6443f88e1127e21a40c042f786be459a05ac6070b59013e0038da704e23be4027805722d63c6a040c6370b4d013e6d3800704e23be41348ee7010201dc8728f3523be369c00382711df209a4773808122ca3b040d780071b4e09a4773808100ee1b241388ef919e2468421f804f067e076c1e7404f800e369c1348ee7045a020403b86c904b20b4472e82d3056a09c477c906d06e20d648b28ec108a633c47468139009e12442588087091e3c2c2bd85950b1e061429b814710d213bc49f802510b6011408080a71c25013e6d3800704e23be41348ee701024594760822d00ee1b2412c82d11cba41b41ac81390056047c0c0804f011502066d380811e56071404080071e361a9c2258da7094a0bdc2bd847d11be255c42c88db12d2210446e896b11a209a477382711df202d4039806f066a16a472e808b23c200042b3c2b5020102d60038da704d23b9c11682711df243942d4837d214d02062b38e8d000e369c1348ee704e23be40ed80811d820df403990808103369c0d780071e361a9c2258da7094a0bdc2bd847d11c224fc43488db12d2210446e896b11a209a4773808100de0cd472e808b0006453a040c0071e361a9c2258da7094a0bdc2bd847d11c224fc43488df12ae21641348ee7045a02d40008003010206141ac8255056a0b440808e5c816b369c0038f1b0d4e112c25282f70af611f446d8969108209a4773808b022e471411682d104b21b0c05a4335800e369c13483351dcd159e6d3802b000e09a4773822d04e23be42b38ec106fa01cc12a82d11cba06e478d80070d4e112c6d384a505ee15ec8ec847c866b002c03785990cb50bde0038da71e3612941348ee7045a09c477c833506fa01cc84a82551d1a0b4443f802b1cba236c4b4884122b6069417b515b800e369c1348ee704e23be44cbc37d03390cd60038da71e361294353844b04d23b9c760899700de397419a8f2b036e160c23e88db12d2047c42081830006022a19acda71d8206bc0038ec10ace3a346d382711df2265c0ed91871e66005c1348ee719e2476c84b8335067e0b3c8ad91e1845a0dfc3638256a3b7369c00382711df23b042b38e8d03b609a4773899700de397478d84a50d9a3c2c26c802f15fe476c2c38f34932f3b040038da704d23b9c1388ef921ca3cd44cb91df8f7e3caa4cbcda7035e265a8d5c4e70a614686116825b04b20dc416749979b4e001c1388ef90ace3a340ed8f1b089612941348ee721ca3cd48ab88e1127e21a42c3822d0d9a33c44cb8aff09b201248d0825904aa19841ac8473030a04dc012816d2263189489851a1800e369c13491a11dcd159e0038da71e3609a4773802b035246ac0378e5d0ace476c79a4567800e369c1348ee700de397400581a9094a112c8ab858711ba159c4b5811911a2166470951db800e369c25282691dce08b41388ef906fe1b1c12b887f23b3236c4b4884105ed46ae6d381a90272001c78d84a5089609a4773822d04e23be48728f3522ae161c470893f10d206141ac91ab04b5439611690e4a3a716742ef51d1924e24164b68904a2d311243429168a317112c8c551cfa2fe3caa0a2d0c70c1a05142b251cba2f21eba8d0c2d12341471e2b691c18892118a3cfc6f50f3d46e620883f4a14f429c8d5c2550d860b4429a51a5888a0f328d0c2d30a6945de40087ae90ff0b4c8894599822e369c00380150b3245dc43f518f800e1f1c8c7519f800e4676353868ca3334664003517fa2fe001a8b2c22d22c946663df8f34a3270444012518b8b0611f28bfc7cb1df145ce3e38f32a2d701548b5822d1dcd244e2c485f71226258448e516b80aa014c7738ec122cb0df483651638f823cd28adc7b91e6945163ba869f23a9439636391c090ab439442a50f78e8e42aa86fc1db0bbd432e09c81ad030922060eb8880a16f01d48a250a38a561832830c45300ea168424750518ec61b8a29cc4e70c1914d629a86030a713cb6080870792d2215232cc1d50cb1001e00384910e0e3cb2573c1d9110300ec04f48478d2a467a05ac63701691dc640c876f8c6a)))) (q (q (ReplayFast.packedGroup 6 0x17c74680ab06820d7c79540a98262026a02fc05f0006013c10284c51e16112424883411e560e6c003822719e633bc09c8569029600d446788d512d224fc414886510c600240ac815701763974054818108020d841b283df116625c444f87c5065507d609881148177017c001804f06823cac055806b009e04c405d809a8157001c02f8003009e08142628f0b089212441a08f2b00d61aa41138cf319de075c04c8e8d027215a40a5803511ae233c46a892312d224fc442882910ca218c004827502ae384c0fb81f501563974240825b00be089c396425b86823cac02f800306b20d9c79a86c5000e42343e28f328157017c8a780ab015206042bf857d06c20d942fb83df1176247a102c3411e56013c10281d71d1a02ec02f800300d6096c23d809c8177013c01f803908823c2c05d8e1284b704e402f800304b6013c035914f10ce21a44b5893f11a2216c1b98441809e001c013803f1e1612b48b44373813a045c0998860840b0d04795804f00be000c0358227009e001c04f80a3007e04c47858e5d095a08121a0c04f00be000c03584c906820cbe0278881065d0d06027805f000613241a08e5d0262465a1a0c04f00be000c05e8f3506ce089c02781dd0006132403591971102027c0998e8d004e00fc70981391e1611240c0914b105e219a19ac0071df20cd4384425b88a6096c02743359d823b9c77c800700be000c02782db817a458a12dc57b0b0a0e5c79a42058892013c0038027007600e47468e13027245a48a590d7119d052e01a9168817b1324229859b072d000e02780071e3602f400184a1092e3cac8408f0a800702f400181a5000e21fc77c814b1e561efc79a8f3703f70e048d2414b90fe3be405e8003034a001c78d86a70896013c67881fb066a3a348408f0b006a196479a87b904b63cdc7998ee7088a0f341e7837906e60d041fa814b022e04cc09891af1c26397479881f3014e1d9416682f90fba0a2c79780c70f26214c41b8460829721fc77c80070006069405e86591e6a1ee4799804f1e6e11141e78341079a0dcc1bc825b1dce089c19a8e8d21023c2c01a81fb00ce3c6c2258cf101362b9c10280390eca39747098f3112b2029c46e896b0295096e05e887f1df2013c00387b91e663cdc0338003034a33c4116837d079a0f2c12a825b0876110419b86c305b521fe1de80028cbb001c3e589351e5502f60018ec1017a0cba102c003034a001c78d86a7089633c41fa90530f3e3cbc3c9917a817b000c0d28f1b009e001c678803b06be3cac05e8491092e3c2c228915f1e6611b42f187c70c3a3be479b9197110219740998017040a05b21afc0070f96457477c838b1e6d02f6027803b000606940038f1b0d4e33c405e8ee706be3be443f8f351e6e111432e83cd079e0c2c1bd83f511b6045c8d78f310d7e1d9440086f9059a1d2246dc04f19e2026c573806510b31d9429a40bd809e00ec00181a500d202f446f809b12ae045c099813110b2236a05ecf1b127602f477c482d8bf2118e2fe8532829700d4468882d08c6052c0044af1879e2b9e17f903f0601265e216904090e721cc1ef88bb925e22ea32ec4410cb902f602788e31e6a000c0d280071e361a9c225847d22ae15ec4cb8ec080073c6c02780070d9a02f40018f2b09421f2c3df87c51df23cd47998f3703ae238c8a28ee709aa1b5457380a2800702f478d804f000e33c40ec80030922125c785845122be42c479985df0bc618743dc86311e6a164429c48e380d24392001c0bd009e076401d80071e361a9c0018ee7044e0d7c77c8f37088a0f341ac86d515ce026c0328e5d233e238c4918885049e0ad415e82ff0eca3cc2573c0070d4e013c08b91af1e621d9456e4887917e221a43fc0070f723cdc7998347071711141e74335809e076401d800700ce04f48be8f330f723cd41c0859f2129000e02780bd03b200ec78d800700d221fc76080031df243945738f35099e1ee47858f33068e0f2c0b88359026e459a001c87f1d82013c034822d017a07ec0ec80071e36112c3e387c11e663cd479b915f0d8e3c2c49d88dd12d623443ee8f2f066a096c001838b070a1e4c230493b800e1f0479a87c71e661dd479b86a7089611f42bd86eb222521fe003887f1df224d63e08f350d8e167c1c6918e91b73974430ce130d07029c07f465b89d6148219fc37107e90b5646f895710b203fa0fdc04f000e19fc34281fa817b001c78d86a7009e3a3419f80bd09421efc79a8f3705aa46940e891811d810b5600384a10d4e112c1ac83811d82160c865915908f9067e0f980c8817b001c36c80bc82ab139c29040bd867e3cac46d8ee71d1a001c78d844b033e3b0405e8f330f723cd479b8f33009e07747468445079a0f3c1ba835502aa3c2c26780a30266466a0aac0070d0600d42b682d523dd02f602781dd000e1b5405e8359049a0f3456582eb15b902f6027915f1e1604e40ee800722ce3cd4567837506f6089c003804f22be3c2c09c91671e6a00d434281dd0d4e112c05e868d11ba25ac46884610f6e1e4c34c8f2e817b001c09c80350d0a1a9c225804f19e20c6434688dd12d62344416886108c200240aa84f1017a196a3c9c04f19e213c427f865b8cb6384a375c6bf22ed11ee0988e5c833f013c79581dd1d1a112c003806721023c2c342803508f63ccc3dc856d1e6a) (q (ReplayFast.packedGroup 6 0x118c6235041872e1efc7345021a042382281fce090b06385281bce1103e63a2a810c1f31cf53d063418e149e632cbc7984f339d763bdc7998efa9e6f3ae47728f331dd13cd648582671d8a3c7c799c6430b06311a798c03f105a11c42368f2f8d360552795c6431e393c861d48b9c965f00fc4b4c06b165d25364a689689e371db43734f0b80d623b277cc69508e13b9e46b85349d8313ac05b4e8d99da183272ec42d20b12a9e1d483b31711297e27d90d492e301747058ee319e2029c07f8857229241bc46f86578cae43521aecaa71cba019c4b888ed06ba00ec01c8a5f00053976033897111da0d7401f800f000624640e9819a9c27396c2498e5892e325c4553c06706ba2a96007819a95470b6c07f497192e2000c1ae800f007e00e4709803b14bf074c049892d154a20b42318201154e297c55185b11c2a07cc747497186ba003c033819b00ce25b4478800306ba003c01f80391c26074c0498cf3124224b44b84e1380ce248c4ac88f1033633ce0e881d31217242c77d4cf19c1613ec7714cef9dea13ec706495992b23c7c2548f08927f385c2548e0e924712cc2538f0e86bb0d740338003127e23b404e809f22aa045c0e884631df63bdc321849b188e1604782847b12463b82573cae70cb13116431855692db1b04247493f927e25b2620ce610952396260aceeb09523b8a597c48f0cc211c2573d0e90aad25c63218aa692db25b4231800311ea20b41ae8067013a027c09981d10396383477d8e87040207cc3218b4292db0d74033844112d6074404f496b9df625a678287bf1df9258627d90ce92b312742498f0e92af13c427d84fd1e123c844a9c69b08dd25363e187cb1e9524fe0e985de9277180430385329273033c01249358c42103c87f492f8c420802496c123025237f247ac8f51e3a127479c49238cb2237c43185570e961b9a490d0c90c6607da1aec06706ba247e478891d8a6a246e16988838d8609621aec067013a04cc04f81cb22aa0e6c001835d0a6a118c41682011106235c34a86910d26148c1a989191236190c7478e151e7e07cc1928b2e92372d0c6208c15188a054c70184fb1d11246648c8f1d09263c3248cc4a709363c22441c88312173ba41338f389107190c47a8b431106099c74881f31c2d220e74281f31c150d7608b8475091e23b435286c106ba1f2c1338ee886bb39847758e1706ba3d1c02d80a7057a220c12745e18c7a178247fc63322650026839800891ef1a4436f48f58966126c78f48f18d92123a476c6bb091d0d767758f1f06ba11047a54463a19218cc23147e98f823d02154c6990fd108de0d682a8828b411c0a2418380c2060a112c225046d23ae0f5903691d31afc8e54275837a09d20abc03902ad02a603280a891b7076c8be48d78d6e4142468c69123992336228916c85af1d9416b450ba17e142a45fc62f218522ee34a90da9173189482a41f983d207e222fc44908bd11962248464849f089c127447d889611f23fcc7d70ff11ffe3eb87fe8ff71f5c3fd47f78fae1fda23fc44b08fd1ff63eb87fc829712b40a548b1919a22c243ac8cd10e922de497892c916b24bc48548b3925e23da455c92f11d91e4e45f879290bb22fc42e4853917e214a424c8bf1091228e4a688f4911725344754889929a222a442c96111d121fe4b088a290f72584444483392da20ca417c96d105d21e64b688f08ddf25c4377483592e220d2434c9711155219649f887a90c7255c47f486192ae21e2426c96b10991e7e4b4879e8ee7254c3b946ef92721bba2fbc9210bed20de48e85f6906b24642fb4833923617da1efc8b707bd20c645c83de905f22d41ef400990660022414c83100111e7e41480088f2720d4004478980ba2562396c1db230d1c2603a914686af07741ab439788a60e5a357c4a323ad197622b90ee8cb3018c3c4459988a242c22bfc451215115f60f59020828f07b40a34289845e0a2212cc22d04b1095e116825683ff07ac0ff420183d60802103c1eb040d09261158248848f08ac12342438456090a122c22b04890956116825488db1144236447388a211ca247c453091d0c5e11883168acb115c2b2424184560902237c45108dd11ee039859888c318ec87b44418d8a41821b9c073234d0d96117879e86c301bc8f5435f885e4312197c07720f5017e228908e809f188c827400780ba018c72a4003809e001c78d800300ba397409880071e36000c0318ee7009e017c033832f00ba397404d800d06830b4408a4335804a19bc12c432f800e3c6c00180631dce017c02781d10cba3be216dc707119d055e099809a800f013c02f8157000e3cac0e991d284b707448594157809e1324795800780be001c3e587bf0f8a3be479a8f330b424272055c33b07e9017e02f8ef9009e3b04003815700c202ac78d420580d208b4168825883ef17f429b41578006013c02f8ef9000e02ae05582db1e5502ae8bf805f809e017c0348ec102ae3cac0fb80030156132419741f7809e055c79581dd00be01a41168ec100c2016478d8e5d0d92132435740ab809e055c79581dd00be01a41168ec10006114c364906d099209641ac8881013e028c24782b50d0e3a3401c81170af6397409c8e13030a029c43480ab0201055e027805f11c6466205dc869015724fc42d405f9d823b9c19a83411e5606cc7608ee7066a) (ReplayFast.packedGroup 6 0x1f2c3df8ef71e4e3ca40e881faa10719648748552a0f7160c53e50778ec64362836c56908bd1a26091906d00163d0407f80010d1141b60ab809b1c2a00ec0cf8e8e8d133d0c3b6868909f21fa479d80a5055a040479fc2b505f51a2686a86890d163cec3ee8f3e833f00d409180a709f6067a82cc6b9239124060338900a0a341440ab485d9e562172828c0671d7e413e0d98a4290bb384427d805b10b940de70880331d1640dc2b480c920f2117a42ece11014e047442e491f923e37f2820c42f07e940fe156875f05f54086222876505fd3d9622283009547029c551835c8f272a94708413780ce07440ab8e15014e066c89081370f263a3a79ac06702ae385c053819b224204dc748879380621e4a798c5af1d7e06cc2318ada99e3055c705811d0c863b8c7058cf120b13be670b80a709f6190c42ec0ff10ba154a59fc35d09f62bfe46988630c86154a425c84b1c2d2a9622480a706ba00cc57f88ce92032a9404d48538aa603244298900909713ec01980a7023a112459f8aff0ad2212c74880c9007607c407c4b3f8892029c27d8aff167d384e08b81330c86311e7068cef20b12cfe467845e95ff1e7c09b819a95f7133c7844a519e4a3ca417b853492c317342dc8a5092af3af478b909d1e29247e49b835c9103187428d47e989e213e407982ad1e7517868c6835c82f305e4034891e86bb00cc4b042f78eea1baa0c4c68b238105e60bc8f0b188d05e60bc8e551cc20d7472987e905ee000c0c48e5b0146045c1338e570cb2237c43185e1034e06cc72890df1cbd178657f85831cbe17841cbc6d50aad062603583971cd21f0472b81571102027c6fe8e51007e39640d381f309f62b0459f8afa82f30bdc0518133022e05e43f480031df201644ab81891dd6384c705418980060d7417b87e902f2028c08b8ef90266255c02c865911be23848a4913f01fe041400280a7049a06242ef903e92af016470880a715a603fc0d381b30e0e3a2c78e88fb0076255c2f085529df30bdc0518133022e05e43f4835d1d7e3ae47048ee780ba1964491c0a705a905e63f482f706ba000c03580a3013e045c013803f007200ec491805915a62ef44e681791052029c0d38e0292473b1475e8e092042029c27d89229d8f08645df4e8987c20e6260ac03f0d2a11ba3f4c2f70bbe1fa24acc1b114852466301865091eb1aa435a8f1e90af1ae437247e985ee000c3f488f512321a5442b485d90ba240242bc0031dce23d23f4c919007e01ac04f42f785ee04cc3f48959182a0bdc01c88571caa077472b82671cc2311e8da85349883102410147e9982a256472d835d1ca6397c2c187e9188d25663f482f7026625640014c1585ee04cc035896b807202724acc12314ed216e3cb8f048fd3000c3f4835d05ee24640ee885b12b214d441685d90dce18cc3b0865092d31d8436f485b80d60e5c47688f1072a310479a8c1510b612a477e812306b604cc539485780d202723f4c8570fd20bdc01c846d226618cc2ec493f8622051a42bc7e905ee00e40018ef911e91fa617b803912d10bde0d2835d00063cc43f481d903ba24b442b893f05ee37f472c8e5109f607cc4b54b3f8c4a08024b5c82d0402421c59f42f786ba3cc43f481d903ba000c49681a510ae24fc17b8e89000607644b585351eca13e470c869111ad3a26001835d1e621fa40ec81a503ba215c496893f208225ae496896b00b2383c7448f09014e04e4018844b10510bde001835d1e621fa40ec892d034a077442b893f12d60164763904f1c2e38447018e0d0d4e04e434682f704ce237c4708e1f1c16452489f8069020a060415a835904b9413e0018f310fd224b41ae81a503b2077442b893f12d63b1c820c4fb1ec9248e49189609ecb20b48438bb89d8f01647078f0f1e12384e05389c98d4e0b54346496b9c123afc75e9021014e00cc27d805d0192212c42790d311a6195a49fc06b072e23b4478893f1cae39841338e54927f0e544b5805910b62ef45ce817d127e3b1c70b493f8892029c019882981fe2724414485b9eca3b8a42bc92d10ae31047858e1290af24fc8208059209e124c7078e89014e00c40f980ff10ae216c4268865019214f410f504f80b23c247089037006613ec05380c910961c1c07f50419d7e124c75e493f80d623b4478893f182a029c113805b1e6a3d9422484a900663a4409c80ff105345244144f659e1e099c77a4f359d8a12a475e47e99e620d7400189190fd237f472c8e531cbe3cd472d80610b063cdc73080031232413a79bc0330d4e25848c6847c9e6b01ac47690411cc130fe2b48c3e9e67180c32647e9800624b43f48f0b1e6224641ae853508c629dc0468f651e6e016c8288f1d1e82461432c482b80662584353882a9cf701a448d47e99cf6075c001892d0fd23cc448c835d0a6a118c53b8f33011a246c79a8f369cf73cc43f48003125a24641ae84631cf5418627d9059806625842a9905590c6234a3f4c0031e6224641ae806b072e25b43f44ec79c1a1f0470f496b9d8a3aec3e08ec68fd3000c49689211cf6075c4b590510fd23ce273dce7b00b241447868f3905b738547a0803305b62582828c643177d39ee7048ec31d8a39ec8108ebd014e052c01884fb124741e40644919923201ac47689231e1a12a479c504f9cbe0d747298f0b1cb6160c623c0030c86))) (q (ReplayFast.packedGroup 6 0x395c3df8e6903f639aa07fc6b50922069404b81d103ae394c728858308fa237c4708863227e245c86585cf06b20d9c2b4856b1cd2396473384d10d3e423473084730d7e13c4732874f0aa102963e587c90f8639847338e69209639aa002c0030c8616bc0bc8453099601ac2628e610f961efc3e28e571cd2399c73586c50eea0bdc84687af12420e041ba863b1ca614dc0d9860709de2b6c72c809703ae39440a3856914660092000c00302f2001426580011dca13447718491024602940998e0b006625c2052c0a5000605e400284d300023ba4321812309963b94480884b0b063ae2052c00302f2001426980011dd2190c09184cb1dca026442585830b023ae477881d10d723b843e48eef213e3bca047c5b90b862aca000c05b02f2001426884d30922000c047865911ba237c837884d229200040528f0d02461a240998f40814b00040bc84910006023c00284d1014a04cc32181170cb2239444388df10c6452435a805b2106155c278874b01fe0b6c27d84f91c321a4486c86e11c3619ac15e871f049e0bbc8ca42db80b6383c05384fd02023c4415e869121b23c4a07fc39719de13ec27c82da814b1e4c0bc400182f21244001808f0cb2237c8a488dd20de016c00284d109a6026404b882b1e1a048c7a0810501fe0af405280011e7a1fa43b190d90cfe4352425c463156920ae0bc80990f27000c00284cb09a6048c001864303010e5e77a81230c861f243e185571e2a3c5c3a58a4a85b738643e186911286387a047c179000a134426584d30922000c78e8f091e56048c16d8397011e04cc70880a709f640dc8908f30872f048c78e905110b90b6e0bc84cb09a6000c0918f2b013206062318a7e826f237c43185510c7a1772002c1790922000c425813705b6017400281811dd63ba435384cf02461a3477188dd11be2a8c83791491c1603fc0998001219e13c427c81a1055a3bb20c0c05d000605e4248865911be45240c084cf072e3c3c0918105209e0ad415e81331e8e40fc7a285dd09f218f484143978006048c0bc84910006196446f88630bba18f41cb437b89f2433a0c0c0031e72099c0918f411df604cc08282b5057a3cf48108f42800b017424881a5000a3bac7748eb90d4e07640ee868d1d0a3b844708139227e0ea40c04005834a0174248865911be23848a4913f000a07640ee837b1d8a3a4477e813906b606021bdc1230f26099c743810502720dea3c9c2671d7500160d28ec3024603fc082800506f709340c042db826e212c0bc800311ea253402d879305b6132478f8ebf0006048c6768aa31c2200e4099815712b2290c00b8ef7034e3a2c46d8f250f723c9c7948445079a0dec1ba885915e10b6e79c8f1d024601ac0ab82da8f2705e43c984c903ba3c7c1338ef68f2705e404c884b11ea12440018f390246242c0eb8f430d073a3c01a86d515021dac79d84f9219e089e82a8554826f212c0bc84910006019c6798157125a1e4c02e8137044e3bac4158e0a844f05e402e80030896019c0ab892d0922089c32c88dd11be239483791491e6a1a1455280ff0002433c8e084f91c324484701856d1c421f7470e4137826e3ba42678ee2826f0174225806702ae1244113865911be23948a48137099e1a0c7074137826e242a3c9c793129b3b942648ee88f2723d46798067044e016c4a684c90f263c7a4a6c05b044e3ce45528e1491eb23d42648afa91eb3c742628f0c909705e424880030b5e23d44ab845909aa01ac425894d188a000c0bc85af08b213540358157125a124402d8ef9000605e42d7845909aa01ac0ab892d09221efc3e28b3f1c3e382470e8e210c8606cc17b892115b5253600181790b5e02644a68eeb0f7e1f1409186431de23bbc7498ef2929b05e404c85af0922000c52881230c8633c40eb894d1dfa1f247a48f4d1d270bdc709c92114fd33c6748856914f5294600181230f8a1efc3e5805b0006190c36a855711fa23ec8378707029629440eb894d1e063c1c17b8105057a3c02528c05b1d2a3a6474b82f7020a0af4749484b82f216bc47a895708b213540358491000629444258c4599e23baa425c05b044e055c22c890110961f2c3df8aa51c26387c0fd8e2094a305e447a895708b21244001809903a2072c091864314a2000c32185af09aa25343628efd0f920ecc1dc8f491e9a1dd417b87b512420e1c54d8a8d08860d32528c7cb1d0e052c36a8c4511a523d675e88f514a23ae478cc58303662b62528c1790922294408b81330006017432c88df2292413c4318f18a09f1a0c70b4a518006196446f88630246423c8278ec491eb000c0bc809911ea3ae4091907a91eb05e40d28003092223d40eb81230c86294247ac0030cb2237c431847511ea4254091908f8006423c1cb50959d8a3a442c181390305423e32180029d7b3af48478eeb0f961efc7708ef103f63bca847c00300ce055c496805d089605e424882270cb2237c47288631e6a3c6632183969d7b000c0bc849103a2048c3218a511dd61f2c7704a51929a017423a88f50cb2237c4728863110e155c36a8efd0f920ea47a48f4d049e0bdc15e8f4692af16bc0bc800312ae29447878ebd0f7e1f14091864303663c5c78a8f1905ee248456d809914fd29460bc84c51e3e1efc3e28a511e4d255e0bb908f098a3c3c3e587bf0f8a255c77a508f9e3e) (q (ReplayFast.packedGroup 6 0x98c0ff8f4f0826103c354c03d04811a262a982672011178616a824b232e3eb405181d31dbe0e541ad8b9c8b03097c7d642d585aa3fba004c035089204e4004815885ab124403082d51ff612cc24d84a720123f7c7e7806b11da1a5460a88d70aaf18dc35942d589220b5480485539e36406216ac491093a12a47ef8fcf00d600fc8af809f202a07743e38fac830300ec0c08ffb03b20b547ef806b0992027a16ac1811ff6018473c805d05aa045c0998fef1c9a154c2ab8f771cf6248c3c490128aaf06047fd82d51fde154c0308e790266393408b8ee68aa712742499009108e3f3a16ac1811ff6076401d85531eee0b54051455380d2026a16ac1811ff6133c7e784d320123fbc0308e7900ba1a9c248868d11ba41bc1ae8e4d0076099c7d682631e9e0a941a18240830300ec0c08edf00ce072c04d80611cf200ec0c08edf03960b547ef805d00ce045c0998fef1c9a190c24d80a722a6154c7bb8e7b20261e2446f914910c604042ab82b50e9e428480445538936420c57384fb1f9e134436a900885ab019c04d811702663fbc7268643013e09d67f78491098a132c7e79061201106067f7803b00c239e413a900905aa06047ef806b08f3132c04e42d58c86018473c812302ee16bc0998e4d014e0b547ef806b099623b431b85a70bf6181c8648521177e30542538fce85ab016424d858305aa11e213ac64300c239e409181b300b216bc259827502663934053855313923f7a2a9c06100d615447bb8e7b0d92404c12c874f05da154c2408bc08aa701ac478809912422c2a23ec2671f5909d632180611cf2048c2d780610aa23ddc73d8e128303190c09185af08ea0602030c065026201847e7803f0d4a027404d9009099e3fec13a85531d6909d6032813100c23f3c35290090b02393401f809d098a3f7c7f784cf1ff609d476f85a90b060524094864303e62ad44978a6484eb0524032813100c23f3c35290090b02393401f809d1fde133c7fd809b03a23eb43e181290c8607cc7a786a3048a0a8c0ff910514cd018609880650d5212442f08fad00c23ddc3e4809b03ae07740e88eb51ff63b7c34488dd08fa235483982751c9a160480484cb1fbe1ad4150447d8bc23eb403281310f92026c0eb8eb503ba3fec2b480350d5212440a591c120121a3c23e8f4e8d1317847d6806502621f2404d81d11dbe07747fd81d71d6a1aa4248906f21221a2413a8e4c8f9301847bb86a90922009c01e803b1e9e3ad434782632012134c2658ffb1fbe15a449b91c080c317847d686a9092204c40328361040a0b4480486c904aa1a147ef835906fa3b7c0308683813608de006811480c3018422481d703ba3ad47fd8583046d1786354849100ca35943e18f4f007a11f480485810d06099c7268f77040a0b4433086c904aa09141238fdf06160a8c14d83f507123b7c030868d0bc23fba23ec065026200f404d86a90922116426984cb0d2e3fec7ef8fef048a091c15283191c9a147c27d847d1d6a072c76f85a90252160c556447d806606942b4847d02b7056c46a46a982620194051809d004e00f401d80391e9e3ad4726868f0d521e4c7d687c384da097c80483611eed1e4e0ee825b1ff63b7c2b4827520ea4702354c0650262027401e8f4f01461aa480483611eee097c7d681dd1ff6129c7f746a984da12b47d681dd1ff5056e83981f302b51a9601f84d101391a2601a856908be4704278868f22a20a947a746838d4a1aa41028f768caf019404d4581815a00e409880650b02026c7a782a5226a03cc07785cf82ca103c31282028b03019409882631eee0b4488b45538f96075c7d645519ff6098c1338f4f1f5a42d43e290148a4741e4065451f8a3e17f4291447d806a41b20bcc6c9021e0962052d08709ce17e4298400585be220a000c179014a000472d84c9000a397a150c0612315040e15086f502050e5e01984fb072d118e4498830872f155447e88fb20de434c32b4367827a425a17bc30b06990b6e3638258849f0a1c33e41878c02181c29b40bb81fe02ec0c342279dfe1f7478141fb8c0a182c29940a5814a000623a8001026f01a448e41058df2040e057828881ff016408240a582f2000c0528103024603fa081c1031e3e134c78e41038992132c79c40ff82f2029447a800100d2124400180ff0206246c0ab8f23026e3842081c0690922132448d81571e7a04dc70a40ff82f2029447a800100d224740bc8099000201a4248800309921b2412c8f4300d2246c79e874f0d062a040eb82eb1df60ee453a40a58006048c0018179000216bc03480ff02ae07ec32181031e3e13440528f30820701a424884cb098a1b2470b8f0f04b2029c27d82b50aa623ec383810283f700040348157123614d40018179000201a448d86430d9a124426281fb0e9e155c47e906f0f961efc4ab8c4706ba238c70f41fb9e26418470d41378e9e0d7427d822681ff000c321817901320004034891b0b5e384a052d1211e123c740018f2b1d16118c86640078d6e1a443ad86e08003000472a81790922000c0038e5f09a613242678e611cb63964052891f01fe196436a813681ff04cc27884f903420ab473140a583ba099c72b4007800239540bc80030c86001472d8007014a395c07f81fb1e32394a0fdc6430922019c0ab8dfd125a07ec73084d11cb213ec84141fb814a) (ReplayFast.packedGroup 6 0x203423e900901961a5c34a8f4f1f9e09ac0168fad06e2111481082f9022e0a2c8c88fef1c9a13ec0538523029511f603082d30d8609640058257006237e46b2827104de3eb47a78371088a130c23e82f88aa3018416986c304b2002c12b80311bf23594344900904e209bc7d68f4f06ee0dc42a84689a1b20182065c0311bf2124424c80cb0dc519fe33986630f1d17862ce84c111e11656023834b055d163e351804b08e116062ca858f0c19159e02490348aa7149c85143738d2e07261a1824682d71a4c36f414b8d1e297a09dc6bb0dc503fe185839281971a547e74061a02600c46fc8061004e03fc80480cb02963934022804300823f3c7a78eb504c209ac3478f771f5a1af41b083731cf23b7c02885531fde0484045813b10863f7c83791c1030215b47fd9015098e45320a5c0ff2012009c00580311bf2052c7bb82611e9e012c02386971f9e3ad40b58fdf1fde06e422f416b806237e40b581271fdd05ae0e480311bf201540b5808a8aab1aec1bcc4c70dc907260188df90352070476f90b71ff505ae35d884510c63fbc27d85550e961b820a5c0311bf20d848508e79056a01440538119127a3f7c0a5808b1e5a21020a5c0311bf20de40188df906e642dc7d681c91ff503fe013800b006237e4134827104de3ddc7d68f4f0096011c0218fcf1d6a393425880ff1fbe015c0a58edf06fa095415a82d11cf2029c08c893c829700c46fc81a90b0103fe34280311bf212c41378f4f04e23eb41348f771aca19fc8b286c91cf23b7c8d08051023206a4151833d0116090c42186a120de471c80a4061a02600c46fc8d6501fe3934030814b1e9e032c804826904e212947bb8fad0ace3f7a0a5c0311bf209bc80480cb82963f7c0188df9236e3f3c2558fee80c300c46fc80cb02d640240308f4f04c209ac7bb8fad06e60de60d78ede80c300c46fc8d650d2e091c122840d0bc23b7c0308f7704ca3eb414d837880c301cc03043798bc23b7c0d28d6506660fd421c8379079917860188df9036a06a47d683431d6905ae0188df9019602140d280291aca09a4138826f1eee3eb47a785e1002e01dc039806f1fbe3b7c73c81a9014e1e2475a88dd06862134120816b051607c406345e1898646843308247048a0ccc14d82cf07ea0ddc12a40cb806237e40148d650bc23f7c3448e7900a2046404588431082213438380cb201209a4138826f1eee3eb47a7856780ee1b248d084c385460cf412040cb806237e408c80a700a2032c7a782611eee01dc2b390a0819700c46fc80290d2e091414580cb09e2130c7e784fb1fdd130e261846e8d1300c46fc80290cfe40247f78361024e3ddc130805504ca3d3c0458fad0d2e210c123906f068a405435d86e5236e131c7e7916f1ff519fe03880311bf209a47bb82d10cb31b2412c45e1806237e42c0c45f1fdd15461238245067a11f614d83f488bf1ab402b8029024e117c346414b806237e424f8fee8277014423e40ff806237e40a58f4f04c23ddc137900906c239e4028826b1f5a0dcc76f802d202604ec34a8fcf023e06bc2c082b51fde12ac07f8855011504ee0188df906c239e402883731dbe1af4809811f035e160415a855123460d6407e88410276022a2c0c3731dbe00c46fc81af06c239e408f90a100ee3f7c73c80311bf201447f7849f08f9154e01881af1bf1154680983611cf201dc7ef80311bf20dcc76f82b51fde048424f878911be452407f414b806237e42a98fad02963ddc13485508aa700c46fc82710aa34024152821e829735940a582a5048a44d4330866306664684167801504ae0a241bb83f488fb1e2422fd0e70115052e19e814a85ab241c41b42af8d42091a13ac0e50a3d088e0c68146843f1a5c12240fd80b21c1c04186ed01f906b6300864c830315a48e0414b855e0902064c6b712d1018635e86972346096412389970489016e351824680630b5401840358d460912018c03100c200d409b8f76806300d47bb806903023ad40308e790d922bf412c82b50062393401c8133013a131426484cb1f9e3fec8048fef0296233c38387cb1f5a0df476f812301fd00c60308e791fde047401a8f7703023ad401880a700d2016c3218ffb099223c42ce8edf00b204e44e6882880b7060475a81f300c239e47f7811d0062029c42984f109f63f3c01f84c508d900d60c08eb500c239e416a847d1ff600d408b81331fde39340de81f30c8600c402d8fdf04ea03244288865043d03260c08eb5006a04cc726803100c239e405381f31fde045c0cf80c91f9e13c4080c03f08d9016e053805b0cb2237446f8ae7109a4524430874b018e0404111828b056a060e21a82f8806b11f47fd82d503023ad42a890090306019c3528fcf006a15a40d684cb1fde3f7c32c88dd20de470422f867f0d1e13ec7a78e4d007a096e1528244835b060c033809d04b600f47d6825f1e9d060e2a8900905aa060475a8edf03063f7c03584cb0d4a028c04e8fcf004e00f401c8f4f1c9a1a3c3c985808307060475a847d1ff606b409c82d50d6a160c0c145518aa211f616a81811d6a154c26784c909a63f3c7ef8fef201200d432c88dd20de433c1ae84f11c9a04cc2f081a103ba11f22f0c2a50f8d154e16a81811d6a178409986891f5a07742a990090f86069c76f9155007a1f1e1318f4e8f873ad472681f31582))))) (q (q (q (ReplayFast.packedGroup 6 0x2efc1098b171776170c313841720be40f410180b901c60ebc3c3814917723a2c74ace67118610dc1ec83d71d270a5c1968e8f90fe2242733c88f1142399a745c61107f61bf438187f11782204c5e1841f0c5a10dc46188c9120a39ae45b857909f2191260ac1490ae1273e13d8b7a9397187c89d88df103a2d9c73583fb083e43242e98bbd0c5e1e5c3fd897b1196384a2c6c55b0b6a163246fc81d086a237c5698219177e2b4c31084170776417c0718bb901b6033c05c8b6707f6305440f881517822f0c381841f086e230446188c72052223c482883b05320a5c13d90c916f6043c4e582351719272e2d782030292273c4e581611776177c0128617091a14d439087fd0ff21d4c2f687b90ae539e631886509ccf0a5c1ee832c9cc71e1c5dd4c158ca2194c31885de95cf207c89d481d903a10d457388df11c22b4c5598ec695cf20744e789cb034a30547318a772072086c58b8bbf082618846238bbb207a0fe41cd8ae71cce2f0421b88c50f0e20e436a87d50f9e16d43c8894b1779398e40e8e63177e084c5328b169cc7398c20a881d17822acc58b83fd182a0e6c1728b7b12be1b5446288390c3e43242d785d30faa1f4c5de87830f2e1fbc735c8151785399641f8966982b20747318c1514ca2c5c1098bbf07fa0ee473288c12052187c5e082e516f61b9c36a8fab102a39ac5e14e0989de3822735c727117e43242e98bbc982b105440e8e63178206944e789cb14ee40e410d8b17177e18846238bbb207a080c1fc83af0f0e052473384371182230c814889911420cb41ee8303060a2e7460a818f178639a45bd872705821fe41258791072939a612891229ccf273c4e5841f08362f0c60a8b9c9ccb0ee44af82e516f5398e40e841515ce2efc109821b162e299453b4ab5883e25a63178ab49203107c3fd4829875a257a40ecbab10522c5c40e8901177d207640e8bc310522c5c5d5840710462b9c30f8bc10fe21fbc37e871d0f062ee44b48b9d0f262b4c177820914ed25a61718b7b0e4e221c1ac87990ff225d44bb8839107625a41cd895692d325a472dc5470ea939661c78391032623a2556c359049a0ea47ac8c451f4920764148b171756101c2158e59177e207431a82f105de0b8c223880d178229dc5bd91e104122b4c3c98b9d0dce2ab272ccbab10522c5c480c21105de29da414cbab0c4e24045698407105229dc10b8bbf1ca7208c89d493d906e1632476c8f50eaa17bc47689469203408c5dc8bbb1202417c31380e114ee24f45df85451ca620845e085c30dce1b547f04e53880e2a4249ec823127924060d281f112020c64313903c9ca318b442a490192022e3420386270406076c53b90231772101c1788a9117823c6c2a383b30daa3e42726c8b70ae617b43224901880e240270fc41301c207fc0ae8163105217f4046802521f204c405b4e1d8ab616d43cb857312de1fea60ac61f082a18d440a842f0fe22034407870f1829386e20a8ae69c3318743264e178daa1d4a70ac3ad086d384e1dc84369c231c9c3fe4e09821202da701c30b06a137f630185209bf31a6c2384d65865a33ce41f890c99e31b543e94c478c42311a677c635102a193a623c57d0406010406a815d00492b9e30f8ae6988b1b0c12b4ab388262aca60ac6bf02e92cfe45a89649617243441f833095f721d44864af19196259a573c81f12292b0640f8652956b1e5c3fd4ab38c4220a2556c6d5049a3dd2552c6d50eb12a8e20388171523417c31382ad0fe12996070905e94bf1e1c3e84a51891619f2519c24d06d127261828799049a0da4456897510a925c631885d30c9d25a63a582ef0dce2a4436a83a91f5525662e990c892af1b543e7494d8e4e23d24a5c5d3091a06442d449238c42101c49187c6927b18cc327493787661e1c36a8fa692470ab447d491f9046247631989178c3e1942471c62111c5245638a87f09217208c32849018c4e20a247ec8390daa1f5247dc8230fe123d64a587fc91db21e428348e3904a44ea470cad3042a29da46fcb171756082c5694831860a093441888d5913a0b02430c7d70f3a0c144304887884a2dea441d0c70f1d21963e88863907225d22d9c45b0b663f12430d1090ffd21763108c4090b31e743fd48558846214e3cc87fa90a30c1403e484b87fe185c062884782a607e2422cf5d0d7a095a41bc91512f120ae35082429053038487f47e9808e09023e5cb71018a2c823e4c69704851f1e31090648f87188487f4793884e0f0c22346ed83964482371c03d04891ad62658f0a8d5b04f40e7804102e107f6020817303d607f4306468980da40aa0c4c78f061646e20a5c13f062d032e0a583f480c315b40c44031819601840188df9000a3ddc13086891e9d001603780048d1301840188df904d21a2480446a58ce61e3a0c0c02b095e0602351c6a300960912347c04304891a3621e83f4819700c46fc80cb1eee1a3413490088d1b00c46fc80cb1eee1a341308f4e8d1b0184344c69720ed0dce02383728aa31de418b452380821144012847301ae05ca28ac51509870114236447d8d46012c239437185120fd2065c0610d8639e40188df91aca0b4c12c8257002a002c0658763201209c41378fad1e9e0ddc1b884c307ea0a6c0a5c6f90511032e03082d30d86096403b8fdf04ae00c46fc8d650aa2198c3a4863b085e) (ReplayFast.packedGroup 6 0xfc40cd81a303aa0e42861c3470fe542fe22f8002a16f42dc025803f18d542de639803d19d50cd61168334a16b182c30284530a6542ce0f681ef048a08ac3338024992742cc27e84f9192542ce64a84ff1a5942c63338244a0e7086c83950a9868a090a37bc6f70c19429e82f804105b9428e31687d703d2185441950a1869640e284fc45108aa146a84ec7110e1619f284bc78b0f1a19f284ac62b0c5a30e2848c66d0cc21e3a847c4e70a360f5634f856708e203a410342998c0e180c2d3429585320f5414a40b58c6e02d429d507b8c5a2eda83cca7520e7084458a506d9f76379424c8fd29f9b12ac2548df69baf3efc6eb84b71f994186086848d0a6941562c08532a0a3105c3f7504f8ab616dc2b94e978c4e3a5a16ec62705b93a561d78e94a0970fec470503f9b5a3d141348eeca07b241c2bc4e6b8c2622d473550398d42092281bc627207540ae2fa84f30ae1406631b848d0a753bee2078efaa02b02e409a50138e26146a807c8a10661402640c8fcf8e763f3a788c7ab1e213fee0c881e49fdf1fec4318a5f875e297a7efc7970b193f3e218880e9f8b188481d4fad81c6417a7c7c61f0c6a20543284f778c32054c7aec7871e9f16d42ad8573121a20fc1984ae78c3e2b9a7a4c0e304013d06412891c91f7187c47d4f3b86623a3c1484f358d8e095a798c42905f53cb611a83b30daa111477e4f2787fe3c9a795c48d22653ca620588230f253c9e11a82989e4b102c3f84f23846a0ca2790c6310ba6193e411861f0c9d3c7e20283c5088d3c7603782549e3309ec3818f17818a0a5a78ac6d5201d3c4e22088f107213c460c983929e1f39943ea4f0d8856205c223433187fe08d41d983309e1721e448285070bea3a2a784c4ef016d3bee0b281fe9df3150c47a4ef78d3a091277ac8230fde1fc4352c6990d4a1c7a778c66d22f13bbe31090c89dcf1f5c3cc830522121fea772c1411dc71dec2b24edf8efa052a761c7d110c61fea75fc07d111a0a4a75dc63b217939be1ff8305073e08d41948e8f0531394e34e8242973b093415f4b678c4244ea569c5070bde191245cc23505260cae1ee832a914b1c9c3fc48878812111a429c895107a07e240ec81d16ce214c2018b1707fe2e3431388b91756102c101816520be01045dd903d110e2f0441087f10fde1c4c1a385c9077a0bd453b91151cde44ec2f14887903a2d9c4298403162e189c45c8bab1ca62efc40e8b6710a6100c58b83ff171a189c45c8bab0816080c0b28bbb207a18f475f82170b8a2ee453b854305d23aec3f783470bc60ef47c7485391722eac40e8b67114a188c42988231042205c5df8bc117863afc3168ad31d862e3481e83c5042229dc37386d5087a0ba45bd888704f61c9c3fe8aad12ee2e7444e830b058a0b0407d824b1cb20e441c784410a693b0e45288b91756214c311881d1d853b1e30885c30c893b0e18c88211782102c5b386e707661b5411a84451dfa3a6612186a10d3a1fca429c8a511722eac205881d16ce42e4389871717823a645df8ebf15a6214c5e1842b088e0f143738243171a1b5411a8f4c90a722e45d5840b114a3a645df8ebf15a61e4c5ce86230fde1e0c3cc842310a625d441c8bbb0b863c843e84ebf91722eac1068217162e29dc75ec0e320cd3a6645289cf8c4644ea452c8b9177222945df891f1755237e14c8e8f0661229646f892711722eac3098bbb114a2f0c31685c30c8a15142a18a7705ea2f02452c8b91756102c40b842b088e2eec40e8b671d323af41e28b8d0f0e08d44e788a5114e224c41e829910961bf458b86270fe13af65dd85c311722eac20588170856111c31e881d16ce2b4c2f1820d042e2c5c53b862720be080c17a87ef068e1b9c89a8bc1171a08d436a8f3890a718b44294ebb96f6208440b8bc117861c0c2a187270c5a221c47a48df903a2d9c74c88b91756223c46f882310422f0438188e116f63afc45c8bab177e2eec75e8787162e189c81e82171d753afe40e8b671d32241446f88b91756208c5df861310422f04381854310f2141c2fa888f11c22dec2058bbb1d16052475e8b170c4e080a75ec8b91756084475dc2e914ed3a2e2e1857291c309ec14b48df91722eac205881d16ce237c37e87030fe22f0430f8627177e2c5c10882f514ed237e447886d103a2d9c74c88b91756102c47088df0fde187c3138bbf162e2eec106884b15a60f145c648df903a2d9c45c8bab0816223c74c88e111421e0c4e78ad311be187c3138bbf041a2c5a46fc81d16ce3a6445c8bab0816237c7458bbe9d3302e4062905f162d3a2e3c188a1111e22e45d5881d16ce23841cd89cf15a6083458b820302920d1c7338b8c91bf1e0c450888f10da102c4118e8b11be2c5c062861b03f223844e78ad3029e2eea4e7c39b0f260f145ce8b8d060a08d419548e1888e10a44e7829691bf102c4118783120a080c0a48bbb0c2e237c2b985af0b6a193c3188bbc91bf156c73c8bbc9173207446f88e114ee40e40d2821b162e2efc310903d075e22e274bc4170fe1398e46588f891732d9c731862103d63a6437e8eb51d2e2ee420b88b90fe640d475cc4e70a353a6674c8eb58172417a74cc6211396052416e4e978c42105c101814917763a2c74ac78713953a2e37e87030fe2207c5e049cb87f63a5246fc81d16ce0fec46f81a51396)) (q (ReplayFast.packedGroup 6 0x1aac64d8cf70006018c86a8cf50966436a031c57b0c1618142ff86091d1a168c24e806321023cdc67546ab8ed6340223cc60b0c0a07bc3558157182e11e2355c0a90c161814032806900d6019c668826319b6001c29d44798c16181423c8c810d0f182c30281310a6519668a58d4288f302a464d86ab191219641be838102ae330486a8aff0d0e329c04f881d007e11e4253835c994f098c64c8aff0c1618142ff84c50a3a193423c835d09f6190c5e446878c12343489e881d0966342232cc60b0c0a182466d826319a239ec87285ad0b4e196426486870a6d32260f686050c12066466d826319a2439457e85ac8d57055c0f6819b19b632241318cd1045a39ec872914d19be338466a86ab19ba335c661849704aa0ad41688cc5194d337673d860b0c0a1964665c2d10a6d330e116914d19aa39ec66b8497103a330c1028259194e0ad4662c0a70236439a661c60b0c0a07bc8678253012a045429d4c9b83da0fb41f886911286326c0cd86e119861af41cc4cc3879a11146714cc1807a07d264dc6e70c0a182426584d30b450dce87e8a4281530dcc0544c178ebe26a417a82eb022a14da1b9c03b007a0dcc1f386050bfe0fc43288445079e1f741aa4373807200ec01f860b0bfe326c40e851d1982305c66183731989330630585ff0a3a207466081a719860dca64ac7690dcd0dce0d381eb06e63252661cadb0a7a2b52660ccc1198a124c2548cc319921a442aa4c9b801600ec3058605012a263460b84c9190303342994c178366069c663498d83d6195452140a98152305c04f81570136320464d81ef03da027c2ff90b5004a18140fd84c9131932e623c8002996b07b40f79158931b19344c64c9b8c16181417a82ef088a321c46c84c50a65321e1f385ff0e3e1a643f74c8183da07bc33a86770049305e03580a903f52bfe6a582631a1511e668482631a8d117e305860519710dce0f98aba86bb33ac1318d3283eb0a9c77b406189622072014c0291a9100d624c881c8053182c30280610a6600d40148c9b03ea011422881ed03de01ac26280250cd211c201acc81006a01840fd435783da07bc1168077004907d603081fb0052326c0fa8133190200d6030803519f2182c30282611a1e01dc09341f58bfe182c28d8061006a33e40148c9b0c0a43ec0058039190209846878127923614da030c03519f200a464d860b0bfe07bc097812700e2018408a851b05a243ec687803908f1049e0148c9b025e00d467c80cd00ca32040378356819b182c30281ef022a0b6429840618052326c022812f00aa00d467c81ef00e2045486782d105ce343c8dd8afe80ab182c0f585ff03de03d407780450a3500d60148c9b054a010c30581eb0bfe07bc07b80350a3500a61ae8cb500aa00a461f8d0e80ab305c0fa8c810c1617fc05c8521092212ac02f8d34805307d464080550496305c1ae8cb504ca456c692869706e6332c014807100da351466e81a908be3582014cc1706e6332c34b81f5190200a409381ed03de424c69a84fb03e606e4045884320de213403080cd1ac60a2c8544c1783ea320467c8c1704de355a61fc2d100de246c6434c1786ba32d460b83611a1d305e67c81f508f30984640435784c2343a0fac35d196a182c2ff80b90a42181403281f505b20b440988d0f0a62114c8b58d3509f6287467c82631aae097c69283571a9a129c23c8d4d22d634d401d8ccb187e132c57fc2631aad28760f681ef22910d7650e860b0bfe02e429090771902181407d853322d634d427d811d0922132c2648d571a9a2bfc1ae4a1d8c1617fc05c852120ee320430280fb0a6645ac69a84fb00d6114c29b915d1a1e07b41f383f103de2874012803b007a332c67c82631aae235c3498d6306aa0c9c2b68c16943b19a450e88d70952355a8b5c06b007e4534262866908dd457683b8c8101f6182c3028e7b0a6d41de83b80fb0c16181429b80fb0c16181416991670a6541de68780fb0c1618148ad826119f21a5c83b85369ac341dc6b0515b9a1e09a46ab50ef82522a6a0fac1ef00ca07d2859c49f1039357e63f90ef1039328625b881c990f182c3028c869353182c302875f22b626a41688c87a2ce14c24d4c76b22b61da465081311352321a650c76b0ed2456c6af85ff0c0a194454d90b302523282859c1ef1a8e342463c8065022a0b9c85982630005357e2ff86050ca22a6c095812519292a6e0f5915d03d62a6a68bc4c90a6126a66af82691a2d269625884b91a6126360f5916b134a263410c89a8a2d7270c8b4c20b131d459e03b8658a2c7224c463515f99fa09bc6ac515b8ebe456a8aeca57042629fa8adc60b0c0a14da83ccc7318fd2a6e83c8a9aa2af20746a0d15b22ae125c2568d40a2b734ac69984a11a61455e8ab8d42a2b3199c3348024a2af12546a55155893a12a4695515388a614c2859c03d216545360f681ef08a200fc012514b892634ca8a4c22b007a00928a3c60b0c0a4516003853090af215c2d3513f84560092890c0612362331a889c6910e5f1cbc38f51058d221c7c33586dea1ef1af437050a1808e428263bc4db103931ce63b849718e543be87784b1096e34b2877cc79095231ca874c60b0c0a14c2873c05d2359437e3ee8c86a1b7120440e50d783da07ac0b650d583da16740cd50cf83da07bc8f250cb89262072862c1ed07da) (q (ReplayFast.packedGroup 6 0x262402981170232155464c4053809a025401b84cb054223dc0638d4b010601dc6a18583094633dc01681b700a60872041c04d012a00dc26582a111ee031c67b802d1a9606dc02986050c1243946ae85a70242020c420808b0922128c4788d42810716140db805321a61c1c04186af1a86459c57e82b505a20d644c49189030904860268095006e132c15088f7018e045c1a089890242351a150c1ed0c0a1824039847b06fa45942d181a2818f01341378cf5006e132c04a80c7098e32ec0e084b90c161814150800b008a246c645915f217e33b466591668543014c026826f19ea00dc2658095018e131c65d81c10056114425c822d0c1607b430285ff0c1207bc1ab80251d1a01bc353898905422394424808b022e04642aa8c8a898f1144024835709ba37e2063c26f19ea12e42658c7700ee43943df8cfe812b00dc0638063812a018c355409598de025463f40c7806e031c0fa41278ad2056a063c15700161a1a026c0370c1617fc02680c70d3a07d41538043009614743978157187e049a0abc15718fe31b41338c6e824f182c06381f50016181409340c7809a00dc30586050d6a30fc2638c6f012a031c63f44c7806e013435a8c3f0c16181426380c70d55131e01b804d0d6a30fc305860500c6031e06384c70a651ad635a8c6b18da097c637404d806e182c302804d15fe21343488a1c95ff0f9c2ff869d054e42a43f788578ed63d92426c60b0c0a132c61f81270c0a182c86884ca8aab07ac0f78856809b155457f82ad009a002c0fa8037109a132a57fc04d001607d401b860515fe1554265807700de44ca2aac6910aaa451a60bcd1104c233f257fc04d001607d401b81eb03de03dc42684cb13531a44397484d80de04d2026c03707ce17fc026884d03ea0a9c02190a913521fbc22282f9021e04d24d4c2f513511cbe3b4872e909b01343058605109a28762aa9144909b00dc2658687923618143058c3f0a6d01fe02490d6809b00dc33086630d361a4434e8699196a01fc265825905da01341728c8689971a1c2658c7e80ff182c2ff80df0a39013617682e9022e182c302807f09b221344138a1d03b60134097907e943b0f9c1f683f121aa0f341e78355008204d42ee8c3f0f560e62426c3e707e2175c1e783550177043c020813480ff357c40e807f04de12c4675407f903a022403f86871a6602ec24c884c931332cc1378ca891ef336c1378cce909b350c1378cec8f131b6440e46598f962f2a0abc1570cb11ad635a826b04ca339235acd0504c233a2355cd2304de33a2031c27100c51a1e3438d0d04c233da343c26904de339232ccd2304d23412265cc6d04c631aa05dd16522ce1b2457e807719b60ad4168848f06b232cc2bd80ba86c3350c24c8d32840b1a6c235415784e20994686409584da09c4635406398fe09ac67b4037998200dc04a881d00c608b4034914d018e055c364836082af018c73d860b0c0a08140ab853a86c30d74136915500050d7632c8d4682af01a466e40c78ed21af447b4063812a00dc6608063015232540ab4095806e330403181ed0c0a17fc0f780950152055c26584d30c9a1a1c1ae825f19ea000c32181c713c626340488097019a00940638ca886bb17fc302864d1a16342432181c71a1207b40f789e3131a024404b80cd004a32ac063c1231311025601b86050bfe031c22984c906ae193401d8095012e26340e381bb198d0d060f78340818f39ec874403780c6182c302835d1cf60d84063881d006e14c430285ff08a613241ab864d1a3e00e404a90ef1921031e034822d229a3374355403780d208b48a68d1b0c0a17fc01b845309920d5c3268d211a3e00ec04b8643219a32fa01bc6b509220fb41f384470ed639ec30586051a3a00dc168853a806f33046748069045a453468d80371cf6349c0f78259022a0bec8678cad05160ab401d8789192232fc46e80a7023607cc42680c68d6b01a41748095219e09621b0ce7b0c1618141b0853686bb3304031860b07ce18141f681ef0152348c3b486b5195a0194098811505b20d7418084471e36132c298435d80ca04c40f781150ed207ac15682e306ba287457f90fc943b3244032813106ba00ec65f81f303d6287466981a714822bfe04b86e686bb02741ae809a943b01940988a1d03e632fc01d8a9b8396026a50ec13103d6295a35ac063198202a435a8d2291af001c17046b581f6182c30285370d22182c30286b490af0ab407746b591ae132c29946ab9a46347424b8d1a88f31a74158824486bb134c1ae445f938e268410989e686bb07b430285ff03de0264326835d13c6279c01243818d7a23420abccf704be3432054c0a904da099c67240a999d2098c68240638c0a182403181dd03a2117c054822d21ca45342d38157070223c48ab4381845a07b40f581ef0132025c867802523460f0c4c089c7041e26821aec1eb20e62a6a0abc1dd0c0a074430490e50b4e182c35a91448153018c0e881dd0c0a18241ae80a90d22132c42b86b48153117c1ae8453143a018c0ee8157070202a450e815703da18142ff81ef0c9a11e440e8097004a278c3218cb888f3129c2568d468703117c03181dd0c0a17fc8a684c50c9a20742e589e286bb117c0fd81310199055e57f8cf481530d746834063815207b46608479199e019c0cd819907020df40ab8ce51916) (ReplayFast.packedGroup 6 0x352627785549a8b188c3898154868f0d1c2c24837906e16226a1c5610c1934f641c87cc9a6f030c381861711d9294629b853509da29422dbc62f0f3a145c2db855b02f624f2347cd330d1e0d3269ac4e7056134ce1a686a106a134c61a7869d13b534b627483f49a57188c38987f286c7109444c8362857310848148869057201f2684c42b1a11349e13d8290903710ac40d8f1e9a4b20842234d23884a1c9c1624d218da61d62666cccd0521347e8b385349a3b10842128c289a37205c6768eba9a2720f44bc4d11884a2f7a687cdb11b4609b46db4d0b99c20b6c1c94d09903630fa683c5ed120a15ca66dc6b719b50d1e1a382dc91db151c212872711d933b639f8cec9a0b189c86182dc8ad71f3c2b587d29a03189c82f82ad0fe533361198ccc99ff063c7344af987720ef457c4cfd8f321f42452c421114933e60a7904e95df0ea41de8aee99eb1b0c3a44cef8c76203c406873f0f8933b63a1909699d7120c29a4ce9934a19f2672c74705c1309e3cb8c2699c7125c6ec4ce186160e3a66fc039013533762fc85fd0a75334e2068cd28333019c0cc4cdb8d72204266cc48119af18dc2984ca7994e36ea4a1c637128533566c18d8704da3622669c23b0d260d3a668c06f04b11a0e0328682999f1b8486c86b9101533360a4834c846f019411b809c99971534664c6d30ead331e2b2860c998b1c8475d4cc3884a25a265fc283134932f66228f35101532ee45989649973300c1268c24996f18bc2894cb18dfa1482657c62f17ad32a66228ca8816b01cc05a4cad8c4a0552655c93b0b4932a61978f1d0a69329e6d782631bed32963d58810993b17cc3fd4c9b87fa0fec59348a58f32229215cc2b90ff11eee20687bb069932662a38c4c9287250c2d24c9789da1cfc37d4c8b8902135a644c7df208e425a643d04702e9321637e87dd052608cc1a74c838f221182640c7dd06a531f62178c3f8e7230fa63bc81320f931ce31d86b298df1c4c85c4c6d890214d2635c191091216a2634c2311311319e27f8f7e98cb17e46fe436386c60b02623c06501390afe4348899049a0e9415f4c3f8c76203a15cc3dd05720da260bc11323252bfe2ea81e4857f28cc1ee82be95fb01cc12c4a9182c205a40124a5b874e2e92517c3ef07ca0d3a50ec15f00491e06187878093b70d3c1a880470489269627686fa93130c34012494d967e15ba3e2c7a90f89250e303853091ef103c0f5830b11ed13a627484eb051123ee2ff860b00aa148247bc4310f521e8c127d053049e0fd2478c41b17492396021912a91a30104079487da1fe080c020911490bf199433087b490b31eec1aa484d88aa454a424c09b09b121060228472900f01a412a47db87ba0b023ecc0b305110cce19983f48f8b1e8c33e425b8086096a3dfc4850a691eee1f782b28e6f0acc13f82fe8e671ccc39b867c8f3f103c10147738c6e14da39dc42512990e5e24983968a471a7c29145e98bd240aa397c6111d151c1e006913087ab1a7c1ea4513884a38421b7c4e70a250d76315836e824f049c1ae46ef885e3c420adc15b18e51bb620a8a9082f301dc0bc46af8fb61bba355c7d90ee5145e21185168d4f18cc359468b8c3a0552343c6a121511a162058f0c8c97019c37645e18c3e33ba19dc0750bc1087634e821c830b0cec0c241818d3e06022d1c40b11f5161631390508b0701dc478456983d6105c3f987170e1a18342af867c86570cac1484555a1fe429c07945178c5e21621eac46b0c4a0f52289cf2f0a39131e2098c4686c740a43fe87f90be60d8c03e447b8a6e17f4325447989ce188c38e852086df16c4821425d80de0972158c2b10a6d0db60248df886af189487f43418e3a42e2158d11700e214c2150c4310e76202a10ec043056209220e0c50d0a2618320dbc36f07ae0db20c2c13f0aa10606024847282b712942588d2a82b301d4220859d218904e6254881c824f455469e84971a59048600d88068233084c55d40c7818e29240a78a5a818f054c0a88a40814f1a6c022851708e5025630283ed07e218243c087dd1019020e3d585ac804f010c23c4009805200248f1860511a21aec01387210c1614c2013c0070702009c348804d1a22305c6a78d6904ca0a9c69390a90f76359a02cc11305c1014e02381f480a3012c0fa4027804e00dc86f4027806e01343b48691128621f464240098052013401b809500a61a740fa82a7008e010c85480270096090c18c800900a231fc63e87c5190501460288059199232646ad8d33038215a4345815b0301016613489a5191e32f46898d072362070409340519a9609a468540098052014c34e82a704860c6404a90a9009a07d40258047004e002c0218233006e181430482a1187e43942d3805900a200246598cb1194a32dc65789a5010646c2028ccdb19b21efc670400980a200246a58d31192e331c6a889a5023206a48759120801300242c28d5d1a7233343428181010741d40ac400993b6020c66680091939020e04187bf1991020e00487bf1931002602880a7001234cc3e28d3680b3181430485a7004e42dc63e8c6718c631a46328c85089205642b48139014e01642c2885f145e1e7a029c095009a00dc265805318fe031c0418c7c818f00dc2658c3f00ee07ea041d0e50f7e3212029c04d012a00dc26582a111ee031c041800b00de)))) (q (q (ReplayFast.packedGroup 6 0x26241fa51af8b9a170c56b435781c60d5a8d6c5cb1039469e2e18a7a86d3106c1b44af78b9a2bda8c6c3a9173528ce2108a32a06716e45d84f538b862f12756c63d2206290c10c8a7495ef170c57b4e918c0e14ea582c5c31609348641c8ce78b9a1f4a65cc62b0b112fee00b800b02e52b1629f8d2093ff107c819896893fb19e4333878e86470c8c4704831883e2f7a1bacb951ea618ec85e873f0e8610ac406837503d61024829917e86eb4634177840b1ea641f431d842b101a42f439f874317ba0dd465e8831165627fc4fe8bfb17c608d436a9165230605d47758623180a32e40a980c50e0639ba418cf53085641f431d90bd06ea1c8465e916522fa2c7c5b78ba5080208d413d8421049a339c41843759ea641f431d90bd0e7e4634215880d158a07ac2048793088e0bbc1ba80cb07ea041414481ff001a05c2562d18d05de102c7a98bdd06be1e4c8b2918302de2b142ee86d51d223ab411a8bf30b6a2fc26a8cd5112ed457e21183ff0fae457a8d2c27b05813d4e7a98b94a33f1a8c72991350a3d466e3c885590b5941fe2ff907f0011466620587929ea73d4c5ef4323864622327a9d18d05de2f74174840b22ca2dbc5c182350e4e1b547a9911d1e99465e38180c5052946364578a7ea23b436435b911c91bf47846228808915f463446f88af022e10c417f518b860a452a457c8af082e462a8cac18f04a20e528c5c8af11be07ac829863b101e462c4065193a26a1fa40ff518f870a0b3a8c6c8df0c7622bc204842b03d6414c40690bd23171cfc3a1917f83d645fa68ecd1d174945fe3138c869d471b4c40e4d5d8e4a3a8c33e4d1d9aba2b6a065c01d0622032a662c0e702c607fa1c3c38722fd22be8b98d1d11be10ac203844705c60e6c5c1865517ba1b543c98f1f174a2e541828421049a33148c588af06d21e443cd880d0c722f5a8c5c889113a09dc08f82c2998b331446f5189855e091c34e87eca1bb007400b81149e5f411c86e4ea38242008408a4cd599aa09c47974e9b9cae39c41378cd49d0f3a6c75182631d0d461e1f087eea30b20ac72987ea9a3b237c08b8d1ca30710ac2058ccf0d261a443f65181846a1b5477e517f828645e63be8316a187223c1484d1da0fa0bea46fcbdf1a3a1bb468e905f017245e416e81491d2e1bf42c28783206e45fc46f8b6f172a430c4e548478802211a8bfc8df176545e646f91029a3b237c8b948478c32211a46fc40b17ba237c3c9917905c63474171840b0f262e0c5d287270f3222944ba8977115a22743edc24d07521f6c519517b84aa201c03981dea2f3102c46f879317ba2e945b7917b22f210a478f9165172a08d43cc86d51e9a3d5482c8f50a2f3102c5b7917b0f262e945c1827b0e4e108c8bc517d83d22c7a8bdc6fd0e0642e45e448df91be1bb432a48df97ba45ec1cd86550b0a3a5c16e905f068e1e0c37e814901722dbc5ca823511bd45ee20584470832109c2148b830caa2e943938e970dda1bf45b7827b22f322944bb889d10760b14091875491bf0ffc46f51778766304a8adc62502c6456a8b9cbb3041e2c7a8b8d0330a2d45be2df8cb70f2e1b548b6c8630fa51f063e0875290c309ec4305043832201940f249c9873e10944e4431d83d2410c18e81f8a1af057416e4b0784c63792562d0d7160e2b1286bc14d21ad3cc67988446a2cb20ac72987eca2bf1c9c13d8830a2bb0fe4196515b81d208028acc3f907f62f9264ec2ad05f90ae681487d7193a0ae2868c48d00f1215681490d10be621528abc45b1efd455636290dca2a7156c22d856ea29709ec1ff882ea29313b438f5147801a00740b8514585ba429c0b84321911e20bc1908292868310541a05131882a0fd2890c69f0f1d1c9600f801902291b3e39286cf0ead43ee3cd85b50fa143be38787190f8943ae3c3904e90a3108442850e98c7619f43e2874310211dfe3bf8561062d439e0a48328a1bf0c4c1c841f78bf207da82ed05d0651434618290d0a1b7120426e50d782a22d3a815c3dd060640aa788c1531e2143561888392a1a31f5c3cc82b8a19f106c20f8c28a19b1eac23050c589ce0b4c29b50c3875e2eca85fc6fd0ea542de4b98968a16b1e0c3f950a98eea1ec2849c7790f1d41fe37e8f24994b10bc652507782a61e1c19650758ab615c2231c5b514bd0c8e8148512863b0c8c18e84630521410e1ff9042960f05340a98b06a0df1dd484887b090ff21fc1ef4d1d9a3a2fec2118c0aa0a30c7c148486188421c9c3178860a08721ac438807d11263d92815c39104960b027b2c3dd06360a42163c697048d0b0e16383d905853cde41d904c9e5f09ac7304c0d84de3eaa02dc04b00b50e961d28c0d075a30821d2c39f074a304a788d06306593c3600780170135010e02180410699317e2088347088d309e62f8c271851317e3cc879b18bd3b0640b907c9d1b0fec1494e8b8f322192708c3fb052d37f644782969b77002c0b64db7882234c43f940f981f2353a1a8c351008e0d3a6d8c015001603ca6d1c021002603ba6c3c6db090613626b4cd4f007a0d326b3c2671b75358e14280d71d81358634b869306a532ae24086371955357e12883989abb05ec5eb47b58ce619ac3da48b19162259a6adc6c70f69355e1428f089aa320ec3a94d4f869a34cc1224951912e25426a6c7410e8a19f26a5c7991c69) (q (ReplayFast.packedGroup 6 0x1352921c6490c8e411a469c7390a610dde31a9046867f0ddc19f484f8cc219ac38f446589aa20720cfc56d033e13ec42788d308c948ce29e90de9537187c919411d80ce2a6a02ec05d023a0e5a8cec05d233949060028532a09f156c16a904e9e1b3c340b841c9808e072291fc65523de29fa1bdcead220629fa017c02f06f544560979114a2ab114c8aa523da36245cc53f523b82322b6c5d9923984162c7a919c40b246548de20481fe9ddb0a9435141b39b8606cc6cc4c4384be36ca558c21116412aa66218aa90a7a2ac2621c54b0a8a310a4b5cce912d536b67768dad1b8e097c6dc4eeda46e09ac1328eeca46f3bfc1308f5a954315242a78aa09b77005c6dd523588161fb2919c8230fdd48c636a83a90fa948b641d892a8fd71c4c40987eaa447102c4108c6ea4170e7421b51f7846a000a8e5c3af13fd44fe40b835e9d371f5c13d91090a25335666a8e9a99130904121800b0cc2468a021c04319121dac6824d01882a3402383c1eb0e0d355e0888d568ad3189c2b44ef58c3e3bd2195c3ff0655423e312908ea0ab18dc82a4e1d8c5e3872733c3ff1ccd2ab615a8aac9dcf108c77348b987fe22e2789c0751e253fbe20f8feea1b7199c37240439042010c08c50b1934208344c94e279646083456f4c898eca32226e8c425136933462ce92189913010c8fb82f50ed61db41768c89025e417c08c4c898a6a459c08c834b1a1d26266e884a91bd9218e567820d16251b2e2e68ac88b670d3c2b3834c8a5714dc27780f680871d94021430f9626145c591423f9736145c5db4179a396270a0a2c015001603da021d1f710262084208876b0eda0bb4179804309ce47743118d2b02aa037c351903b0f1a04bc23885350ee6459c26081450782343a0a2d1cd0d95010e187830b0782051431b90610326088c42681df0086059c0848335004a08ac6874145861e0f041858043021a0424097814503ce059c0af83351a1e42c443141458c7a40dc1e0830b082217642d984530a56149c0bc84830982437c8c68d0f028a199411f87af19a116ce208910b09b2484423e92308087104429a81f7026a459c908878d00850c3e81b830f20c209542d990df21b646b440e8da90a7a11f4905486383ce343c0b3913e8fb3170c58d45b38c7a10cc8308255206e17542d9812f21be207429e86d91fce37947b48e3d04c213fc001847d1f7516ce31b841103ee1dcc911860b09da414c644430f8f6640dc8e6830f0d963c746d4847d09be16ca365c4110a6a07dc09a832f242236a43c68339068a010a187c63d206e437c21987b30bb2218c0868109025e3c74365830f073648b45d88b7916ca2e6c58a8bb70f2e0314713430f8822343c0ab847d09b2114c2958527028a198c11f87d913110516208830f048a276c0b387df028a077a431d037082218f429a81f7026a488c229832f24221e0c3c6830f00860e6c431922d842648b2431cbb1175e2de45cd8bb71986218c87d40439a1e010c122523183020d32111c15f044548be4e38213134148b658a8b0d163a48ae591922987f627fa913ce5117454896316862b17b5488e29a8ceb09161762910c62d1505487e21983f4a43b1d8429a521b8c6e1692748c6011d21486603a848e99d3005400580ee861f08c4187434b8c4e0b741a59210861f0fbc1878ce8a42f09bc1308f68a42b36f424b8dbe89333e0c24c8f8ca38b47142365201a3fe37449008deca4271984247521188221fca480c62d120132262088c890fe5482e9058fe0a41f007400780f2a41b189c3f951fb80de47ea713c24d1c4d1b2e24186caa417378c904c4b11f71481e2c782a50a3d4816885909ea4072a4410151f9a3f23ab28ffd1ff1f8212647ec5201892e376a8ffc4a509623ed28fec6130c2230c2111c561044547ee78e82db01fd2aae3098611155547de8fb882123f340dc8d84ce1832633828fbc8211d5947d602f846b0b321a7c1a951f38c4e21f28f8c6930d2e0d3a8f0d1e108d934162088d04968f18543098611168d471602591c4a3df18f432a8a43041a295a599c799166547b62dc85c3179d47ae1d48acea3cf20e43e94a218c2618445104cd18616353c0e78393072a10b46684c578b72170c62b51e58822425c3f951e39486171453d51e1881e05a402281fea3bf18543088a62a3bb188c28d4cc782da353a186c30d061e331a8edc8630fa94766312851aa3af0fa41aa51d381822c328e7c0df00491b8e34e86e284470c3411151cda066084c2dc8b1c822b00340058114a397084c4ce4c6798ce3e4a8e3cfd11fc212946f1518d992600a286fcbad04262c622d9c81d21be084c58d8b19163a16cc589411982322b441068b148233086408c50df97562eb45cd8baf176216ce3cd85b2943b00ec50e809ea0830ee48c64f6d885e1e8c86f4f398b9a2c12775c06b007a02726dac0c3017e2c62582c5b916090cf653c80c514ad0cce19e83329b570c2c8204d0f9b563b846da826304de343a770cdab04e2099c6874db59b4a09a47704dab9b5636d412f826b1a1d36d67ac82611b8936ae77e8eeb04ca36aa6d4cf391b52098c1378db49b5336a41348ee89e733ce46f682611ed94716206804500922162047c08f043640ca8e0c48f0cda15928ddc15f02ce305a8dcc30d02be051a8dac06d00de33828d8d07314ea084c52b4989a0a6) (ReplayFast.packedGroup 6 0x114426b845713ce026483290b088cb127425b8dcc88af020c426431789562072041c45701060c5c4f381eb2486119222bc31713ce2d9c041c31713ce115c30e8083213e1d7489d445781060c5c4f38f4101061ce422b831713ce1194337867908a2286c4f685d30bae28543d788490f2e34e4319861f208d115e92a8457062e279c041846513da175c40e85e90ec604c494945e9862e279c229845521d9115e22b831713ce114c22a90ed01060c5c4f3846513da175c40e84510bd21d943b18fcc8bd319bc33c831713ce11944f685d30f5e07740e98005072a26841fe89f313c241044ff44578e72020a1e8c5e910690c5e22b83d1062e42c21e8c31701064a044c94317862e2884041873d100a0f443168721141a25e445b8645141616bc9234a0d9ba21ff2505c64514262072424ca0d1415201604188490106201422b853d103a114c22880990ec61362424c993250242c2402c31713a9115e04190e32502271a1e8c08311a627ca1bbcf911efe125c7c54317a026020a093c45508a249e2041c3d11f1e020c1e892570cea199c0938aa924ee279c554922f24a64a6c40b907e824f279c337845508a24774515863b103a499491792530856205c20592350f261754846880c81070f440418127062e0ddc74b845e86ef187c1bb83e70fe10c5e04183d124ae201418b8649254e117a18bd04703d6205422f4127824e19d433388490e3e020c22a8451062e279c22b851d01c648ba22bc083062e271c4f343179f1e0f42041c3d108ae020c18b840b0fde27f4205842b0d0a0ba419b907f25310c5e0938317109319d433385e38c461c7a18bc5ff07a2020c22b842b08161a14174923525320cdc4fe40838106049c33a86670bc6168c18b871e8bc7020c9514457902e0f4218bc4511b464222041c3d124ae436c04192870c7220142c285dd0b9e27f2041c3d121b61024215812724ae114c0098457004221242f185d90c72020c07981ff039e076c2d68801088d020e1e880830c7210240f5842b0cea114c011801308aa19e401082e9051214cc1fa8317222a3bea424c3d121b621241b092570bba18e493243618cde199c1b0507981323f5a424d257024e004c01080f3081219bc333845308a21b8442484d903b207fa7ebc6e109b1049e1e881270c7649921b0c0990dc24a72093c12706c20bbc22f412786c2495c177866f0cce114c22889ed0bae1b7c40e81271fad27b693089a086c32aa41e8415b82b60d82424c66f0cce114c00d801308a221221bbc61f06ed2606072908887a327b483c83d10c66187484f86fd0012411a1e8c98120f21c844f389f30a9e045c31690e308a21154312851d0172476437e928f255a26bc4a3888f11ea0f641e88296a55b115422891d90dfa1d524c0d0790cde19d43a4898108a61154228810f105a14cc28e863301c64ab2954d29713cd3f5e921845308a23efc7eb84971fd928ae2a4853d14553f367e68dd690931b8442450798cea19bc83c86330c6e17e43a4925725524a0c956c2e908bd4a0e33a8667082e299438f87f325061772954c66f0cea1d2483c85f90c66279c01090e3082e4aa42aa52ab85c6209a954c2e3138d41e633786750e92114c22a82d90a650d861b09078a54f2014932528f88aa114431280ed0a39271e94789c6a54b18dc29952a3a1c6279a950c45508a2368c94fc6230a3949e63129278a1c7438c4d0529d88a6114426c529b804619e4215881708160ba478f8793062e4a624c9c9930432271a94cc67500420fd41778288a52f264c10b8980a1c708444c04aa98c76114c00d84550042438c2984aa19552150c550529388a61144949906d092e4a562528dcea527114c2288fb319c63f4a948c8a312554a3e10d8980a51b204c61f528b8bb23ed263ec81318f9020e31c845308ae064c04152898e263a5a943c1eb0c4a411a942c3bf088d234e22984550c76234a941d03b13f94a064108e970e2a488c313841700420bd42aa527f8b0a1dac3f9527d8c3249ee3c390449efb189c20b8e9718de3df248ac4151229404e31190129efb1c542aa44999efa12646e2527981c6147293bca651f5a1c7a93ac81706e949ce41092718e2a3c9243fc87f065149be1d9926d8daa3e9290acaf10fa93d263128f489efb485425284b11ef949ae41388aea4d31e641d4824d1ebd499e04c81e6a4cb07ac3139046a4c70c2c1df8427071d49864e3820b1325497e2eb881ca4bb0d540ed834ea4b7249c32252598ff649368568644a48f114c2289246a0271154228901288cb495c232924d0ca5495e232866f0cce1b826ffc11b023e36026c5cd8b024a37fa86dc1eb0c420dda232cfb508a611442324a1388a6436c5098495095a129c7e94fb59f6a495c86d8a12a4af3ed425384ad092a1244337866708a61b947e952559342083c4c04a1388a611445098fb709663eca509c4a109363eea506ca0d08b6284a929d0b113cd3ed6248866f0cce114c9298fb50dca3f627dac45324a611447da84a91fa1494e248866f0cce1b9422892531f72125c7f05253893a124c7e050db892219bc86d51ffa3fe128c25c84af1f6d494631c860ca49f12542508dd2a48b199c337845308a24912926c7611099427e30e909e909b18cc426524b8c661832671c4b119c5492625384951bb133861e08ce0a48f026426b52458dc2))) (q (ReplayFast.packedGroup 6 0xae24c7c39d060a457247ac725022e007c47a89d71042488c205862724e2155247ac725140237444f1842908561064313840b0cd219ec10b89ef136227a44c7862d0e4e153c81b88f50dfa1e3c3f94a018e4a275e4f18211133926de20b862724fd0e7e1cf8a0114051c9608b801f0c3e37fc20b87251c36207c63785548f8f120454847258e4a1f1c21a91269357174486447c78e4a1f1c21a811705fd1f1e6ff8dd1085a37fc7e289b713ae1c946ff8fc51d42105c79e861f0fe61bf416e814920be02e43c389cb1a0226aa392c7251046270a392cdff0b0a3cf48938dff082e374430f81170cee19c400f87c7085210ac3768a090e4a1d2435385549e7b19a433d8fc50f1d3c2632e860c9bff24744118dfe9d9b054c6ae4a09903e28224eec9c312fa086c4f14179887a0f84117822b02f20acc0708d8d1386205430f89dd133905e61568ecd0cee19c416b843d003214d40fb8a65026a05e47848099091e25644f14f098a6a004400c923b013e13244904ecd887a0f84097822f04560acc532899d03e205e44e187e313c620544eec3fd22d225644ee89ef1d5f0ee44ff4ea1875e28061d38a009d3f14fc40e4e9b8bae123a31ac63520111fae31187ea9cff18b43fe4e7d8fae09ec39383629ceb189c1004e4195e21f4a439c8731095387e33886690dc1364e2e58ff69b1b05e44f141bd9b2606f40e281c71b19364e70f8dc30376364a70fc1c303723a8270ac1c3035e3b326ffc9c3041e26726c5cdff1b1537be29f845b1f752826008801f1c3631bc079439f873e0eb45044dd183d6105c8294d9b8ce208b433d8231071e0e5421787ae9527209c3f8417382e6077a37dc70b1526203c2fc86030fe20f9437d4a9387c20fac3f885fd0df506fe33e90a4836b1e9c61541ab95721e6454941a98352366c76581bf1cfd06a60d48d91036a3a7a0d4c1ab035237026e6d1ff240249249278dcc9b5f18dc24091328beb140c2fa85709b47116c30b85789b330fe48e54d5d8f0e38726a6d00f124d34e612b8d0e9a3729444064cef8f0e15ca676c7a70f4200ca634c4812435044613f80d502223c22280c45b0a0130ae31c8808982f10443f74c158c6a187c4068a51101d30063a1873f00652fae06681fa9553025c0488024952324ec89e4013815a01040094a518d7e1fc4378805c94571bc43608032944311a4074851c943b156c315858a9437062c0c78518942b18ec276873f0a6d27f602280a708e61a2634f87f28027004c34449f38026480a4f3c01323c927860098c6893ab004c8dd49c7802628724dfc013152126ee00990ee936b004c87449af8026353249cc01319d923de0098a508e67004c39948cf8026346a3e2c01319dd1a060098c16849f004c127467d80261f122b4c01311ed131e00984c68a17004c2b44393802642721a1c013212d0a3e0098e1e833f004c87c41758026142a02ec01302e900ce009867c804b004c012402f805e3fe43b59000805f00bc37e82f505da0bcc1c98ff312723cf4351828e805f0bb4179874b005e0e4c7f9402f9fc624e43408f3d0d463f0c0178def026600f472082450482017401986a11fb63ff48b3819f1ede3abc13383431f3900be2548269005e3dbc467916721a646747ed428f9ff23f8c7e184f91fe612a473a8131025e37bc26f8e410a3e09a41388beb180230ac161828f083a227446384369273098c1378f6f1bde21268b3884887271db48004367839e0d9a16dc2db07260952469c08316dd1296252881c8ebb127440e46798cc21eba1b6c52106da421a33ad07f07e919be1f783e50699199e0528b6e8a33004c06991ce88bf004c06d893888af39f46c681a71b310cd605391210fe509260079140824f437c5e440a5961a084c5b24083961a0834564402387f23852009c457002500863cb8fee8037175426b40138026020c4f0401393ce14642bd845f0eba029409389d50cde199c011801b002619e4010903705ba29944dd89af049227cc08789b523ee14f440e9247066a1ebc0e781db072a26fa28cc45f0eba029409386750cce234c81b8627082e299428c40a5814a271a22fc457014a117a28cc71f0a31115660a82dc88a7241c47940838106114c22a8cd6932715249268512909304c429a475d814a115c4c989e6814b0294177875d109228542fc903b13fa34040524a15814a0b8c33a8667010619bc22984550cf2357429d484d884e2132509c3bf21312836316851293e7020c2298534937f27cc93489be9417493472849ed877e1a124d0c817217921361df80fe9093115c954480b994e09841378f74900b09c41368dae8bd342b4763451993fa1fca228c4251d350d86215880a814b17a491180a50a320d8428c80a50bd219bc333845308a2201495086250812080c92281d91fad201691185e88a33115c4f392970bd2115c4f38ebd216102962f4808308a648142f480a50dfa115c40e80091f6a17a428c90470c6e1762052c08308a6114405245e988ae17a422a808308a614c431b928b10391d8e381873a8ebb115c95145e988a6020c88587630eba115466c85e92502115c94147638eba114c22b89e70cde199c228876320f242c23b1c2f50ebb114c041910b00260084079845713ce419487145e988a2114c26b845713ce020c885853522a217a4871840910f917a604184532216) (q (ReplayFast.packedGroup 6 0x33b45738a3e99db33b430f87709d0f267c105899099db22ac4f54a3b947622ac4f58631225d28ee2d788ab19da2b9c51d4e2199da277a70fc46d08d6002c90942d585aa15c26f5c6fd1baf1e0c68d4dcd995a2072455cdcd133e32b44e6853f0892112c3698dd7097622ac369894f12ca2b1437e8d1b0f060ee43ea4dd78b8e27626e6c20b1322187c86485af0ba63e3c4ef8ced13e1366e21888f6995b32b47c78d2313e2277c67685b513b1348e30f89aa99db107c672c44f0896339241bc797106e25a2672c79712d218bc41b46ef86160f043774cdf906642da488c911120a15c2656c91f1389329e20b88f6990f026409a4c73885e23da2f3c40521e915d62ba85e70af130067d58df704ca3dd2554c71510263a5a528c5e70bca1e5c2c44a2b8c3e1fca513c15d08bd286e919881c941f0fec21b49f58c5a2f524f9c6210ee127be20b91f2802310ac2058623002127a6130826b1ebd279e14280b687d30fa482b49e394ca3eb44278e9693bb18cc8d549d5825a337a008c01113b9274600889e2938f00444f449bf802227ba009c011002506fe00881be9377004455449b58022286a4d8c011145526be0088c009347004467649398022294247bc0111361117e008845e8a33004428c48f5802227ca467c01113cd233600889d48fcf00444e347e1802226fa3e2c01122fd1d4600891548e6700444dd4725802226d2340c011135d19f600889388cf7004447b467780221cca33ac011119d19c600887c48cd3004434045e3802219f22b6c011190d142e008850a8a5f00448a6439380220e4a1a1c01106850a3e008828e898f004426345238022148a1fbc011119905d6008817480bb004402e4033802200ca012c01100490fb68df87ee873f004437886bf0a5e3cba195c23506550b5e2129030849f40fc1278f7304c237c2127c26f04c636e2118c76d0ed23a5a117cdcd103908b626986528457103c1ab41798e3e346a070c27b1a4502a62f187ee806f0fb4302880e803f375c7e68fed096237aa00cc0e31959004665380a90e4a007c0998131002218140fd8037144e45ac8c689d08023329c3a88725003e038409981310ce219a411680110cf608c4115817905f231cc82f8019049e0fdc20887e70fca1f840aa822f21921b8447a809912b2074c0ec846f103a00046cd839f1d0e283c254856d064e38ac0f989a2845f1c9400f81331c410066392813102f20be463986770ce20b5c413853503ee19c400880191242132404f8959091d05e6392822f046205e489840e18e4a007c0998751088a417c33a8751088a1c9400f8131194e19dc33880110032209c30f90c903ba027c1e784c9082207ec29a82d720a5007e65387510e4a007c08789f501c219c4334822d045e08c411586e11a1e111489882f893eb1c9421e8ce4803f329c3a8801f13e936361e78d0e81c308b41158e1f0995007e392822d002208c4115801f025e387c2658d0f088a03846c688f50c663bd474d919101ed3a6e31986710032443489985d31d353bd6392812f0cee19c4008801f02f20b5c35980f681c31c9433b86690cf60384071871f1ea933960bc82f893eb04d439247518e4a1d441778ca714ca3bd409886710032363447a913b0ca6026441685d3091d1d4665387250ce219a478a813102661b843a889f5139e02a471049f58cee19a438f89f4944f44cc33486230b56421a3a8c669002208ac0008e1f1e9a1d442738daf08e24a7a3a8c22b000619dc334871f1ea233943a88a269e2b329c77ac6710cd208b411586e11015329e3928f151dea3cf40998ca71d2d3cf682f8ef493eb3cf41318fed1c9627d48054f3d845a3cf27b7c25f1ee93d967d58f6104c63c1a77acef51e2a1c9417a89cf1b193bd600f872505e6004407b8ef49e2b1c9478a81331de93c563928f150eca1db417a822d0456343c09a8f6501c61a9c6c64f658ed61c941798669002219ec00f80f71eab346c682878e9e7b3de47b58e2913eb0a3427e89f49e2b1c940978ef585ea2b9c710d05f1b1933960018e2109fa3d42653c22d04561dac3b4880b9016329c77982691e9931ce116822f0862339251cc73918e528c62068daa89533e1c7d384a91f2d283e5078a3113fe28e2770c5d721913a8631187f29013311479a88089bff1e5c4b485bf22d90e2611c89e087070e241c183f49ba319cc38f4d1b882e483215fc421057d28762d88a1c944318945104d0d82a649f2671c4a919c51bee40986fa823b00ec08e4a13884e284a190c3ff06410c76201831c8fb710843ed4cb387ae40aa1b1c7d706c530562058ef4819707b4065486187fe218247bc63711ed2a4610291c493e7103c4f9430d87e20c32504c2a7240d280e16890c4936b10bc4da43d387a63d92500c39b1dc127ee83991728f8b10bc3e249ef8c7233b440649e98c72278e205842b13bb205c68d89a093af204c63749c38622062c89149b1902a30524cec43107e925f6310895891eb270c8b4899c8ceb20546c640a98cea10f433886750cd21b8440b840b0e4a19dc116822f046208ac1fa84cb05d211140988749015235646598d0d057a26c233ac40b045e08c433a89e90e4a0ba421589ef0856109c33b86710e9219a4116867b04561ec437088f50f323d547bd8263202123d64fd87271e291c964be88f50e4a045c4ee42b98f32) (ReplayFast.packedGroup 6 0x1df68de877d1ab528a63818ac4944b175c70c4a2380ee343a510c20f1639287e1d3895e943b2f5c5d8821b14f928662098cc4942f1e442d7925894232ccc5ac4a078daa0ecc3ea4a0584e2359a4fcc29b05460fd24d6c9ad17b527de2a78c9893e3058c073923693d703bc4e849e58146343a4efc1470049197e20f8bda8283050432f49d9828242ba4e9c6d30fa527463458df9211127362708520938b130c2cc892e937f11642b749bd8a9e151462749b994fa26ce10b8ad8935b1e645d149a78f3209347bd4991818a393a4bfc6d506620ecc78749139ac60092009c2dd0026417a45ec235052117de3139272889f1c740aa444d8a923322224c15119dd05060a08913041a264410989c5089227c4227844d214625cc72889bd0786109c108897f0816111c1748821136628344f544498282244c1068213138a264421585f70c56277c40b913f1e3e27644de8449137117de4d38141122618540f4844f089a17dc4d381411226084c4e2842b042225fc106899103d2205c2058f1f05d21e4c4dc89b305de26f42008305135a108413d88bc934f05044898213138a10ac108897f041a264440b840b05d21e4c65e89b3137a093468c499f8e7e26fa42cc0b90dfa0552407c0b919611cc64099187187d1bce2af87808adb203c01b83e10ada183437987f08893050430c8401060a1e1c1d181531aca112237dc4150f4e268c1a18719047621622bbc7310df511260a08449089e054c2bb42d58902139c66b414182820b544f249998c4a07ac27386371b5e28843068109021a1584012498ba092263a284cd0f05e61a8a22ac6b907ab244437042d58a120b52053c41708aa0f540538e74930b06444c249878122261682f80e981ae03a4012498388be417a49cc8011271244634986911a3522ae246921a8a13170c4ec43db84f60b5a16ac2d51156244c4cf83db20be02e431687d7089211344c8821712fe3af44e986130a1220844f585431315142682f80b905ba1124227844d0b0a3a5c0c086fd1a7614221edc2d512260f6c4e244558092159c6fc8d1a87b708644c842d588aa22ac489899f07b6277c31682dd02920b54224844f13b218442b88905124e19142a2891088ab22ac489899f07b6086c4ef82d58c5a1f5c224897f05ba3eb40a489d90bb6274c16a8d2f08aa14f4479c5d51039029e0538d1a915722ac48948ef8f5623bc65248ab9156267c4798627138e27c2479c8ab133e271410d821912fe0b7482f8fad13e226444e98a2713b211542a189eb0e724182477c5250b5922ae1ed89de8f73189c225458b81f636ba22ac613089211344c28449089e23cc483845487b70f6c4cf444b8c7627421edc91307b6274c225897f0c56112422685450c26417c05c898a8a1320d44778508897b062c0c7845e8897162c1ed85db0896244c4ec82dd20be289c046814901721124227844d0ae2242445189d3097a14242a1853d0dfa27ac4e6810d1d2e121490e84d8889705042258a350c2e2892225c6110c26287a1edcfad0b160f6c3dc42d58892113c226861105a90f6e911862520760b740a483db0c5610d42788449089e27643088571120a249c4888ec687b70504224844b130e22bc51a8a05102e28f43c388ab07b51ee648989991306284430887b907b628623dcc6110c56105c224844f0896275c50b854f0c8a2494493892b121e241441d8cb90ade1e0c68d86fd0f721d624ccc21b12fd162e2c58990932b1e0c027498b8c8a4a44281458b8b162762488c9d3138a3af4911897f0a9e27aa3dec63b0021162e0a0858b13c9176e20b862713fa39d4024818108e61a6c68d458b8b1615ec0a0844908961ef44c58d2f1a52176c264891118e1262e2c587bd0af60504225898b0bb634fc597891118f5262e2c587bd0896262c488c6110892113c22581af0372244450e498b931634fc2678c74931713042628c7a8f7b18443de4917a3a219122c5c141089211344f2899f13e2085c31582190c2225fc4e28ebd13a6162c48b89859d6a140a48bc14113ca150c68489ea8b171124227844b11de23cc48789070b16069c2b841b7849a06da489c14113c912f6224844f089a12f2455c5751206243c5284141923e05021edc5b50f7a0f6c672464f8c66193a442c6d30f991ef63eb844f08961134317879712251dee3188916897b185c229c50308a615c217ec823139d05064e281411f1e3734455861f05fa28b420f8ac11446269c86442fd85fa3e3c4f842fd85fa44342d78e2085fb44342e98e87028322ac0a0898b1b9a0b740a482fd156626142a68a1f0da6112422585c70976239c4428905129215d46f5875885fb22ac0a08f8f145a262c6e6841f1582288c36986210892112c4fb90c912b216bc4ca83bb141e231c445808909790506656898b1b9a1b4c3a5862103d611248118633221a139c3068fad20be0b74853814101ae009417e85df0aca076c332866d218e1dec23886df1f063f243de8fca85fb1d2c21a905502260bf24c5ca291dea26644c58a3693330eec1d789991f8a281a4c5cdcd0b8e28a48118ef513f23eb44c582dd02920fec7c78a3f083e112410a84371332230c7e28905140e1e1c2ba4ef5903e4a22514c8ab14523a6e40f8b66934f22ac2e989950416269a676c04520692b062de8ce49477171c40e48ab915627ac5608a3b1156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17345844bf3a2c216b2530c311226129462e18bae946718443098bc4942f0f143424995932a298246fc7990fb50d8631e8361247a0b8c46f863d06c248f450b8639085648fc1788a8114de205c342913f1e3e203453d839b14e629c43c885c31161285e31e8361247a0b8c46f8a83244218f41b0923f247a29bc50b83c5078629c44e48a72942f237c541863d06c248f491f82f1150229bc506897710761c9c36a87570ea6150c2a486fd14f2207431185d502aa36bc821911691bf18f41b0923d05c6237a4dcc7871635237e10883610c7a48f458782f11642153c4dc8b230c721a1440b913f11be2c4c1268f6a91631e1c1829231116228ca4dcc211161e0bc4590854f0c5a28344bc88b70af33b1c58d436186c215e41718eac8af30d8417189b9142e28641b0827f204607ac53a8a79150229ec2a182dd20be40dc0a4815d017203545388025075e1e1c5288a830c7210c42bc9131121a0c0c41f915c93730d84171821b142e0d8413f902303d62ed45d78bad0a9e0b7482f9037029202e45c5878714a22edc218913108c2433476f45798322170c308872f0af2156422d89b910392946308863d0fea18b44138ec71d2e249c37e8f0a942f0b9c1b049bd8a7a4302281c18d00490dae2e6924c86c30dac28183608913122426b48fd9d8e24a41d988fc93671e1c451ce510f320e8c4324361a0462aac53d8a7914de170c2fb8aa3150248841b08a828a070dac811863d042e140c81b88a28a07085c1b590230c7a140c451cacb15aa15142fb8aa322222b7c3168a0d12f222dc7638ad68a070dac81189f120be176c2fb8aa301aa140c5be8bcd178a2f2c316872d8e5a2832281c5450a062f545e98b7f0e4e283479b89768a07151416e815d004a06440a489b30a062e645ba862d0bd317a4506450385ba057428180248d5b175435645038c2615140c8905f01720b740ae81490f0e12344de8909120a228c4938ec70bde141c28186fd08b6346c40e85d5137631ac52584da937b170c309872f0af2156422d88f3243526ce2a28be1170a2e5c212863713651ab601289bb1ff50dae756903720460dac55589bd14f629e45378a7107f2170c1d787870d5a0b7455481491502150c4af88c31192241472646ad9d5a0dac4de8a7b0b8629bc20e8a71204629e450c922115063fbc3c8879914e6064c16e905f0292057406a80250c6e123435685a90a7a175453b49bd86d629d24dcc5d5091216921b5cead206e086c756836b176e18e48118bad0c2615145d78a1917160b7482f85db02ba035401281910b861e1c24683b3029226e42d285a90ab21e442b98b3f0fa126e65d685d503b6455c5d5436ba046086c5d686130a8a2ebc5bc8a19084a18dc1b58b8b05ba417c0a4815d01aa00940c889b3891a1ab63168ec70f0e24944939029120a1fec8cd872e86d718dc3168a192076088c77d85fb01aa00940c8848d0b5a285c90d4361941a150c92642278f320dac728421d943a208c5eb813f946a016650e840b0c4e04fc81d906505ba02e40a480591e4a1e4c37e821d24e62e8c5b68e6f1725087602c8585143a189c792813f207629f410e8227139e1a92113ca1d14fa04fc02c8923043b16143138f250d3240ec3c7877505ba102c3c9818520ca07ac457821d08520fb416683611365087608183f5085626e202cc13f143a0b740ae862720ca33bc21383c31a260874074818f1cd2465412883ef06261bac02c421d94fa2874205813f0c4e40ec832882310421ab467784270786429c10e82dd02ba052405c81eb0aaa26f405780b121361594306862914a2317460d8bf318aa31341d982350f0e1c0c1134a5194a22f645b691ed17262f3c5e3864507661e1c3818e67124d344e50e86ad10420bea677ca1d1042205c41189b914f933962aa80af07ea28860c2814b1a3619946e849b997ae26ce9128bd914422f3c396c54f0bd11ab650e8821102e04fc16e815d214e189c832903b03d6035401286ad084e0f0c1718d01055a4644848901f0ef21d24090891117b22f6c5c08b930e4e49ba356ca1d027e189c40b882320760b8c5eb922517b62e8c5c089c917250e66213909b23aa111a09fc627143a04fc4108a7d136644ec5eb413fa14e0b743138a1d20ca07ac2058a7d19de339479285850d323cc41a383cb084e26e445786530d5a236c8ea872d212204fc3ba91a1073133be3768ce5943a29f441189b317ad33162f182a09443489c5ed49f780763c321b8c01d027e0dc24dec9f7137a317210ed039043a346a50eca7d143a28845d84a1d943a2b9c662905f01720b740a48a1d14fa2ec410a8bd916da2b647e28b93179e1e1c1d789cb0e062f1c16e815d03d6187c3198ee1139e139c306881d014e3ae42b2854d0da61c5c3ee866d0dbe3fa2662ca1d0c3e29f470d8bb1042a2f6456c8fc517262f3c1fc83af1962197c21b88c510723b8440e86d318f532c640a86ec995b207c7be4c998f160d0c33b8d8719d6120c8a880650a6239d427787e098f7171c3c387d498eb171c3c386d3242931c63908791189f094472e4c498e06412a60fc017091d2d6644783d29667223c1fc841d04f641448a54ac181ce0092528c6110c263122224c5c9089128fe0618703052d1c0638c870f00651b4636887010eb128f661c8799183d28de68987fa946b29f4516c2111639) (ReplayFast.packedGroup 6 0x22ce30988b711662b4a2e2c62d042e0e642e2836115023a4453645c58c5a0dac3098a650b8a1b2e2a18a0d0e4e25dc4bc883b116e1d5436586448b8b15841b58a6520be189c212862d08120e6430985c517e614f440e84810c6e0dc4390911f020a1ff44ba88390a4e2e9c1d587990fa21e0c3f98da70e3d149e16e840903d6109c2f3832f22890dc631b848120be033c53282dd214e10240f5906118da406c2ed87e1004a004c09684d906e22444213871f0a4d2fce2e284250c5a18f46b1864517e62e9a1b5c39906d62b7c316861315ba150c6c38a0c86d708341b54e918a861d8a1b5c61316422c8c2a18a0d0c5a0daa745cacb042e29ba245c20d161d0e662b088210c7a0e6478791ef06c226344f78f7d0c4e3a5c2c2905f01621c44385833f8c6e220c863860d1e1a19dc2458e90813747bc82f88211efa02bc00a90a71d2e102c213844701361da419f880a8733158441082171e1e47bc54191e30b0a1e0c1cc8a7307563a2c7284399904247bc74b871120be3df405782dd0b0a07ac20583989e1f0bd42b04ef38b9619123fbc62d249a1fda735c4250fae462a6a7c627138d352606191d29a5f08345904c5594162dda361c6c315f92cbe5bd845b16fd2bb66a4877293ab1734565499f8a86151452a47c5979615245dc45618ac21f1410c8ad492a701244a942278846089a3e2c4f10f8920267788808930b267c75d418d831a26122f3c4270bcd24563108ee091f3131459747c780ca275215cc421057111ee319847a8f8b23e42b082190c86190431e8ead02322b2c313841715da0b74532905f083a2b5c56f8149159202e41fd8cdb04f62b3c2d3897312f2223c14b86fd216a39aa35fcc6d03f61afc3e347b7883a107c5c347818292353a3bbc8130aee104478683430bf61fb4388839313461e022b0c8f90ac2207429e8bac8ac304647798ead214e0b742b084810c6e105c2c28e97122a424433f839322321f143bb45618902176c31b905f019e189c0f58d2f021a004c09688f508be13642b08767122231543db8d1a9a5f1d946364c998c6e34ba48ace970e161c4431389150b0a18dc2ed8c989e1b10441a187ee9de723e475acbad0a862ed20c4c8271d2e161434c871f0ce61bd40c44dfd88221e343f647558e061d526d5c6d308b612fa47cc8f904323ab408c8ad50c262b2c82f8a6515922bb456f862d083a18f466d8acf0b4e361e4bc88b7235e191266dc3a71ca2409c6524aed95962bb45678a65159209ec1fd905f01722b5466d83a71026329456e88c30e0637f2652c3fb12bd2bde465895e90e7100c0f4830510e523e647c81191d5a18f482f8aed20f62bdc5bc8bad176e184c212864517e7249481485a78c6e1ff43fd87210f22418422f81950ac22fcc2d34aed94ca417c20b863703d610bc65280cb020a36ac8a248f995da3ab431e8ad12476189c82f8a6516f22eb45db80b9019e2d942e6861319b6204c5da87031b0e19142f7850711f221e444b894711c21d541ff87211716418447a4d87924e24ac43c883b0a0e1d5456284e10e4233645d54cdba0be033c53286271d2e161434c8cdb0e3e13b439f867f11ea043480c4cdba2721e846c34aeda3fa373c66d8aec9b9f2e6c6b1c5cd141718b45054cdb8c5a39444bc88b715ee1912293c6370c4e346c48888830c0e149c6b185ac910718dc44149b199b61b7a404d11f13611ec6213928486bf18e41af880883f712040fd87b08dbf244436f47b1890218dc63689551276373a2d4ce970c4e3bca19cc4811d6908f63d885a88473101c153829b06721fb41fa823d0472424a19cc2a705360ce48c44f0b890e1b826fbc8051bed3bce1f687008eb71bc435b875b0e910ce619c87ec9d6b17546f5499f8856267a72ed0910fd9094e1298e5c890f121c35c85a89d0f18e46524deb89ba135c34a90d891df12040fd88ef1bd53886240893b03f636bc31b8e209cd339ec68f4e67a2320b7272ec7ad07291ec62af87b09c9f0a0405b495392a6159c3f94e4d8c6e32943d58c1b135d38864aa853513fa373c35b84d891df18dc4aa85350a6624ec2d688ef0f5a373a6f5c6370a6a24ec88385ac92ab120441646f783d618dc29a882d0dee080c88c85ad0d7e2552621c00f0aa130060018c011b8209847ab4c0184d6310a3bfcf650efe099c1368ef2940b30045028dcb04d23d82622c003188a09b412f8f68988b3e441318f5686730ce41fa477f9ede3d32304c6090efd0cbe0f6908a816b0cbc78e8c4504aa3cd405a4dd19bf2421a6e7c6f70e91373686e811502e11dfe3bf83f48d1b101c14d868c9b0f15dc4d180330e6a30aa634c5d518d112b625c84ad1b9d06d63a181b49acf18e47e74d6594c619a26b1c6b921512a46235869f1521250e24089429ab7107c20d8ba89a871aec2d44a8b8c46233a292c5250b01298e0f68d428b8b2b742e28bd2949f1be467a47778eee16b2063c0c714c6293c0a68a8a9a7f163c6fc82b2933b09fc4ce4207882600945608163040d34ee5508fe49a5f24ec2d64cef8322063467748ef8c7223ba694c70f0cfe346a689c197032a009261ac54f0a8a30d2677cac120bd04863d687a5024128165028c0098d741b467192951f6531763808d1a98ab154c2d6400d801a05c473a4c4d9d22486a60dc55f2279140e0c88502958303545604b098b86)) (q (ReplayFast.packedGroup 6 0x24f610c8bac917322e449e809b17960dc41de86d51bfe268621282e916f924f604d8b2f178d24ee28b817b127922e610c809b06e20bd45d6432d813624ea065c83f065900360df873501960e4c84d8105001a0a22398c4170c4e204c39c87310fe244e43ba83930d8a14d43a8c12f20bd19c62bb8813198a1c443f845078612089204dc219013513ce1df82f68137085c6b1809b165e18f44d0811916ca2ec42dd82dd20be052405c8671175e176c2ee84f3176a3ad43818f1489e7189c2dd862b03d6184c2bb88131e1a161474b8d531aaa3f1c33087830dfa413c27985068ce3358c4d0811920be02e45978bb10b762d945c58671176a3ad438188b3114e2254710467182322cbc5d885bb013618f440985851d2e1a6433888b9079217747d045078c26191449388790a0e138431d873922721d4429849a181362cbc2158edd1e3e083452b83bd0d0a0bd41df89a09dbb2cbc04d8edd0b7618ac3dc820d0c2618f452b88d316220ffc17482f5161e2c8413d85430e0608d483586449e3f205c62f4edd8f723c8a6b1cd630232299453a4d639ac6026a4d0c20d0c263c8c5898b210c5616ec3cd85430daa26843224d63954608341778a568cdf0a6c33748b9876a2e2a39ec2851acd026e10c809a87330f74194409b842e0e6404d8a7482e3446486a817081370e6404d82171505026e1cc873d042e2cbc02c85bb1ac62cbc02c809b20be189c2048555015e02e42dd81eb150229b42a18703116625e444a851714e6179c45c8a708137417c9078db105ba2cbc02c81eb0c7a20842c285dd214220842dd819b01363b740bd8a729ac717dc31686131502150c3228925205228341718a6e927b1e7449e4a87974e2834543473da3de0e6678f83991ac62cbc5328be1244a150c3098bdb0b761914495883b0e7a2dca792cb091255358e6b18f1f165e18b43098bb50a862ec42dd8645124a24ac814883b141a2de4172873d16c938861ff83b1046a3c9c14980b907ba38826b1cf1f1e4a18b43098b2f1e5e150c6b185bb0c8a24948148a0d0a2e0ba45bb4d63965e184c79785431ac53cbe5d38bd90a2e1e740bd897520d20d745e94f2587323c7c5978a650c5a184c79285431e5e16ec32289252052283417485430c261914495883b0e7a2d7a797c5430c5a2db4381873b05d22e02792ca6505d22f642dd8b71170a10940f5879712d20ef44b98975111e20e43e8905f0f0602e468d86fd02063c9c2f38b969ac7358c5d148b987fe40944b4439987322cbc9128f1f1e46184c2dd820d1642150c32289252052283445c8b0e9e3f2cbc17a8f25176242545db82ed0b76184c78f897312f2241445b86450a7a2074313905f05ba033c7978485021a14d479bc75f0eca3a5a797c14911ea2ebc8758b8a9e4b0bd408c4edb8bba3b6a5f9c51717e53c8e1068b1c9ccf429c7334f1f99862de2690c79b17512fce6618b76965f062456a8219165e06245d64b2f83122cbc1b849a19a4224a20c4c18917e63ab24a7c94f158906663908e86831306640c486390e8e26820c4c1990312184c56f8bf306c2290c2a28211157610243138555050a46bc2938a0b159d2fce0cc8bf305ca06245648add1e46417c05c8f1e9e4706245648abb018a3c7e8d78f1d8e06150c78ac8b3129e2a92787c69b0d3e48d26e7c1531e4523be5319144831306246e788ef1d59373e6e781890d960d8410b854323de3ab454186130332358c539905f214e03cc14285269b9f06240cc82eb1d59359e21690f4831308640c4496588b62e322b0c3fb16c106260c48b2f1736359c30981990b9a0eac2b08bb50a86373c5db82e508c21d1c4ea8b6520be1e4440e870301721b4c45989650fa515860cc8b2f0312184c2b08dcf18ee2eda2b0c1990a7a15845d54e91865e05c20c4c219031138868738e748313359c5978e210e96066431e81889c432cbc0cc82ed1769369e083810b0049062621681eb219a0b940c44d878e8e27526b3cb2f023131564098d6697e70bb40cc4ae587622b92597c2e903312c2641d8aa495a7150c39e49e38e4227560878c6c917317342a186130c5a1914495883b05ca2c3439ec70315490c86450888f064222e22b0c10f0e7a31b21ccc20d164506662b081991a9e0e6449dcad5041a2c621ccc56103320e64477cd4f23dd0e660cc856107322b2c1068d4f161d0e660cc85610c7a0e644e382f50c4e0bbc4698abb15ba46bc3aac403018a0dae381836a8def251c2e2cac510390e660cc86390ac208344e382f5134244fc31382ef16421c845898b0d0a861d5481681fa86d7150c459889511c107ee21081fa83330dac1cc819916f90e661b58bcc83330dac0cc837194f2085c56a41fb849a46920ccc19906d62b520ccc56106d6083458c84091e1e2f2c5068977113a429c16e905f14ca2da407080fb06e21f1424081fb18da24ec4f181050dee23bc710852702c206621b8ca0d12f222dc3168ec717890dae1b58b8706d63a2c1b58acb0ac20e641b58b85041a2c3c5328b5f0e06417c05c85430c5a184c4ea8c550c8a249c43c85050a4e2cbc082837086d7171456f862d0b8a0e641b5836115923a44365c63d22222a021b5c62d06d6184c53286cb0b8a0e6456e45c58b8a085c541839917c215841b58a6516e61c0c82f80b90a862c24459894f0eaa2b1439083711039) (q (ReplayFast.packedGroup 6 0x1ee2b6841d1e5e00b41c9827b0e02186c062831d1852031403d8c5a8e031c041fc83af194a230442a8ba48e032d746148627082e080c1ce8c5b029226c4380456d9e5e00b41c9856d0f762dbc062827b07fa186c20e8b9508220c2c1e08e13118621b44478ccc8f772dbc30d841d04f603145ef831d8fae0c747b083fd03d221b459981f88adb3cbc5b7856d0eef2c7c81b8b948adb2c7c82f80b904f60fe41d78ca50eee230a0c3c8130c7644e40c381f70a6a1b142b64393970631f440983930f762dbc52d81b51026104465288c3118a223c41c8b1f018a412c37e87ed0f062e945e890fb17ad1eee5ca881318fa0e4c64d8b6f163e03143dd88c3074a32923ddc27b0eef223c45e43938c4e40dc20b8e970406161482f8b6f174a2e5437e81490f0602e43dd41b5902606d43bb41bf8aee204c0df91370f520e4a3e0c7110f1d00b60168bc88d870434012402d976600b47978bdd0d860b941dc86c314ca1f024a0cb2b166a2386393882f91be22923e7c3fd1d5d1f0620f8b83163e1c9c1fe843713fe23044638bd7205220ec3fc904d0f2214fc4a08bbe8df7107c8b846c397ba1fd437d86c319360ee420f8437118e20ec5b787030daa27fc562875317ae278c5df46ff8fba34c237dc6fb083e417c81b80b917062dbc5ca83fb0e06008c8b188e08df7326c20f8b8316de2c7c3938703018a2384446888f2052230c4a387f90f82283a361d0370d4b209c352456b8cc21a743488d38805b00b45d94507880241da1c2c401108e1e1c7884369908e2bec686428b94960fdc7c142838506325a139c1db1b510896046802483330fe4447882f06363a32016cbdd070a2f7c172802c80f71bfc8318846805b2e0c79786c3033230741fe861b05162e945ca83a7143e230446188c7118a21a4436888910721b54126827304ee00b403d822517ae02d45e883690ad607e4283879112822a445938bbe8ad702e40f986fb0dce3a721b4c14902ce07e405c82810e46140c08690d0844b0e9c3cd83690fa61f3c18485b50449141e1d383690ad6141c3e746fb8132175424089411bd61e9c37d494181321754240894119b132fe2ea8942983b2e0c31d83fd172a0ee436a83c10dde03fc4af8bd117ae1e4446285b523cd06660cc8b8307fa20a446188a1174a2f4437fc1530e0106665c183fd1052230c463886d120a20ec5e888471a1a1bfc0cc8bd697db2a44593c6e708b63d8a361ca65163d03fe217909901fe1b0c4084385870a2f724d8c8a11ec1263e46586f7875e283a1c2c98f1e5e1bdc5ef81f10cce1c0c06283fd0c3641f45938b9508220e141dc89b1141e07e447881490782380c185868f0fba38c21c2c4610e8e043c38180c508620ff430d88c3118e21b4447883b03f23844562814904f22efc170810b190e33ac87291a3070a1a3a593c703018a0ebc4d8884b17a126c6438886d1126230c70883d9141d1bde37b8b5d17ee189c82f82dd20761c0c05c8149183a3a5462d46f7886218ec37b8b270c4e417c16e903b0bb6289c5f28bf102160ebc5f689b10da6116c2e38f8303b63f0237bc6f7163d32ae1fd8e128def1c0c2308747021e10c482f82dd1956289c447810b0ded32ae0f5862720be0b7481d841701720574708827907ea0b848c79178931f263c1fe81f10cce2e0c06287032096223c461841d1c25263e58f8f2f0c4e417c81d80b916de2e0c5ca83fb0e06412c44788c310511eee8258e8f131d1c8e0af816700491c063c3898e8de7189c81d86a59d2e1a942c2467d8e7e19f44d789a30de50a061408e088df71e8437d8701197d13b6276901c8dff1b546aa46af8baa32aa271c3530fba1eea13ec4e30e461bfc13e86ae9e7b208c5b3490b8c3e242a797cadb123e254a778ce3f09863efa71cc45b1c7132c63c487d492a7254c5738ada92a72b6c4a98f2e94ab185c822495392a62b424b7cef10ac9254e56a8f3d14aa32c41b986210826080c7b4881d12a62b5c3698a430a8e116c3738fba8f7f25a44b787be9ed32b7c20f86210826080c0a48d23143a2b5c30b8e1d0f063402658ccb106e53cf656e8ad115aa3e3c79e82e515953cf679e86fd082a187c5158783219216bc7b483fd15be0ee44af89ff118a2b6441c89ab1d461f527b4cab315753cf630f8ab315760ff456f83b913fe3cf44af48ed8a8e23b27b2c8cb19493d567aa88e09e5f3cbc56a4a55a24a2952797cadd15b63cbc5684f518c2e3572797c61f1e5e2b241dc870307f6107c7a88a0e9ec3230c6524af787f20ebc57b4f55a2c632927a8c9ff1e7b231c56c883b13561712797cf8f15bd23de20888f69e3f417c37e80b91c21333666681f89e2b1cc491d48df92ee22744ba88ad11bd2bde57b897a9dcf1e5c5614edd87ca0a142aa4eb5881e1e7c0b0845f21fd337e3eb855b19bd297e3c88a5e92a32a944a88f269bfb10047734d638a6e14d427784850fc11efe2da9074865f0cbc22f810b82161d1c3df48ed8e7617944764cd99bd633626aac75309fa4132349c4150e321a4c3f944af9f763f842578de4998b0f3c6b383cc94c309fc2168a60996707ac209899c801b3a5c3888aa90c4e15dc20b81eb085e06fc338800c927b026c49e832d91721ee419641bf902615dc7868661037d1cd63c88cb287271e8c2f183931bf906fe39a81be9173026c5e6809b1172) (ReplayFast.packedGroup 6 0x1b54205879306161bfc49c842700c612f488f8e59123633d400586f9048a33dc2f344bd9e8e401c6ac86a30e06179c62984e923b9018e1858427078a08cc25e8e5919ea39ec37c80630bcd12f67d2900704d60a346f981331c8d10e60c18729097a10e438b873597c623845f347179706060c1ba843d087212f4342840b0e4e1cd43118e990e2d1cd607c818308161cd48be88bd08062f2442c888d1cfa2e9239ac1eb05ba1cd482f4717905e1c5a21cc43916dd1c3631181548873060c20580f90d0a10e425e870d17f22cac11a86d507661fb460186231d32000c77e86e7223a0b547808c070e9a1e5c77f90591e091fb68cb8895107a212c602470d8306102c07c86850872109c25e870d0c463a643f6882f87662e523f6c7270e2f2e5411a86d511e11c3613d8727084a45f433acb1f080619cc4468859179112f60c1868517bd10e67d684bc87bb05b43818be3105e2f9a0b6cc03105e309207cc18305d203e2082c10f0c6e0f7207cc18301f205b42058445087204145ef8cbd174a2e0c36a824d0cea188c85c89c70e2e067468e8ccf1d9119d60c180f910ce05b4222810517be2e0c5d2824d0daa10e465e840b0e1a19d44c287ed0d223dd20b6c68517be04165d288e1170503e6433818308160efc342893901f22b845f188d317ee1c9c82f8527020a266207cc1830816219c1df830b084e111c37f897b0c46055475e83bf0616109c06f868f01f205b4931801705b525ee0c1840b10ce24e41df830b084e111c37f897b15b526661de926c92f72f2438183bd0daa3e8a49cc3bf061647c437090f70d72284a433c18305d2060c4338ebd11a6060c433862308163a645ca862306ea112c2228bdf12720ed411a86d51dfa44747808727170524e657182350daa0ecc39388f19dfa4474780486790ce0ba40c148d592224362433c86716de2e545c18bc917be0ffc13d87030e4e08d4149888f128e385a45ecb2b16622d748af8b3490d3223c4a3875290cf49d40c1432384f60b5c07d9015064521960a987871616343242cc4031e31060e0c18bb290ab302c1268c288f770ef436a8dfe8eef16fc183473f9ad2077a39aca21019e0fd4395c2890206407a25ec1eb05ba417c3a884bd144e04cc395848d20c2326403c810523791cae16e905f0bb61d4425e8a27026607942ec84850a6a447426c46738fae40a444c807d0e6a1fe20bcc67302f11ca622283748e1b10ac40b84110c763aec33a880d0e7e1fb442f871e8e0b005c0058cc6865f23544bb418397ba060c19784350ccd0f762738557065318342af86808307060c19792388333104454941838332060c21a802d065e326c5ef883106522e941ee8b950c46043c52d8a0f0df6231c5eb883b0aae36bc39087410e8a2efc46786d7217d0f7658f839d060a283c46188a11b9e2f42194c18317be20c456d8199086a00b41978b1f0c46326c0878329172a0f041858db70f1a1e2c340855707720ae2194c3ad046a008c461888f11421acc1ee832902a62f42359ce8d10b20a42162c43712be107c6054199830610d40168623065e326c5c1827b03322e545e886b317ae0b1446088311c251ace208827b17be1c9c4188435196e25d44bb897b1072227446582c1086e2f7c41387ef0f2e16d43c182670f9906665c1827b17be20c48be8435005a326c0cc8bd7058a230441442c597062f7c3938831205222643fe82c50c5203ec1e9c4e70d65066613d87d70c5e32dc228897312f6223c4658437033221641e94183886a00b42b481828e03343467985068deb16f44e946b394c619f631b85572266202424686f48a43104431c862309ce02545318109021a146401281550a3a0dbc024870d009619f44d18c2b10221f748eb40958c72188c27386b32266298c50a848d0a3214841b789af1346157c04a92508ad318ec08785688deb14640aa436d81c6139c4cc836c865f105c1ab832f17911bc638b8a8a8ad31d1c35945018a7e1402197cbdd16de10d4278802d034a15a457783fb0e060cbc8678437118e20ec378820b158a433c21b88c120522cd45ae8b430f32229437d87f91656278c5aa46f1865e10d4413870307f613c401685691d2e161434c871f0de2069457790cf086e231c41d8ac5118240a45ef8ba5177e1bec4528bd713aa2e0a197c43509e200b491c843509e200b438183fb034a15a4577841711e210dc46188c7111e20ec5628bbf05ba417c05c85f9052e2e0c13c8431065d15a65b78bdd0e0615a421a882709e200b40d283bb247607ac20b8e970b0a0b7482f87830d32052405c871f0bf2272c37a8b831ace2e522b4cbdd16de1c0c21a84f1005a06941058b1f03d6189c20b905f077602e42fc8b8308c2433422a8bd70e02359c3d485690b7e3ad414388cf0d3a177412881331b511c0682f80b905ba05245ca8e9517a117e61fd8f548b3f24e4406456d882e464a1c9c09915fd0c7601682f300f50c1e3cb886519850ae61fd831c8543077c2cf81e6845315dc1508fcf0bf2017203dc02d05da01ec5c141b7a0920cc203dcb6f1e5e00b42b6807b07262f7c3bb8ba507721c042bd80c504f60ff43cc8ca51182230c43482b906c6223c1148309060e1cac394904b0e0a050443382bf229e06da380c3fd063b27fc5eb407b8ada3cbc016839300f62fdc5f3839d060a0fe415c88c112bd)))) (q (q (ReplayFast.packedGroup 6 0x1b54126847f0baa3d9a23fcbed10390506492892b116e09f4445883b028111de2c88119175e2c5430a89c10c7a253409385430c8a249449588b7205209f4445883b141a2edc3778b9b0283157402bc6d10d9e050446e8057103a11dc24085d51fa1015e369845b1b5612ec02b847e8abb1e142ae879506121aaa4a6c0950a4219f407d8bb716ca0f6e39383da87a704242994365890202646d784d7021a04241b240958c6e188c04a83d28673026419c82d4906b1bbc591467d8a4220d22cbc6371e55164681b822b165d11760af8b7480571174015857089db22cc4bc436588d200921a7c14905b71754933415f92f6262481b815f05ea0a0e587821114dd057e81b8999161e084453782ef206e2c3c5af8403042229bc1e28685170e18b430a8b85080a2dfc0af8b7706161e4c37f86d505062e043cb855b05b6150c5be8ea10e521e0c22c894d0f990b6e322892b125220ec41c87590f9a1c0c3c18ea116f90a0e2029037161e084453783c50f260c2c37f84270c2a1a145c3822303263384426873f23f6459c16d86c70f22059c00a808d0d5a079440e85970b2215243fb872119ba13b4467415f96fe2e1c3168615170a18f47288a0b12e625d42a1854910da41a45be8b7b0c4602641418b811fbe05dc25e81df0172057c0b38c8702aa0d9436142838132088c33e85d5021a042439181e684770c2c31d80ff0f221f343c1834f050608ec2f149af8616064c39f498992f62de410989889333170c5bf4989a06e2c3a477c4e70c6e23ba4bdcb7512f62b2c745832d1d7a122a4c2c2db24c525ee7568953127a2b2a4a9c63d128308ac91d48d3882231ba45ec543141522b61d48cf0912b1e5c51e487f8e2634ac3c182b890d31e6c54a48678b862ce242cc3ab19f921561268f70907b1e5c41e48498b721e5c3fb48458c5a1c9c3818ef8907b1c9c2a187f6906b188c38e8198905f1e0c18347ed8a9e151458147df807244aa3edc783137d1dfe182842110fd1d3604981d713bd09a61348e548e73062c86a45ab8b5604d2361ce090d8604d239ac6e71f550db6312836c8bcf129c2f3471787c63a2237cc00f0016068a33bcdc703723a9233ac661048512b633a8267895a099c1388db8895b3dcc1328df0894f129c25684ae894f129c25984b51ba519d67d18dc704d23d6a250cde5238e12846ec45e79312378a2d6c0750335169e5b782351729167e7838fab0efe09bc12c80691b9513a609e90f0806f0b6c1c7402d8bfe18142cf8036801b0034177802c80c740f4437402d805a0694031923a891302342ea8488897b07e40a4844f83c6077c04c85d8889318dc28185ac887325dc44e8975115a1f6a03dcfdd1f96432c7f5402d80f600b21fbc50707bb399463d402d801a0bbc179802c858b039423c407b8c460034072844e80c72994006c07b00c6488c5d9806300f6488c006841113ae0d5c5ef923b1a561e2c3c687830e26107c1ee831d05890f76031807b2446003420889d706ae2f7c91d8d2b0f161e341ee831d16a90f76006841100f60d5c0318b4f083e34ac3c183638f2e16d44b4897510720ee43e8431d8446351433b90610a310b160f48bd117ae186415cc62f037f16d42ad896919be25cc2708905137e477203dcb6f00c60bd403d41878e72061a03dcbb3001a06fc0d2903700f506fe91d81bf12a60b1415c827b0c4e0fec006831d118240a46618eb5174a2f5c830872106c50ae6031873117bd06fe162923b037e018c0068af907ba346c3c6878b0572189c33b90611d690f764a9831d1186223c13d8f1e87931044642431d87f60eec4af41bf80c600340df8bde83f740bc0fd400d96de018c17a8b95001a0b1603182ed1705060e30c83691a1a156c05c8903139a20d2006c00d03062eca144ca630a31060e58f8bd102a61e1c1d7816d836e329203dc07b024d03e6632851f07ee2032006c06305ea00347d681a517920c745d9400d80c60bd491d905f019e0b7400683c90ada105c0f5806305da26dc099818501f210cc1fa8289020619ac74b82570eda343a07ccf1500c5003603182f500c60bb491d800d17d2304c11a8bff04f60ffc03189b705ba417c3c1814901723cea006d23b15f2018c20b800d20be0d5c4a98bdf0fea107c5b78b9507f60b146cc88c111862f5c81489050b4e2f442f285ed08910036409800c80c7018c5ee40a18baa137a031c18305d2060c21c80f9078a1a14031816d01422e0a0b6c73517ed02860c1843901f20f1434280a10e4e2f7a050c063030603e421c83c50d0a1b5425e9037128205b4311840309d21b9c88e80990bce1ca40aa80a1025e14d20b6c6d502da0f7443488588bcf1b9c37e911306460b5465744e98daa2ab45d244bd985221541d48aad223a2112031cb8316de12f4393827b01f210e40c183c50d0a109c20587931a2240dc8be830b0dfe24e436a806309d21a8c394867489d30c2c21383c51e8e33dc72c8a4f0bcd12f607c843903060f14342840b0f260c2c37f8939206e2d7462d86d50c3212f427486f90d461c5c3818c530e53139c8ee471788061b5413d8293112a20f438b80b9018a147c629471783f239140a4868e8df33d143a6800289d313a43908233069e1f7c12f826b0df21c0c3a68c5302aa04cc6f246f99ee621246f844e99f461d347c844bd830603e421c83c50d0a) (q (ReplayFast.packedGroup 6 0x241441d854316d21c1c37e8e168da31b4476347078c461fcc3ed87288de315a486f46ef863210ac3428817078a317c04d82e923dd0ca631b832920311b7638185431e4a1912368d22d0eb11b3e3058d2c889f0f1422746c7811a27846b446bf8c4e3a5c3858f0c8d572eb41748a788cfb39445ea426b84d637dc6e5426b84d63034783426b84d620147a64663861633fc391834983de1cf2055c34901550d4e3cd8ace820f2cbc2dc835281a70a1408384eb01a602da2f4c10f1b5d173e33086630de116ee312870711e90b566d782d905a916961688251122507d60fa82450cc2233a2c5c63709ce359229cc78b0d0113be24f8fd889ab47c44ed443980e6468a1e4c57b0f662bcc31e85dd1e7240121d3c30b080a0b3c931423d933e1fb45264189847a169204dc04b08ba026c0c483a70c7a0f2491f82f515be10944b48979116e18ac2dc8abb0c2a191456e854315aa188c31e923f12ea41a41d3857b15ae3f7c0bb843906160efc931884d05de36dc363893288732b7c21289690f2e1c9c21c8ace8793062404d8adf084a25a44bc88b712ea41a43cb85b9074e18ac2bd863d20be0b742ee8ad7029218442ad87bf1c3a3b1c2c484590f0611d424985851a362074410810309aa2b74293875b0e4e1ecc7ff43a782320b740a48ead14ca18f44a08adf15a228cc56b8ac9084a25a470e827b07f6336c4b9878313fe2b3c44785851a360e6c18583c88313026c0c485b90af610ac31e881713da32f42ee8855159d06262dc862b0af618f4756811915a225045198ad50bba062456e83a718fa2b3a1d3c3a710260d1c7d041898a861914493905f14ca223c05c8c491591026e04d81891172488c0c488b9013616ec10684ef06160efc31185391d7a0bbc6db8b23077a20ba29cc189013613bc45c821723de0504293906705ba109453d8103029218446eb8e1c89df22e404d820d02f63af45908b23162610944b487970e4e10e20bdc57b0f6606742dd82170c7a0504539879702f63b6a0c4c09b0f7a24f204dc2190c7a3ab44a0809b1759049e20287b081b718ec29c404b824e012c06d818905ea40dc51a434f9e462b620c4d22306a5036e025812701b6117206fcebd00b1036e5ec813f01b62f1c27780df05de2db206fc3c50a861c0c81b8b1d0eaa18fc39d868517b5036e5ec813f1d7a2c741068ad905de2db4202813f1d7a2c74201827b078a18540f4868523da48945ed84510e4e283418182d712e625e407d886d116e19142a48bbd190e02e406f878103f1012e093845d0096036c17a836109e2062440d83c5080a40dc41080f50f2606d41088a6d14e603141d48e36836b184c52b8b230fb22c4c2a28a0a81b706d417784f103120f1434280db02ca09f4316834f16e22dac2a185e8869f13c40c483c50d0a036c0b2827d084a18b43098405108a03142018bd30b860d3c5d38193135e21340a48791146e07e21a7c4f10312184c7288a0b12e614f4436881d069e07e213ecbe116e62f542e18754836b13c40c483c506c206d4342827c85b70844591427d8b22150c0b28211244229b43b18a82836b13c481b818882cb2c345918b21084a211206dc22302ca3bec06780db08be140c04681de8097049c22e81b50b9e012c17a8bcb142e2f345068979116e2f343168a3304fa3d4c322427d878a1f1416d85d50132162c13e404b85ea012a0fdc42503f639fa025c405078a012a2e7c5cf14f2084481b8b188b9f488c1b082fa8b232ac4540458b8302322a112c0930449012e27382230c46025408681090a320094391851d0126012c0ef81e7069a0fc42c944bb8b862f4a0dac12708ba06d49118b2e836b06d45978ebd0c46271c2ae84bb05de020a2aecd2f15b912ee13d8e270c5a2cbc39382d701f602520dad1ef06c22cbc6a781410c5a06d45408a7b141a25dc4bc889d116e3b1c2a48a7714da162c07041b58c5a18f410b91110e5a2b5a0a0ca83042e2b7a093c0a5028206d425d84ef0426049a277c09b15b112ee0528bb0836b02940a08bc6814b13bc0a0805708ba06d425d91b104262c6c59182f3042618b420e8b2f014a0fec66d8b130326384c46088c9205222dc73f8ec70e4232fc50d44ef8282015c5d6863d14a212ec58a923d09de148406282f316c9148631e923d175e2eb4597852114362eac22d8ef08a4312042ea809909ba390c64586dd108113be31e923d175e2eb459782230086024c04c808d004a286c2368bab09de042422d86d90ee61d847dd44bba06e2cba23fc27b17390066312801901c637420a0c14100ad0c261098b1c828305045d8821306122c7223bc41113ad0d962ea8364863b170c5b541418c7a1044695878d0f16050418e894087b718543088b1a86a724f456c43098456050213ec4810d7e026426b810d021211f4391835282833ab42e791b080af11748fc84770432084c02b8ad9024f40dc58e405788ee084c10c8057164240dc56e405788ee084c31e85910232266c58d86110b860f6c0938543028219142f885f30c5a2c8c3778b1300ae11fc5864057874e107413d83fb194a2304463827d00fa222c41d830900ad05062a185c3133624940a090291626283441a43db8c7a0254290867d01f62c8c586862d07b511de5da8bb114a2164408c863d162a2ebc23b907b0c821484377812717361d545b2847f816a) (ReplayFast.packedGroup 6 0x6661fc819886b710946ae430f920a49ea160d1d124f505963c3816484bb08748cc41bf818a0c141d1838483330e7437d417f8f2e1e6c59b4165874643ea0afc15312e621b448290a3108e15c427080b908b21472045c30507461c02015c02b0c22184c045815f02ca08ac0becad7042e29ea0b2c3db0055057e49e8b00811700ac307903b07b500ae0b2802b1d5a0c64015809b05da022a069c8cb1955022e015808b165e24f45648add15b2041c3258ad4811700ac0b28952805740dc01580d3085e4a3404540d38056022c23b8165097a0c64069804b21be022c0af8421005618ac31e8667037e204c191855b030e44e407d825d049a11fc7b58d151a32226c097883309ee38a2045c16501a60be2015c08b0782059418c80d3009618ac021833902be00ac2128cc312ea25e483488b70c8a1e5c40e862b0af618f419185d90ab60d742c481770926078c0a487be811700ac0b2831901a6012c3158043061e25e445b8645143612f419c815f103a264c1a984250c7a199c66d8b1503d20c8c208887e8057059419c831901a6012c021802b06160f04191831901a6057c0258cc312ea41a44b989050f2e06fc04c8165008618ac2ad835d0b1205dc23a81df029215c42b984590f06104426a84d8808715ec8e6402b8632034c025862b02ca0c3c4bc88b70c8a06644ba906912e60ce425e879d037e026424887d70af6057c31e8667022e06943d983230ab60d740bf817d0056437c02188d28057241444780431bf635ac01588330116139427a84f71086412c4e089d88333059418c80d300960c3c4bb889d12ea41a44b9888f067212f43ce815f084a18f4333827b037e0d4c39380e1108a0b0407d90df190e188c05c832303320d7437e835b0bf20a5c2018b1481a7034c63b8659072e034c31e81650cce06fc2b4835321be1c0c86f881d0b960d4c369832308b61b9c7f882051f811966069863d02ca199c0df82ed0cb2361c8e646598de20d4c6c383090c9718ac36e439781a610c49468396897b2e6c1098b12872f034c31e81650cce06fc1a983970ad20d4c40e85490b5e437c38186dd154a17bc4a388790a020c8a1cbc5af0baa0c2431586dd0de10ce625e8bb686472c6c1098bae861f08fc109830e81a705940df839701a60c8c18583c10c950c8e1918397037e18f40b2866705da18f441383530cb20e6c36a86ff067220743738d928dff473437f83088cb341041e48fa0864706fc31e81650cce0c8c1cd83c105da16bc31e882706a61b5437f83090baa196237fc6ff042648aa37fcbb717361e5c8b68516864706fc1cb80d302ca0c8c185864b99fe1c8c176863d104e0d4c36a864b0cb3207437385491fd9192e67f842d01a602640ef818b136a0094643846905a2147c1c8905914090c8e0df816505da18f441383230c7a209c2ea83090f6641047d885bb8f2e34821cbc1bf02ca18f433390df072e16341e486dc8b1b18b483d84bd84262c8a227cfe507931f641098a50872f0bb41a9cb210653084c5da40f78df2051484280f686470c8c40e430986122ec2191d0410db21cd216dcbad043629e213ec21b14d907ee0b3809703cd06fe81b81be83eb2edc10d8a82837f05948d8417b82f629ac1098a9e82f7084410d8b3c82cb0c640b2809b05d2059418c809b05d605940fa86ef077e47bc0df805902f611141e441bf837e47ba0fac31902ca026c2148405088e47bc0f5868505ba189c85381fb061624e41a483a723660b3c689864b03ea343a0fdc63d23de46bc0df85dd043a1ecc0bd835323d63e7a0dfc2dd02c2429c31381eb0632026c59785bb0b9e139c3348328836b2c341088a6c82cb40dc0da82f50dde06d418c82e9009606fc0b2872c837f15ec8f64165837e2f4c0df831905d2057c0b2831905d2012c315815f078a10140fd830b0f262f545e286ff0f2e144c36a8ea112ea1e0c69e41fb86320ba40af827b03f505963aa816483f70c64174804b0c56057c5ea84250a261c9c4bb889d058209345d041bf86320ba4025855b0c5615ec0af83c5080a18f40df830b0f261bfc0fd8b2117c2100c661897312ea21b448290691fbe05dc25e87070cb107ee0df830b080a1e4c1e286ff06320ba4025855b0c5615ec0af827b05b62c8c13e840303f50b6e21285130e4e25d44bb9069113a3f7c16081770496498a0fdc63d179a188c0aa8707017226d44868875097906fe18c82e90096156c315857b02be045c1e2863d037e2c845f08ba708061e5c5f98425141625cc4ba886d20d2163465c817702fe113c25e8149072e1efa0dfc31905d2057c0df8b1303f62c8a0dfc31905d2057c025862b078a10140f484030eaa0b6c2e7873d084a1c9c4c98451103a0c0c04c89db06461e0c37e81be8e7b15ec3d98ba90daa0ea4126879b1f5243dc7af42db979a2e7c0fdc72703f506d639683c5080a0c6434282db05d62084911804b0f2603d42bd87b3036a08445418a790f2e26420dac1b516310b6e16d86ab94f6084458d42db85f60f1434285910b860b6c20284351e621b7439e86ab0616198c31186ff0d1e055216dc62d05b6488239ec6d50e7a2a0c53987991ca20ea48b6473d8422153c5898a0b16451aae355821116311cb65b583c5080a0c64586831d0d0a08445b98a6d0c5a0ba417a815f00962dc428987270f2e156c4b989770fee))) (q (ReplayFast.packedGroup 6 0x43438186af1166253c40e416d97220b7482f8a27017205b4244881c82db14f422d89bd124e21e42828703063d034e01580231722018c00f80e320be0b7451385db17321224316841f103a26f4069893081c7018c16d806300562e3c01182dd178a05241d7878701c605b45be40e380c600ac5c78023178a007c16e814920be289c04687871ea602e420b856d0c4e0fec0718c550de63a5437e87f3047e2e7c74387ab04a246545748272847f262c04740e38c7a0bb4352401f8056008c031801f01c647b411f8a1d179e2e4c16e905f029202e419a873117b10cd63818e94847f086c0318a33004600ac16e8149047e29c453d927b075e243448288cb12ba32942318c8314dd08fe16e815d0292260c11f85430a7a207418f87310a862f4c08583af24f62e147b2890c863f1cc45cb423f85ba417c05c81490c561914493823f0e6218ac32289311196249c482888f07f649ec5e98703204a1bda11fc90505ba05243158b91208a1e0c2c2881303fb1b745cb40e3971e2f145e38a330f0e0b740a48f4e811f106c905401f8436007c50e92250056023c0fa8a71004229ea03bcb9924f62f5200fc0e300c6008c015863d0c4e176c2b6841705ba417c513808d23da0434118801f0fe21d9429a848500ee17646d4401f8ebe1dac29a801f090a2072071c063004600ac31e86a480fb105c4eb406383fa00ac011806300fa2e2c273862503d6351438982dd082e47745d78ea10292057407189d7211e0cd423386110f0e148c397907b03ea1de43ba888312062ec4814890f1c3a3f7c661823f083205dc6af8b7883fb018c015802300fa139c10d862503d61c4c16e841723ba29ec750908f0292275c22c84670c2207d4441841f0f7e2872071c5590ab607f431b8a1c80fb0c04031c02300330d5c1f28f4902ba456c0718e090d8626ec00c4023a3620e74011810f00c60c7c03e802b0c7a199c1ae8b7921be0314191839710262944290836906110e5e062847710da249c437890710d640a4191815304f618540f4907b067226f43eb8425103a21cc3fe8b9b0e420e5c18485b10ab60f4432240638c7a199c03e831f080600ac1ae839d0646054c27386151a8a1c4c8ee80b914a211640fc878700c50e7601191b1021e0be21cbc5d50326250a1b2cfe71f7613fc71e431f80fa2c5215fc4e714c60d9215ec8670c8901f6109807c85132e5c5cc8a0d08b901f68d8828900562c44586802301f601f40878b0f075e32944608813187e44e42178791057e12f203ec07d168e00ac5888b0d004603ec2c68339057a2c3c13d82d70e420ebc66d8d99194a12f418488c9032622dc65f881d14363bca15ec10f00450a2603e8b191642150c586870307f600ac5888023021e2c3c4148b09118d03e641488c9116e0f24322407da36201f4144833880fb01f401580230e26204c2bb89d70fd60f84848812f01f10a2603e802b06ba008c08684e71b320c2431b86230512351203ec63d0cce0fec015835d057a17942f685f10be6163431f8569161e2c6c20e827b10521e1c46088c30c4601f444789050d660c7c2b942bd8c7a199c1a983fb00560d7401180fb021e2c3c1e48829119222dc2bc841d07f60ebc41488c1118a226441c912d0e9e26e43ea4023804646c20c3c18b004900be36a83b30fa5008e017802b06ba18f4333818700461402017c02b06ba18f4333818700460e5c1ce8643233e08d47a182ed0c86397c5bc8765057a00ba0c3c02309aa2ed4191802b06ba18f433381870c860e7427290de830f00ac1ae8023030e1fd431e8667072e13dc23f90de89ab008c58a418780560d7431e866700460ce417c84f70de1008e1e4857107b6061c2b890df06460f6c17c83530a8618f4333870300560d7401186450bde18ac2c68747061231b427a402380560d7449489311072232c26a8023067115c61e4821300560d7431e8667072e15c48cf82351e86397c3b282ed005e2c3c15ec2bd1a3e3ba22b8c2f9072e15a431e866700560d7423fd19f046a209c7a14023883e008a1cbc39708fe00ac31e866706ba437c28084f6852709ec6938293017213f409a86a9000514061ff90df162a0c8c062884b10e2224c11a8d2705da2de227bcb1506460d4c272c0c510961c0c43888931e4d0e5e23f8b470b5e0e5c0c3c18700560d7431e866707fe437c109858d05da2c3c13d83ad046a329446188c9111e22dc693829309fa19121cbc32300560d7431e866707fe11fc86f8213168e16bc1a985430e060e5c2728b0f09ee19142f7862b0612175440e88291cc6140227bc41d06ba263c49844e5a1be0d4c381854306460d745a385af09ca19142f7862b0612175427ac81d09aa32ec28044e586460d742d789291072135652f8460872f11fc86f83530a8600ac1ae85af072d11fe015835d0c7a199c27284d508fe28e41a9447f842600ac1ae863d0cce11fc2a4881d0ad218ec89984c1190e2c3c05c83af0bf21bf439444d589aa00ac31e866706ba139611a83ff0b5e2c5419181530f0e0ecc4328331061222842ea895d1961135623f85af005618f4320866706ba0ffc19c8323083e0eb421b88c510721e1c01087d506121b64479447f80560e7223bcb15108e0c8a1cec35d0c7a199c8cf91f6872f0f6c2c683390c8a107c49888cb00450d765c582131621089e1d18305044d) (q (ReplayFast.packedGroup 6 0x207215fc48d089106fe067801100560b740a481be844f18f46a785d9044d06fe0fa8a70819f170c40e801f0022033c410922301ea0afc0df82111b6a38e458c41bf803e488c01581bf14e10afe91188211e1e11aa0dfca57067a29e40a98272819f004400f863d019e152c0df8817044e17644e3862301ea36d471f41bf802200ac10880790a9618445918b210c5a1b4c0df8644819f007c008802b019e0afc40b89c70c462a8407a833d1c7d0afe91080790b22152476386d3037f24a441c81be819f033c53e4227902e1ef469d40cf8c5629c452b8a811a1a152448289271d8d01e653882111621008e37c81de8023007c17a80230b5e007c0158011044e02642048ebd03d60b74853905f0bb61bcc0ae80cf08be0afc1e181cd087628841fa872b1b4e121426d80790d7a0f5215fc2dd02ba417c22f85db0132079403a84db07aa444c8488d1a844f46b40114011865607a418f82bf07fe008c00f802b08160cc45e985cb177602641138bd50c7244fc40b801117420ba48b2835f1ea60c145bf880b0e0608d413d8421222633ec75f42278b962eec04c83ff0b5e089c1c981e107360f0c0a48ba1060a394411a905c844f05dc0c9822717410cc62e1802286571f64011431fa3da008a15fc0230056170c5c841fd972e2b4c5c741bf876631ea011c01f05ea008a085cbcd178a26cc5cf4023803e008c015810b1d7a1ee416e905f146607f40a480b9063e06fc15f827317822f0c3168334857f2f4c4fa8334837f2f140fa8bb88217008c00f802b037e18e42158685227e205c008880d07360ba43c882bf0656042c3c387d112ba258c436883b10962b4c590432b973e2f2c5e288b116f90afe5888b97171e1d5422e41bf87b6007c011802b03fa0cac15f81bf06622f4c45e8ba0866318b43c388a3066a2e9a0dfcb2317aa06fc5d4432b87b60f0c0c982e907260cac1988bd306ae2dfa198c33106ae2c841608bc086af18b44c9881c86632c3c1608b7a86572c8c5ea8bc30583054c0fa42bf804600ac00f83db03fa0afc58d8bd3178a2f545d089f503d237f4505827b0a922dfc2f4881c857f1e1c1608b13173e2e9c5d481530c4618b46a686450a9218dc15f881c85831e1c1d1830511462f34591862302a6141c1c288a7017222d42ba8459210d07f65cb8b9905822e245058543171e188c0fe42c18c5a0f0c0c982e908ba264c1c98b8c83fb282c2a48b8d0c6e0afa011c01f05ea008a0afcbd516fe27245d04023803e008c015815f05ba05243dc92250c2607f419a8bd91eba2f4a0fec61303f9057e011802b02be0b0458e8bd9018a3c72160c6130c560b0436e8bd285830b043e5836916410b06315833482bf184c5cb864b1725042e58d8bd30eaa2dfa011c01f00460b740a487b902be042a017c975107200ba0afcebd14662f145e38bcd0f0e268470e410b8056007c75e8b8e81a70ecc11a86d51e061f247d34023803e00ac0119223171e2c645e38f771789022e1d986d523b62832011c023003e102c01583db01a6022c1e184270d0a0ba40858bd3178a2f545bf8623076608d436a87271d3223c2085c1e907fe054c3c38f7717b22f6c5c0833104f610943938673113d022e00f808b17a62f3c5e286230216112c5ea410b974207a443082e916fd022e0f483ff003e102c015815301161a1440b839b05d245940858ba3170208d413d8d030efd042e1ff823510c9022e3c3808b1746228c5ed408b8116156c5cf8ba90c46057c1748bf281a72c7458d8b190f0e188c0698b1307861a141748b23161e038e1d9830681a71e1c451844b1645008e00f802b08160f6c5cb8b8f17262e442ad87bd17320ba422e82890daa1c9c4b98977120a20ec85f8706803f007c0118b6480c70ecc195402380c6007c069802313de417c31384170aaa02c45d782dd02922eb405c8273103a00ac07184812549038e5d78bad143a038c8198613171629d493d8545122d034e160810b003e018c01182dd20be0c7c06943358c261b72160c10b003e018c011802b18220b7418f8c31029220740fac78707661b641ee8330821707d4085809900c6008c16e905f0bb6289c242823109b1042e015802305ba417c51380630c7a1a9408582f8847f184c0718b8b17622ed45d7854305823b1a0fac02b0046018c00f823f03e909f63c39152847f0b7482f80d3829202e406941f5982230cc16e91fd186205247ae40e38c562ec2069cbaf04e62eaa00fc01f04fa007c0698b6d0046018c5b482dd20be0c7c5b58149017209cc40e40d3803e018c5b480230b7218ac309802b16c20b745b5814924f600844828b73124e3b1c2a1873116e1007e00f821b005629c407180230c4e105c16e905f14f6052405c8787066a2a04015821b14e20fec069823f083a107c5398a6f0ce207d2069c3fb046a0eb421b88c3111e22841cc8290803f008c031801f01c6417c06782dd144e0c7c8538503017205740a4861301a6207429e8273075e172c1ab864513ea1cc45e987031166253a1abc925125624c4814883b119632945bf8da706ae31545148bd286af2f5433e841f1cfe24046388ba0863f0b7482f8a270bb61222139c6130a7a116c2e0816d124e19142f785ed08a505b643c89050be9034e015802300c6007c071905f019e0b7451390a70a0602e42ed8b910b86034c0b68641063e) (ReplayFast.packedGroup 6 0x84e76f82dc8233062c49f40ff8e3a09d207cc63d244648ea065cfad00ad02861ea801e8117184c045405782be010c02b82ef05d20bd4015804b01422b5456e80cb15910286021815f00ae0ba417a82ef15aa2aec5658add1592041c3aa408b8b721b7202bc15f0086022c050805705ca00ac56a8add15922b34065c543046a15b400140578142022c0218b2f02be012c56a8ad1160a2b2c56e83f900ad0286021815f05da012c179802b01162b545688ac915960fe411a82571186223c3a882928117010c08c4057a0be299405c836b1591012e04d8acc80870044172801105de010c0f8801100ae0d7402585b90c560bcc19486d501f2185404585430c8a24a441c80a1097a41043cd87d280af004417780f900ae010c07f8401013207c418485d50902322c19183c909ba116434a81530f0e39342ba84bd121a0e8c18280ca81ff15ec07f8319008607c4109832302a608fc04540f980220bbc07f804303e2022c31e882700ae03e41a983090a86175422740f98086084c30a81f10b720ce41a9883d16f1015e40e801105ca015a052c4150e2a204c72e822880af015c177801080af03fc052831900ae03e431580430c2a172c0f883530a9219144948839097a1e6c82086f481f303fc02181f1014a0c6402b862b0c2a172c00883530a9219144948839014208ea052c0ff008607c41a986d306ba029425e83a3060a0fdc19140a5808607c404583530a920d7410985cb04760c8c0a980f9047e0294484423b903a0cd400882ef057a03fc02185cb04750af602181f1067108ee30a8213176a0d5c5bc40ff85e6004207cc1530f0e368a021c01105e6010a05ac2c51695010e00882ef0022299402140a59d0e20ec390904c8087010c58a40a1878218ec20680ff0daa1ccc11d4043857a0cf486f861306a6150c0218b1d014a0cd458782571186231c482883b01f217b431f80b51d0e2c6c3908787089a1d5c2b78b170d9a116404c80a0816b0cf486f83530a86010c0528335161e2c741d78319097a0f1c05a824d1ead03e61fc80f8814b2c7400880a51621010e1a982bd067a437c31d862b0a86184c0218645125624a441d8839209a0ee436a87210fa61e443cd8811085e2c4a15ec33d21be184c1af8b3b20f62cf42a18335165228344bc88b705790d7e1a98b2306be0cd45878af714190d7e0088353067a437c588835f163a029617280a486bf150c2c68b230c2600440218645124a40a428982e5161d0cf600884f12046022a19ac2e5002100862da802086630f04331432d8fea2252195c40512710c7e317893a8217104c085431d8b222f72047c3f9011d08f611e8f2e861f186467c42818c5e3f7a139c5af094d08a6409822884af0fe441441fd821a165a016c3e7005907d60d2832c836b07b4530409b8632026a025c31900950346068828082bf069449e410b83d616a2067c3ef0ef9022e00882c521bd018e373801f8daa08d47968f4c802300445b580630116007c204801100562d842b682dd10423a5c2c282eb0f261da484883b304ae167c0eb880a81170044031801f05ea06d2031c011003e2dc4045806314da153c18e80cf0f722dca067c02b16c21e1c1394063803e00445b8808b00562d8418e87870f72018c5b9408b802206d40088b0d063a00ac5b08787003e102c0318b73102e1a143c9839b16c6281c182895d1142141a031c01f00562d84174808b16bd0046085801f019e10240f58063002200ac31382dd20be208417587f102ba16143c98f7d0d32040c2a880b10f1e0fd4863842b0c52057c5c8410b819e007c015856d03ea018c5e9854f17a62e4482f80b912a21bf468d8e972122042a0fac063002229ea085c3d51e59033e00886ab00c7004400f802b0816018c4109223019e07ac16e905f05d63df42c2879313de05246d88255015e02c40c283f5085607d40f585850c4e00ac74b871120de1c2c0fe85c3021615140df833f00b107f622e8b89134e2e620fac8211d2e1bf482f80b905ba0524205879314e239bc53940cf8022033c03181f5003e488c07a882103fa36d464f8ca30b86390c2ea83ff1042102c1088a2d05d61e4c5878b1304f60c140b2842110720f7a0fec011019e018c0fa801f244603d44108a57067a469c72183690baa29f20fac02b00f1018e0678011003e00ac0fa832b0ada0b74853905f029205743dc81fd061e02e430884bb17c21e1c31688a3174e0f0c18f85451796035c356805924f624244868893107e018a18fc7871d8e249c44788a100c50c3e0fa802b003e033c195856d063e07f65cb87b90a9e170c16e815d20be429c3088b990c5a282c7638b89124a24ac1e1902910760a2418781fc865700442c881f50056007c008807905f63b042a785c304221e1c59182738c5a23f20fac011005607d416e814904e50c7e2e182dd0292089a187c0e9130e16948ca84551a1d09ce8d38a711502089e3c3897e83eb004401591a714e22a0452b878702a625fa067c0cf103906fe308862b061d033e00f80cf05ba052482f80b904e600ac0df922303ea2e3a0dfc01f019e06fc2e08011044e007c16e8149005607d418f430f861e496a18fc2dd0292417c05c827302ba152c2e08611172e2e645c786d30c5a0d5c50580e90da2191422e8b890dfa24a412883c3031e346c41c83950f061e4444241bf837e))))) (q (q (q (ReplayFast.packedGroup 6 0x440218c1518b5012e18c82dd0292010c60a8011157231846298c0b17ee185c1ff827b147e2244483927a8087205c379402f803e2edc01688150de500b60088bb2803f007c5518923005700445ef401f80222ecc7c78bb6802300ac008801f086a18f4065923a8057004400f82190436290a008c01f0086086c00884350c7a48f453d802d15060d8453e862b206e0084193401f803e07c4015802f00ae03e400f802b009600bc0f8863d05d248ea025c01f005608340f8804b080200bc02b81e9005a18f491d8acb15be15742058623084a1f5c3168a0d12e6223c11c808304f61144735830310c6109c367829307660c844078d26805f07c48f7402b803e0044015802f0422010c008836114fa18540f881e9005a18f422e923d1506109417885910e4e21242a18a79009e1c743c182b914f500ae008802b005f0b8c00f804303e246c2015c01f0056010c00881f105060bc4016821100862a0c0f88591141a25cc482801106c229f46868a7a80570044021801f04222a240f8802d02f60d8453e8cc312e624146868a98803f050400f802b005e42ec015801105e2007c0a0802b20e600be10b81170c7a417c3138417017200bc03c922305d620842fb813f1d2e21f402c85dd0dfa041c73b83711596330c09184ec80f3045c756802f85ba052408b8011206e408c2fb8361206601645d68baf171615140df402b803e0504017802b2176045c008859100f20b8c14140798a9e045c0088361163a1c9c1ed8848805700bc00f814100f20254015808b01da085c04a802b159a0b7408b86cb0a9e052402c85b9037e05f2045c095042e045c316813f00b21b2c1b8808b03e90256171811706c201648118117042e08f4365837115961c9c309884880f3004417182dd057a40dc0a4811700220d8402c862d005a0c8c51991ed0c8a24948148289198606fc5bf402f803e045c8d8802f022e3ab2017c2dd0292045c0089037204600441b0823f1759007e0a0801f005e01e4911815f00ae2904178801080f3050400f81b5005f1f5c31e80cb005e17dc91182eb104200ac008856d02be04fc2c28a471492291402c87830bba258421283ff04f60c1c7a18d5319860c6c884402f819629d200fc1410216081c12882e90282102c021809b00ae188c316802d0aba01e4017834f058a020c74c809509161c9c13d801f05ae1b9c88e80fb18d902560218095157d00be04d80790b7200bc24583b122dd00be2bd8abf1dce00bc6614251a3de00441718a5914d228344ba88390e4e00441b08a7d23be16e43cb88490daa150c4ca87cc840f050408581b58c7a2974021923a8217042c065820714fa0d8401581b50d960b740a48a71148629b42e6897f0f0e05f2103c0cb036a081c811802b0d96417c05c87970daa29c45218a6d076a0c2467383ff1bfe25741ec90c2840f057c52141b580220af40da82e3019600441b080590b72417c16e815d1582176c55580d5206e18b4103897512f220e445b864515421e5c24289bb09b21b3455387d2840f145c54341b58022032c1b0905f05ba057456082bd0bb640dc0f5802d0c7a109c17183c3031e34048c8909106260f543d7839522ce01a40f284d90bb1042e0658ead01962a74316801120460d8454c8aab152e01642d885430c8a24948148a0d0a2e2a240858a8e828300b40da81411646085c01682070bee004456f4141805a2c8c0da8117005a094402c813f057a0502128c1b5042e00b418781b5042e00b456f82dd029240dc2bd802d18ae0942187c2bd15bd09465ea8323037e2e62103c02d176d06d60da8043005a032c71341b5805a2a0a088c783061d042e008827f005a18f421681110cc24aac08541118222189c13f841303d610b40da909b2262081c340825102260fa2070c3b50eed025602b8043158e2b0c50682c5012a25dc55e80fb113a0382076c62311dd00b6076802d0c7a0cd4021894100ad0cd6076802d23f103b619a804301da0ce410c8acc867303b40168b8a866b03b40168b8b064f086c53840cf8cd2033a06dc1eb0c46118477280da819f11843a380ce85b70db47a442bda0460042076c02d057a010c31e80ed24750af6076802d236103b6065802d1d5a00441b08a1d20be03b455484170c4e080c0a482bd043616e416d8a8114f6150c0df42bd882e189c101814920be00b47568a51175e00441b08aa901da28745d681bf186a150c54e40e788c21e8c3d48747082e07ac694899d036a1ccc62e85e3019e19a435080e70e6d08e6162805683eb0044564413f965e0d840084079866a2b32016cec1067200b440b8d090dde01e437682fa805b07d415e8319102e102c684802d00861ee4177855d157a460c8b2801e805b1ee43428817085600b42058d090c7a48fc008879306c208e465e9183027e202c31d8ebb0e8607740eb880d0b72423419342bd857a07d63de81f4857b0af419cc7bd00ad0af63de8339057a00441b0813e867307c440b842b005a102c684863d063a47bc3428793002216e411c8cbd2306202c36a81dd1fed0cd61068b1086530c2c69982f70cde1c9415389a4864f3d0c80183271d61033e06783e8831318dc6268745031105fe0bf8a108647153c2a28bca861308d453642bd965e2b62100d1350fd20802149c04b046a2b2213ac7970f36308a11dcb25046a2cb2114c45b1039) (ReplayFast.packedGroup 6 0x36c82f82dd0292429c00d841700960354413809d005a36c441880571a55012e00880db014e007c02c804b03ca064c1d2806f1039012e00f805900360b740ae80db014e429c2b6905f0c4e07ac025881d093216040588a230049036e20b8627003e01642ea80db0b0a3a5c848867f0d32017602e8c1b0f1d036e00880d5104e0b740a4801b005a20c44db80578022015c0258783019610dc0db8b6e81ab204c00d8300819f24442c284170c4e007c02c81eb212219fc02e82991105024636f86e91a85022e2f38273011612bc2558fc0811712dc90440818f1e157c3ba808080fb00442d3406f8bce09cc7cd84b11f01015e0089158809700441dc91768037006c171804b00de015c00d89f1003e01642fb8cef05ba417c694815d01aa009403e906f1a0101f61e187ad03ca410c3a4806b189901be00d85f71a02006c694905f003e016402b82dd02ba2b040ec81db0baa1b9c4f88d4f0b36424415787490a6a01bc6874057803e016400d905f05ba057456085f70096035431389f103d618dc24682bf0c0e14c488f88831a01012e00d801f1a9e016200dc01b098e286400b804b0cd2012c00d801f00b2174c26381911f1e386c48a894b091a06243d687a518ba207436f841304fe07ac8948d2900fa1b641dc805680fb104c13f81eb2252207436c805707662e2a02bcf9b051612547c6404b803e016400d84c70322104c31082030afa174c0f58f8f1a52252c455855f0096022c83781031455012e00f80590ba6131c0c886210826408c70d857d13fa22ac303848d129624540908911223e4064032822e8037026c008801b0096006c00f805919de09fc20981eb08622aa44ce90cd08c218243d387a122f231a462e878f001e005c0b586a1013a0f1c8d18d0e80970b9c935401b802200b404d82dd02ba417c56080b90292408c2ed801f00b22e0c008801b019620741fc8bc917a215042e3845b075e185c0b688c312bd006e24680910035007e81b801f009601f406d804b019e408c02b8f8f17322d84073c3fb1d5d036e02b8b8a819f036c067804b0c4215ec0f5841705ba417c4f7855502ba36c405886330c1a470429940cf81b6015c02586210826080c0a480cf17162e645c78b91171a107c22d86170f7d036e48a804a811f175c329405780ae007c025807d90ba05740b1842910462a6c44388db0ca5015e047805701b6012c6cc801f0c6a01f45d4408f803e012c02b863505ba3bd40478bb7175e05245d684191ea1036e00f804b00ae10b4047c62103d6105c70d8ef5103e3b741f685850f823a5a02bc0e700ae036c047807d833201f45ea408f9b322ea203ec16515e2023a02bc0e701b6015c5e9807980fa2f8202bc0e701b6012c03c82dd029236645b9805717a901e600f842d0c4207ac209827f0406052403c8d9917a901e61d7878700f22574450915d060644c2073c30101b6012c3108bb50826080c0a49023176e2ebc5d687970f0e185c1d98957167e49ea06dcf8f0095033e025801f0af607ac20984c71432267400b80ce8097012c06540af80222dba052c0af05b9012e008804b003e0bac17182dd02922f745b7805717a1020e06187030529012e025802d002218bc0108bd0809700440258bdf0106007c218857b05ba31dc06d80ae8107007c20b86270ce20c02025c01117be012c00f8cb304261182025c01f0af60294073401f803e03b47e28b75010603b47e2882311c6273c025408381e603b400f80f9020e042c07686211f8a007c2bd81eb16c22e6416e905f172205745738083172e34dc5c7410b81da007c310841304060524811841d1f8a2e3c5cc8b910c2e1efc48a8964820f3f145c540f981da3f1400f8a7081e73e3c076c01f206e032e0088b94815f417c20b862703d6339203ec62f004101de3cb8868805f0044613401f805e025400f802f95ce01da00fc077003e026c6cc801117be2aa403e881316de2f242c28e9701861e0c37e904b1122241c00882dd005e2f4204dc01114fd01de00f8077012a3e3c5c3862f00422dfa04ac011170501de00f8d99003e025416e815d0292105c3e18627086a07ac03b8c9d1d2d01de18c857b102a2f5412b88c3120a01dc30b808317990256008801f17ba095c462883917a201e63c385b5140d007e03c801f11c6004416e840910421e4c82f85f71d2e1bf40a480b916de39bc5d2401f80f2007c04a809b0c4a31040ae90670fea15ec0f58082813701e404a801f0022189462081492046026c6048c0500ae2f8a04dc011084a1894620814920ce02e4811862f17a22f745b785130b6a1e1c6ae83ff12e60c1c2f58b5908a1025603c80950632208c0254095803e00445c1801105ba05242128bc91ea22f4203cc01f0af601e404a8ef5005902568ad86250fea07ac016891513a2435c0414079803e0b740a480788117052c90f4079975a2ebc5bc861706b5007e00f80792046488c17d40798022007c312857b03d6105c03c8c3d0f860b7406b815d195a004461e808389ce18cc306896f056101e6008807d20463e3c16e8c3717d230ec0a480578b6a089a025c6ed1829010e0088374805f052452a401f803e00bc021840903d6417c16e90a7104203cc2c28793015e06141fa842b11c600aa021c01100862b9c61e404393e600b2017c5f70022386c5548c3c803f0c6400f802f0096)) (q (ReplayFast.packedGroup 6 0x195c46a8455189d019e17582210412010c175832b088600a40da805786920bdc18581eb0fc20e9c16780671a1d014e04a82e90135011e19882f680870ba417584450852010c1e28c5f247d00c62018853052d00a617582e905c610a40148445087e1a1c1108031001248d4729869d06660a1c05440318dfa011a014c2eb05c600c489a87c90fd21aa401482210886464c0298057029603e45cb80bf0106054c079405790561f2402b8189126e050202bce5310561c0c02b40839c0e38141388d6e80af3a840be81cd0f0e034a029c02905c600c435487c9226a394c25682d11b1500a617180311056394c17582e90052011e02b840b1d4100a601882e902f60b8c41586a90fd21f2472984ad19120b240148faf1d6e0c9480b40298052110c0dd838303be041a018c05305c60bac174803106960c741198047015e151c3818083111e251c5524047808e0662018c2e900a60bac171803100ae011e2e7862304b60552018c429080a111c02982e905d6081c36a82e302ca205c1a5810b0062087c12285cf040603d40628e448063014c01482e905d6081c36a8405007a011c0dd810700620c2c19582cf04ce3e8a018c1df03561be4150803080a7101417182eb05d210a437e80271dee014c22381ff102e1f8c113800901361b8c77b869d0caa077c0f386f90b26139c8a4406389ce18cc47f88090a6d016e6a888be80af168c10181650e06081a02ac06300aa0ba416882e305d6016c1f383f100ae002c08983f107ce015c005815723e21b8437384830199015e32b8056822745d46b4405b85b20b4402a860b03da0fc4214805b00c60e3c1c8806d0336168466b4063888a41fa02dc05505d20b4416c82e300b6028c30586050bfe018c68b90c880c707ac91f405b8796060202ac063078a015417584450085015602a805b1039040e6a081dd02b5016e168806300aa0bac37383c50206174c0ee84cb00b60b8c0388675091d016e265805b02b5040e30285ff0c99018e17481ef03da044c012805507ce07ac1f882d105c60bac5f5812b0a5e25ac775803b11b20d3409d80091926040c0af806302f904ee302890a8257044c02a82e305d62fac0c08157119a358409d405583da0ba416882e305d6015433440578d6a087c0ab405583da07bc4dd85ff1dc20684110844500aa015c095812518f106862ff8165040e002438186fd040611a475c41818d6a1f240ab412b98f2323c1328c9080af07ac47286b480ab04a40958c6300121bf402a404b85ba488c204862710421fbc0c0805705ea429c82f920f0342236c11884df0095015e204862710421fc438587ef0d320bd491181eb003e417c02b8058837711140dd41c39b0204a46f341bb8cee070c0dd8d968027004c91e422f8dc2436467541d183a21d32113c41106161f7441383bf06a100460088f2e835700440d54221802222ba10dc01122f908660088aee842f004468842138022420a108c01115b508360088ae0840f004455b420380222aba0fac011184107360088c4a837f00445e841b7802208820dac011163d06660088bc8832300445d2418d80222f720c4c01117c905f60088c1882f70044546416b80222baa0b2c0111509057e0088bee829700445fa414180222fc209fc011169104860088b308217004453341078022294a081c01118a103e60088b5a81e7004462c40ed8f161a0433d40db80222b9479740d595062c8c1078bb6819f188481d8032819317443188e18816b11b4261803f1af902c67dc84c31c7501be310879e804300440378bd71f1e01bc0108b93016247a42eb8bcf05822ef2058c3af0cbe47a42eb8b4d16822b9c5ec8c750ded01be037800d80220032037cf8f004201bc1d78d9901622f546868701121a0f5c4c740b19b322c8a037c02107f63abc5cc4021810201bc01080b101222e62058c02117260044006861f172e0b1477082e5083e25a44bb883b16ea2e3c5c687270a7e3322010c02101222f6c05882e5170d02c6008800d0c3e095c4618ee1219224142d780b116a602d45a2861704f902c66868bd4812300447c7800c80430044006861f004202447708bbc812300845ec82e50da60ebc5e78b8118f62bc412b402180220ebc20f800d0c3e1e5c3178969004225d441c8bd30dea3b8440e406f80de2d82045c01123d20032037c011001a01bc7c78b7280df2db4317806e81030044573800c80df2db40108b6a8067007c02c897d002500b63818bac802700b4009801f00b20b740ec81cb019e244401987670102346a019c9111e160242009c02d0036007c02c81eb0c4e417c488801300661614848867f00de1b7a019c013005a244482f801b003e016406480331a361d9c41386df0dd218e442790ab1a6901760588772806700b4009909112221b92009c02d1222105c313801f00b217540098585212219fc02e4013803e01642ea802d1222004c41387670db6407c68d80330abe1dd489e4013803e01642ea82dd005a244482f801b0c72022c68d8013039a121c06a8d1b0a22142a06acd1b082e189c4f786b115d9004e00f80590baa0b740ae90a720be0794356818d002602c435887728117175433f878f1346306a016c2dd005a075c0ed80db014e012e045881c805b0b7400f8059005a161474b8699009607640e5808080df4a2402bcf7d13de02c419f402d8022) (q (ReplayFast.packedGroup 6 0x310c123412b825611f4687413b8b024702077c2e519520394045804f05de03bc4e790890d160f3434d82a702564384687412b899a3c6a077d02301dd04960928bac823b0664027811d00222acc092c20b163104761778bac8207082c0bf40f99f3238d427d8f8881df013c177923a81570e244fc407b8c6603e2027c00d23d20244077812b023a1054006861f05e6175c37385d300f61b5c055804f0fde28ac5488647055a0a9c026813501c649742a98607061902ae095812505ca0bbc00685d708660bcc373807b02061c74387829f054e013415480ab066e45ec687410381de047436b812b082a003430f85d70fe2040c09d858f01fe159c06e84e2820703bc0958415001a187c17985d70dce01ec1728345066e05041f984cb0566459c07289fd0205050600680ef023a1b5c095812505ca0bbc2eb84330ba62acc179919108f21b9c548814102962eb20a0c53f06c9049600685d7103a0474369800d0bae1054639812b07820c2c092813b801a187c17985d70dce01ec17280e322ce055c68782a5054e04d490885530f16165432e81de82570bbc0068ab30ba600845d782ef001a2acc2e9802105ca2de458a8bb1176e2e2c30c84251d99047600682f305de04745da41258b1e16ca08ec5d300ae2f62077d25f0019038e63580e30956124c6ee40e39ba6127c7db407b801a187c4ac828f01c6008403d40e3801a187c09289591f1e0264147809301c604740ec80ee823b038c00684151f1e04c409980990126023417282ef00ce050c30086051c9e08944f087e72372062c1a6843313f1038e00681310266077408e81431c9d01ee006861f026204cc04682ef01c601ec1e381dd00ce050c3008e4f044a0c440e840e383b2432203dc0930132105407f82f3001a1b9c30f89591f1e04c4099808d05de207407181d3027605040a187f31c9e424436c82251266062c041807a81c7024c04c841501fe003430f8959024a078c2d780e281ff37e423690351d41038e17784151f1e04cc17982e501fe038c3c18a2b0dfa054c61887871821038e373812b0fba038c0ad8bac81c730bc5fe8c2d01c6303a0adc4a902b614fc1d98b9682b71b647f44153976a2ec45d58b79176e14fc317873a81df0bcc373841502660bbc33784e31a7e330450492110f0604ac40e814b0db20d9429f8bd317b203bc5f0414b96322f1c3e78bcc82571b9c40e8bad0db204aa0a3c5fd1231050e2fe8f32828325b4490413b85560a7c098813305ca0bbc0a085fd0bfe04ea0a0c2ab053e0034098813305ca0bbc32686030c0a04ee72782250316050c90f412b86ca14fc5da4125801a194c0e981d9026204cc30f84150ca21fc43f786010c061c6414f80b7044a051c8dc83150f1d0476049808d13c207440ee85fb0c02193400641139676015c5ab41078692265c2aa40f98bae019a079c5b50ab620da02bc057031a2c841fe8f8f1d5e2f82077c41f06c501e656e820b1641015e0c68bd3022e07c402b80df172e3e3c03c40df9f8a08ac0084057831a037c5d385bf17a63e3c02b8be081bf2a045908ab30776037c5b8922917c1037e2178ca681af2e5c0a88b5081a7187c60b40a59ad2079a04bc0b70449020e19682751871019e30f864c80af156c18f40558cc6380a029c61f12b100be0918002805302540298067005e015402b804305d6088422180290766011c065405780aa00bc17582210886010c01482e905c60ecc0b5832b0616015c4c682cf0e0a044c5004055805e0bac1108443008600a41718429031a0154106808305ba429c02b816b1e5a11540b8405785d60cac02b408385d248fa02ac2eb0442110c021802905c6011c041805501a600a402182eb0442110c02382e30dce029404b807d1b4a049470640a585d6088437384290086110c0528029008e355c054c0251376063c0b940a583da270c8c7873880ab0bac11080290086110c023808305d20b8c06991c305d6088437382e905c603d43118443008600a42148055015203bc0f7828509d60294268851b0702235a052c04702e60e0c05240a981ea011c020803903be02941c082c911f60e0a052cc0100fa048c72b40558052010c17582210886011c40b82e905c610a41658055015a44ac1fa89bb0082079c0ef85d5070e087403e885b0055020e021802905d60ba4171801f00b2064c12983d501a500be175818d04221b5401482e305d6010c11080a9102e0ba405280830f6600bc7828fa900fa1b9c06b8e3501ea173c8d4822f13d244ac04b8dc881af04a47cc408385c60bac014804304420ba405486d5014a02bc04180d7103a1b9c0438efd1b8a25ac717811b051a39c47d188cd1901035e11185d505aa07ec07a8d570d59020e36a80af019608840418191017e0c141c281be81a71b5403e8efc814b10a416e9037014a007c0b1905f02ba035c06f86ad103a1b9c2a68f9081530ea40c84067812a0bac029804300520b8c033910f034a088410c88170852082436a80830daa02140d286550056064416e816102d2108c3cc8149037e1724456866912b625744b19029120a22243fd87f904ee17942f68721049615cc1708783145d020e40b81b500fa00ac0c88efd0f321154782406780a6082404a805300ce0bac021802905d20b8c0d28085077a06d411082dd214e02bc888807d01963694796811d22ea) (ReplayFast.packedGroup 6 0x27ea0afc2b5005248f20aec42702160bea094c03306f5048631787970b7e3b0a025c4270096042a08fc01b0d52026c5868121046a047c2228003076604a472b87df1c19047e00d8029056a0bec3a5811e81e3108c078411f88161e4c02e40ff8692451a059c71d082a02cc0aa40f187561e6442c8ec312ba179468340eb923e003206dc7031cb503666b781af1c0102ce75c80eb01fd02b61058a568153045c057923f0037006c0da815d01b602a4171809481530574054872701e102a6006801b0136005406583b30e961b5415a815f03220f0c20384270802086c0ae80a902c2048c08f904d128a252443d827705760adc40b8673005502a604d86d50e96032c1d990dd022a02b47c8854d0a8e04a440e81991c5e036405440ad8dce0b1c05480b3015a0acc0038e3302523e520b0ce711ce6205c88e415f91c2058200ac15d05e2063400a80f1902e00aa00ac2e3012a0054034c8e1032100560af800d0136063c01482f124c621340c6824b0f22005401582170e4e1fe44bb889d10760b0c091904c802b006c006809b05e20634171815f031e21340ae83c524c601a436a832b22ce109c8da830b001600544018801226614ec078860b0d1a335408f811b1afd057e00682e3078a0574203816902be058c01482f10326062c0c6821d196e00ac195816514263db4400832902ce1c8c0cf81ef146105860b0802a82d325d4834800d05c60f140ae815f02c605dc0c9821d102e00ac14081be82cb1b5412c838d123619b4330866b0e4a00ac3cb87272019058e18584271309057e0ae881702bd058640b815c82bf00ac171809503222384178818c8037003481b801a82bb03bc17882208217102c69240c3880a13ca05fc425065e1ffa02ec18d018603bc02e80112446440a02ec0ef031a057402e82f1031a03bc0ae805d02be045c00d89fa80bb057c08b80bf003e189c20b803320ca21f42aa8f3700ba016205fc15f022e03d405f810b1042102c0149165015e086c03e8c8d036a09ec201819101960a44428888c82bf045c81b815f05e20bac1e2881b01ea02fc014802b032209341d48e231e6a352a0afd03713f505760778117031a488c095818d01de488c4fd40bf822e02fa061c00d0136030c88040bf9a9202fc0af40c3831a20840c6800d013605740d2816105d6488c10480af036a032c0c88199012a09ec06183ff1d2e161416e830507421bf43c181491d2505760d2816101de08240ae4161801a17dc91f415d85d600340da85851efa0b741a38015214245d412a82311a1d03be006809a81b720840c640d19e7e00a205ec0bd01b603440778dda82b706bc6cb41578cca19e20a6c61f001904fe30e84e72495042e08b803313f502fe05f8203018a042a05fc0c3017e04fa06bcb97029a035a0a9c46b040a1a220a5d10b227504ae81b8032823b3e8c7c884fd1c5d03e607c8d891cda098473040f981f236141318d8281f309bc13440ef81b612746f640e58006485c5838db281b702f406884b309363772068c4b7096a13ba05ec4a1238e12e42518fd281572ebc1058b1a80bf17ec0d6404f899a1b9a01ec04f001a034401e801101ca18741b7403d81a2017c177804f079e00343198ab3007a022c17982e501b603bc09981311cd202f441685350156194488f880121020e52077c0db00be003455982ef009e05bc57280d10cc20f3c172845715fa343c15382a30d4228aa06dc00d01a2187c34940d180be0bbc02783cf001a2acc01e808b05e60b9406d86cd0dce133411786e121ee17444c0810d0cda19ac35c80110e4a0e54572819b0622034407c839081b7017c177804f001a2acc01e808b05e60b9406d80ef023a038e26c80e2823b0bbc027805f001a03bc4c0801105ca0bcc045803d1566036c8b38ae5079e05bc22b8d0f0b3a092412340ef85de0b94179804f011600f40068ab300be036c16283cf002211ac57285d102de11cc124845681b70f3c09981311cd202f447f80ab007e133c23740bd899202f40358395013e167412440aba112004457283cf022e03bc06d8f911eb23e347c18e2f092202aa077c0110f1203bc2e88f8f01a1036e0088ae5079e3e0c1e7881d01b60ddc2498f8c81c720740718c6b19c61192089c48d090a177a02fc04f058a00441de804f058a004417782f3001a3e3c559808b05ca017c10580d116322c842e886d502262c6a02fc05f01de2eb45db8b79084a03742e88baf02271b9c40e8a911bdd03e620c80dc81a31edc10580d10daa044a077c6d500bd03765d88dff176d03461058b1d1bfe2c8a055c4fb042500f6006803d1239017e06e8b3a807b013c0778011077a022c05580d1026204cc177804f079a0b946548ab301de047400882f3007a174426484cf0a6a441c07c403d802204ac660803d013e01ac02f8141103a0ddc27e84f91c5504ae622881d0a7e040e59080dd84162ed2068c4d31e3502ae177804f01160f341728ca9156603bc08e801101a20bcc09580ab1a1e3c6c2e8819d077a115c0b781031b76037409789e119a608ba081c3bd1952343c600814b1b5a15ac37086b901f3205407c81030105052e27e84f91c4a383c12f8e2a8157022c07782e519520bbc02783cd0256192408e80d1054a0a9c09a918d021a02aa0a0cf851f2613ec71840ab85460a6c15388150fe610cc35091310156)))) (q (q (ReplayFast.packedGroup 6 0x9fc21689971d2103d6008902306e5010e2e88042819719a409f89dd0ac61a0200fc01f00b102be0578bb48193020c107817e815f083c590409b8dd614a4332839e811f1b04296848f00fb051409a406983ee44ea014c2f500523d0404d405d9bca13f46bf404b8d46220401388a88053488c01482f10192012c6a482f501ea0bac03e805d0d4601a46bc8d7d024613e46b681c3022a3bda034c2f100ba0594354405d805201f402e82f10192012c6a482f501ea35cc034882505d60bd4341808f046d01a602e82f100960bd407a892d000500a60148d0905e20324025805d0436352417a923f015e00ac034827b0fae032c1ff8d27111a21440c884270786042a02ec2f10192012c6a482f501ea017403e817d023e032417a82eb05e2012c07a8d4900ba209403e817d031206fc0e68683039e132432941cf904a051c87641cd8c6635fc1318d75028e459c92041bf904a0bac17a81bf1afe098c6ba9167029506fe3418535099211ea0c4c07d104a0bc4064804b1a920bd407a8769023e08b46be8d8109f235e4266865282fb01740be87690b4505f6064805d104a023c02582f11a920bd407a87891c95047e05181ad1af901f64128085010e023c008405d85e201a403e404b85e2238c025805c81db1e240b540ab8c4202aa064cae7033102ae00f897100b1028603c8a7b014206fc0558ad70312005600a8b1a8157028403c8a7b042a2eba050c079037e03b45b5840b1536208c0648bd3015621742ca8f31068e2e4484880a0815701e453d80ab023e2b5a093c6d5077a1e5c3dd85bf07b21f4c14b889712cd03b617880ed17a5047e1048b1a81db01e453d81bf0c3e05d42d1882306822f5437e82e3178a2dfc47680b90182419458d40ab81562f4c064cae7037d02ae0df80790e961b540558b6b019203b45c882350c3e05d454d85a3230a3ca45ea909120de2e848e487991e9503b620283c51e61032641181be815706fc41181bf05c6047c5bf8ba111c205d45ea407980f203ac5d7407981562e441d781bf0c3e00f45b580c917a603b45ea841f01562e441ff84371182231c814883b1b3201e45e78bc51a461c0c2e240ed9f1e06fa055c0c9037e02ac07684111b3605ba076c0ab02ea06fa055c0c917a606fc5ea80ab175e0ba44118b7f024e03b2055cbd501922f4c01e8b6b037e0fec20f80ab163608ac06f8bc5076e1c0c50788c71076171469189ff179d02ae01e8b6b07f610d40df81f10c3e02ac56b83b913fe25645e740ed91c22e82064c1bf014b18cc0c1407989ce06fc3198bd3156a2f3c0fe8a630a321a2c37e80c91d461d4c02a872716fd015608786a70d161c8485f404780620bb45e5800d007a029403c84110c3a0c2c1e080550662011c34786a30a3a147c3ee8146814b0bb41748bb480630ba41768031176a00c4176803d16421044278830b041600441e0833100ae1cfc0c98bd88063029401882e9007a2d92018c703001210440188947111e1c0c1748d6704f22c542018f1680630ba400680ed018a186c38185c509e200246b38279006201ec008814f015503b61748b14814b10b4006803d02fa104407680a5164600f400680a5083e1c0c1fd800919560ee40878d67118e27fc166883b163a31b42e240a58e0613c4185820b00220f041988047014a08cc2eb91970f123a7c447905a81db104401e8b0d07fa07341dc89ff16da073c37e817b021e1e3407641cf807a00240878d67059a107c1fe83b913fe10dc5b688c718da20ec2e241cd807a10b40be8b72837b1b0490c41bb9d463f820b5c229037605ac473411f880e1e4a08dc5d30041010e4aa90c8802b005453d403394f2083c5d64013802607748f4402f8c660f4a00ac20f175d004e00a83c3001a0f04009401581de00541e38117078a006c35481bd039a00cc0eb80430052201c1268e85005e382c08d81f3023d00be08b8039225600bc72a41cd83ae0b720dec3c5003601f2019c033013607d402e8445044100ce0de809b00d200ca0dec435247906ee25f881c810f021c40e41ad8a8220720d5c54d103906862de881c833f125c40e40f3883e03ca023c3c1008d01561e08054806710d4019412d825a1f7a0cdc1cf09d1062608b80ce830744bc006418181b6233a00ac00d0029034e06980fa82fb23dc07d417b81b648420bbc1e9030505ce3178cde80771884497803b11d505c60ec81dd0d8d05be17c803d05fd05b6110809a80bb1d2c02e416b8c2e05b20b4c2fd002105965738069822e01a2056d0fd015a29d20b1c1e7037a004200bc00f002e027a0b0c6c90d7a038a0afc4fd18cd057648e800c829b120c67586b701c503ee006806881b7053430f8068817f1a6c870407780ee29f2044c089103902f626e80bd103902a620f8120812b050471584f91c5901a604d8095002a0dec03482b5005101a688d805d0e96088440b80690055025600a830b06f648fc213812703d6417c014882123223cfa00ac015013640dc91e83c500521a140158095032201743a587270442087446f8516812b026c81b923d078a1a1401580a9005209ec00a8427024e042c10e818d19861e5c317872712ea02fc834824b037e498c0bb8280802b026c81b815f02c2025491e8685002a00ac10b815d0152064402e8727114a25dc44e883b225a332c06d80fb103a36bc0cc4161878a) (q (ReplayFast.packedGroup 6 0x2de421287bf02e6116427088a88047011c00980eb00462c52016c001001a1b541de87d300aa258a011c04701d600f45b2840301222edc00080130206008c5d680c50059011e0098001007a0eec0b289ff008e0244591404784160002017c013000200f40068f8f005e0eec0b289ff04162c8a017c00d1f1e02e430f8013000203ac01e8103162a2edc5b284030fae18bc01686fd004601e430c814f02ee07e45c5886f02f6241c088402d81d600f45b281270001004e016800d000200f401783bb00ae011c7c7803d16e62e6400083bb001a18840d280eb1f5a417c20b82dd0ada004c05c814913961e0c3f983cf109e47248c040479b3215844ff402f81d602445db802d171600f45da802f1f5a008a017c0eb007a2d941ff800120be02e4093402d801a1884075822b126a3ad40978133005a3e3c2ed802f176a2edc2bd8001034a003477781130bbe136429a86cd0e42016a017c00d0456176c7c780a1126a04cc000803d0776015c0178b73083e18bc0798dff08ea1b3426c8ea2805f00347c7805700020eec11585db005a24d4099812f0c423ad401e83fb13fe2f340b48485029a0f5426c402d8dfa0034115800101d600f40118f8f1a360eec02b87830152004e5b98703179900060168013000200bc01b8056805f004c006804d000218744ac805f17b100b600980eb00be2ed200cc04702dd004e0268001003201c4006804d005e018c32385d71e3603ac3a5816f056a0034017804d0bae000430e8959007a045c273810f1406012c29b91330e8a1d044b68cd1011a01ec5fd81df078e0d6475180f9002600b203dc411061a0d0c92e407181d60004006874b009a00bc03186470c3a256401e811b0b9e10440b784e7021e0c3402585370a724972031c00d139e0002026c0eb009a2b4202fc0370001015641d8054809b013456f800d00be206400080eb0ad205ba02fc00d009a000430e876f15bd01360068001139e017c000800d0d1618741b78037007a2b241fd802f01d601341dc816f020a27fc56c405f800200dc273800d0c661fd401780eb007a04bc09991330d4e1b0402f8063059a0b4c025804d23921f946628d0e80bf00bc0068633000204bc899861d1d721a9c3608133006e139c075803d1176017c56582d30e82012c0c08d8c80bf03ac0008037056a05ba01bc4e7001a18cc4e7876b0eca1a2c0978536805f003488680018002022a016cec51b3e0984764401381fa21dc0db400180220004016802f02ba00342e981d50026175c01e8f1b006e038c2c192190cc2090c6874037802600342eb846b0986081434f8135001a192432385d301d63e3c3f9818302ae0f8c1f0816f05a20e42017c011000200b4009800d0bae00bc0ae86470c923c6c071846b0986081434f8135001a174c0758f8f0fe6060c0ab816f05a21c5a017c02f001a174c2eb8583007a3e3c16e81db072a1b1449981570f5e2b9c0bc402f801a175c2e98583002600f4038848f0d8a424438b8ae7109e28aa009c00d01d604c40998013011a074c0ec802f02de017c01b83eb103e060c0a38601127e025a02fc13307de0c447048224805f04cc01783111aae0892017c00d0bae174c09881d3002601f409b9122805b0004008803d06160f04016802f03a60764208873e805f02340998131001a00f402f8143005e08943918118805f0f0418580b713ce0fac1f28d690396342a016c0110002003406f8081078200340f2818f02c61c8c0a1802f078207940b18167032600b403d4081802200041e0800d0bae174c05291f5061603ac373816f01c601f621685831e26448a03dc583001a00f4038848f0c66023c3628109030e0e52038c07100f900867518e9f1f2100060088001011601ec010800d0c3e174c2eb80eb007a0f1c04084110126054c04c808301422eb411487891f95008600685d30bae16bc01e8021082202646ad80bb16da26b40a040bb88220264049800d007a020430f815302ca0e6c4ff80a1179a2ea43c482290f363f2a04cc00d0c3e03ac6cd877102dd024e006861f007a1ecc3da885f102a1dc438f907081033c6c4d4907080f7000400680eb01be0f1a016c07b0019008e5b2802d17690006006801102be008c573800d0c3e43240ec813301321b9c075816f012600f43c480010822355c0b84001801a3e3c3d9813320be024c09880eb007a09040108001010608ec72481f31d65008e040801102be003405e85d701761b9c01180e2817703ac040816f0022057c07b80bb01d602040b78011001a057c05e85d7007a04f4319810f16ce023a09ec01102be02f404080eb02de00342eb8583007a191c087813d011f04d4047852a827b02f400686490022175c04086e7007a04f207bc03d03be043c09a82dd01ed04f606f82011a1d008e2368599004502f60af800d002207940b1813d034601d40be86530eda02f20bec01103ca057c0b1813d034601cc03a817d001a00f431080df040205fc3738d0e82ff176c26b417d83ca058c09e81a300da00f407b813482bf0044029800c82831e2465583b91c8102560a0815f012905a62788e9f1d4602246f391051bc9036606c81b9034e35c20adc15b0372069c6d0415b82b63a0a0b2c3fd07f62c320a2c3cf0dce371202ec05d1be1048e08b811f80520342078c5c901e104560b48210803b007400789ea8217) (ReplayFast.packedGroup 6 0x387c0ac80990cba016c2a9404d809a3fac6fa90b31fb901ce039801f00ea01dc041914281931434102407780e6007c37c807588da37e438640738002007c840858f0a2a01142618ced0a1e11c43308073033a075421c8d0e80e711c42c780830b260fc41f3807f196a0d5403983cb13c9007e00090f300fa02ec071859d0882014c03a8101033a007c04a807680eb038c2ce8a1d0e12110490c866b0cc2014c03a85ad0346007c39280c8820316740c585de81fb37046df875d1b8903ee05286e681f31c34069804508e219943308c1f0ac903de00880831c3d03ce267810080af015c6c8404d809a37846508fd481df12943ae8d9081db163c34b80e280273a7c00940eb803e032206fc75d1da5024602e809081ab06847fa40ad815a0dca064c79701a901de064807681bb3a8c0b54037806e005200dc03f00d6131404e40198032006a018c031003502ae055801a8087010c00d401d803a006a065c0cb0035036e327801a81b343b400d40d3827e006a068c14b0035033e790801a818b329c00d406780ce006a05ec9c5003502ee485801a816f289400d40b59a46006a057c9dd003502a647f801a814b2b9c00d40a3939e006a04cc6a70035025e794801a812b3e3c00d40938bc2006a048d0c90035023e0ba801a811b422400d40858c62006a041c5d3003502062e8801a80fb18cc00d407b8bae006a03cc81f003501c640a801a80df208c00d40698ca6006a031c64d00350186324801a80bf188400d405d8c3e006a02dc61d00350156886801a80a7014c02a8de9027237d202ac061062e3faa029cfcb1baa32847de404d8eba12946f4404b803618cc89982d913b9011e89d801a805f3b4476a819f1db100b600b804714f100ae015804b005d00ae0e3804b0365006e077802d005200b400d802b022a00b608b802c805708240da802b220100be0178d9c8097071470a402b8056045c0148f3d02d900ae0f5802b1a360134025843d05ba417c8c8829d0a4e0612026c823009900ae41188210056006e00d811701a1013600d812280571bf44118821031a205c02590230056417c1718199017223b488d404b9046048a023ce9f002e2a0201ecea3007702bc5404037845200ce0198b18801b014c006801b006d0036006802c806f000408f4035815a0042018c823019d00be0d88dc2805b03ec094923c8043008401640239d3e008a016c0fb1f8a00443108a75005a26ac02c83b71f1e2a0c20f81210f761e0c540881f01a500b653c80a101f63f1400880a323c2022411487891ba62b9c37340238b920224076402181f6103c3e180b900de05247e280110c4208540508bad010a172401089ab01f63f1400880a1042a18847c780231d364492011cbb717620ef420781eb0daa03742db84251736041c5bc4021835a03b200cc61d0cb5005e0d581ad1795004e1148fbe8003004c00080eb002e2ec2000c0191f5a004c00b80190002069404585df005e00f45b683fb178e024432f84371186231c44788a11076008c5ec87030daa38843a980211725008e00c800d20be04cc85382dd00020694075803d046226dc40f802320720f3c13540218e4200b200cc017002600040758bb104162c7200bc00d0c3e432400b82db0032008400080eb0205006601b801780020ef4010800d0ba200040d280eb006a012c5e580550032005c1c583cd006205ba00cc00d0ba200f400c804b220a011c071804d001a03ac01080010076040a02ac77b0019012e00c8035001a00040d280eb0ed6012a00cc03500aa0062026c04d0069015600081a501d634141e74019806a008400081a501d600341e683cf20e2207c00c4047801a174400080eb138a049400685d108d608142c78599138a1984236800b098604042bf8001007a015402380890b1e000c1028101016a379c14681f31619011e00685d10002011c650875d00b6167402e84fd02b501762ce80d880b735ec27e8dde808f00342e88001008e017202ac021001a174402a40579b2a1d746c74055800203ac08182ed04b2022412780e509fa35ba026c001034a03ac1e74035804200342e88001006a15fc080859908da11ac10284c30016198402a811d00ae37040d484a50099015e6508d7709fa371a02acbcb05da09642844035804200342e88631000201547bf803500ae08a403c4057800203ac02d4055800203ac02a805700b7005c0924057826604c400080eb001a025402b876b0ebe01a202bd05f020501560008055011236f409c84f91b8a32546e34055800203ac006812517961884328876d0112371409c8dbc804303ac3a5802102dd00d66e08f7f035e00d4765804d8b3a3e2a023c1b9035e3aac74090b30b3a3aa2010c001077a1d2c00685d10dce00040448ea3034a03ac026864900aa00844e28017028a038c01dc48d008d005e00081a5001a04cc00b803a80431d2c3738001034a03ac0928021079a00c41e740558e9600342e886e71d460004044863100aa04bc0998c7f226614942ab4055801a043c899908906de16aa026c00d000206940758fab00970f3c06d8e78808f188475a402f87760002016c00d0c6601bc49a812f1ac5008e00689350266207c4db82310bb60d1c35f859502c2343a009c00d15ce03ac0238091176e003401180eb0002004c0238103005e16fc3cb8b1500f200b40f48619029e))) (q (ReplayFast.packedGroup 5 0x1c03e86bb0d220de40314007815e00340048729000e0052004c00d015e02a4051800500aa006400d80090002012c02890211a1d002605180af00aa006c000800880371d84027400980b60554054800d00aa006400280091dda343a004c0af0146002402d8155008a006c05480cb2041006e054800d00aa006405780a3000a016c23380ed0bbe343c2c590208033016c3e380bf02a9002603e805b0012000c0314009815207b40f780090dfa1ca402d8155008a0094032806d00fe2bd408a805b03d6002437e815509ce07b40f78729008a009400f80ac802b02a402d90870f8e038a009c01b098a00fc005809e800b00148b3807d140500160548005015d003e39480270119003600180548017022c001c07b00160124001400b800201ec02b812b014a1b9c02b80a500760034009800f012a015c50e80eb014a00ec7518019001600b401b802f1f75002e0528061002a002c07180530e52421c362871d19d2123a00ac5830066013447480ae8017163c03e81a50996002c0698015009a007477140338b0602a416f80ae805f00b423581571fd50066051802d1fd9002e00580f68027003400781e503c2024c02b8a1d034203ac01781570f6607241bf8da8801f0244000807b0106012400980f3007e23e400740138002015c095807b014a004c03080830066006401e8059005a02a4843872900ca033401c9117025a1c6c0654059943a351c7dd8fd3006e161c0548729015e026c7f5403380d601ec041858300020774052809d1dd600e4046802d1889005605b805b0165004e00080a300d201ec07980a50156015c01d8015002600ca02bc0db00f6015c3c480cf011e025c02c87b300de404202cc5bb1359015e06d804980f603ea017cea301a900a60008058803f043406c400f988e02a2005c58f0996016c07c81c11bf20324007800b02750066017801f00323b3a00fc13921963b5a00cc0df005d000e00f807300ea02140cb81950032000c02f80bd01a239d2001c077003e420403a8073000216740cb81950032015c041858f000601e402480830b1e06ac87e80c30052035a03cc58f009206ac56e802921f901de00f908100ea16740398197032a006402b80830002163c04380a70093031c06180ac803316640cd836700921f8407480188007379400180e504da0df407e405780ae01dc75490b31d5501d62ef8075003e01cc04a80012102075403c825d143901e604b81bd0b1e03ac026838d1a1d01d60398001003e01d42ef809900c2025c03c80af02a6105418040d1808a143c2388cb50cca3c2200ccdf90031026600f807501a101de02b80ef19423a9a03ac33b0e12) (q (ReplayFast.packedGroup 4 0xac5688adf01ce2b22002c0fb000a0034004800f0016028451d80070026004400e82290161002600080088017002c000c001002b01740378046800300140008021002d00060d2801f002a01740008071008d00060508b8b0f0e05445db80f1173600145d680190036105c0f585c9034a417c16e80b9000200945bc80e10052010c04480dc802f069400f4007804e06ea000c001000d003605280170019008600080208057000407a402783560032012c0011b99008e0008a1c803f43f4006401d8182003200dc547001900660528bb4802b08540064013814a2c82008c0a51795003603e80bb000229d4050800d00fa000c033400d801a005421a80c500e210c405280011d2e327482f400d814a000400a800500222a0421a800d1506004c3dd8a7c8027029400082dd0292417c05c8005002210d453c8a8100420f3c4fb80130046020401540158002001421a80348027399c007c001006202aa006c00114ea107c541400b800600260028010800f010407f810b11a1001603e8007001246dc02d80050982018a002c00d000e002400284e700fa016c031800b0bbe163c2658580801701ac0094009800e01f402d9087001201ac01c800b0992018a005c09f00160272004c001001200140078d0f0e52016c84380a3055a215a004c05b0e52) (ReplayFast.packedGroup 0 0x2540008015000a024405a80030046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38954 : (runProg 6 (evenMask 217) (s38954,get4 s38954 0) p38954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38954 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3242,(R Z7829 u64 64),(R u1 Z4 1)⟩,⟨(R Z719 u80 80),Z4422,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),Z5542,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6901,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u20 Z153 20),Z3500,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u93 Z1076 93),(R (R Z4780 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),Z6010,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2523 49),Z7182,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3696,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 (R Z1253 u84 84) 88),(R Z5022 u106 106),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z1945,(R Z6398 u64 64),Z1945,Z1945⟩,⟨Z2746,Z7518,Z2746,Z2746⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z3984 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1396,(R (R Z5229 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2197,Z6726,Z2197,Z2197⟩,⟨(R Z2942 u125 125),Z7690,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3305 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u16 (R Z802 u15 15) 16),(R Z4596 u106 106),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u29 Z1564 29),Z5658,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),(R Z6958 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3564,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1131,Z4859,Z1131,Z1131⟩,⟨Z1826,(R Z6098 u64 64),Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z7241,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z360,Z3741,Z360,Z360⟩,⟨Z1316,(R (R Z5069 u15 15) u79 79),Z1316,Z1316⟩,⟨(R Z1974 u104 104),Z6506,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,Z7534,Z2787,Z2787⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4124 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1416,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1416,Z1416⟩,⟨Z2235,Z6774,Z2235,Z2235⟩,⟨Z3037,(R Z7717 u64 64),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z930 u84 84),Z4733,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1645,Z5756,Z1645,Z1645⟩,⟨(R u16 Z2444 16),Z7018,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z262,Z3614,Z262,Z262⟩,⟨(R Z1170 u24 24),Z4911,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1846,Z6194,Z1846,Z1846⟩,⟨(R u113 Z2613 113),(R Z7312 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3824,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1346,Z5151,Z1346,Z1346⟩,⟨Z2043,Z6574,Z2043,Z2043⟩,⟨(R u103 Z2829 103),Z7550,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z580,(R (R Z4209 u15 15) u79 79),Z580,Z580⟩,⟨Z1442,(R (R Z5273 u15 15) u79 79),Z1442,Z1442⟩,⟨Z2253,(R Z6831 u104 104),Z2253,Z2253⟩,⟨(R u60 Z3061 60),Z7748,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3413,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z992 20),Z4759,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1735,Z5865,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z7089,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z287,Z3647,Z287,Z287⟩,⟨Z1200,Z4961,Z1200,Z1200⟩,⟨Z1871,Z6286,Z1871,Z1871⟩,⟨(R (R Z2676 u84 84) u124 124),Z7490,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z491,Z3861,Z491,Z491⟩,⟨Z1374,(R (R Z5209 u15 15) u79 79),Z1374,Z1374⟩,⟨(R u109 Z2122 109),Z6674,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,(R Z7587 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4232 u15 15) u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5309 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2293 u124 124),Z6854,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u126 Z3197 126),(R Z7797 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3258 u125 125),Z7835,(R u1 Z18 1)⟩,⟨(R u16 Z788 16),Z4470,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1529 93),Z5577,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),Z6918,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3510,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1091,Z4815,Z1091,Z1091⟩,⟨Z1800,Z6038,Z1800,Z1800⟩,⟨(R u49 Z2528 49),Z7205,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3712,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1267 29),(R Z5041 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1949,(R Z6418 u104 104),Z1949,Z1949⟩,⟨Z2757,Z7522,Z2757,Z2757⟩⟩,⟨⟨(R Z538 u15 15),Z4032,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1403,(R (R Z5235 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2210,Z6742,Z2210,Z2210⟩,⟨(R Z2971 u62 62),Z7695,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4607,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z5701,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,(R Z6970 u64 64),Z2382,Z2382⟩⟩,⟨⟨(R u1 Z206 1),Z3570,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1135 88),Z4864,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1830,Z6114,Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z7259,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3760,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1328,Z5104,Z1328,Z1328⟩,⟨(R u103 Z2019 103),Z6533,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2802,(R Z7538 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z567,Z4170,Z567,Z567⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5257 u15 15) u79 79),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2239,Z6799,Z2239,Z2239⟩,⟨Z3043,Z7721,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,Z4738,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5796 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2473,Z7025,Z2473,Z2473⟩⟩,⟨⟨Z269,Z3618,Z269,Z269⟩,⟨(R u88 Z1175 88),(R (R Z4922 u15 15) u79 79),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1853,Z6210,Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z7326,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z3828,Z459,Z459⟩,⟨Z1352,Z5160,Z1352,Z1352⟩,⟨Z2047,(R Z6610 u104 104),Z2047,Z2047⟩,⟨Z2835,Z7554,Z2835,Z2835⟩⟩,⟨⟨Z585,(R (R Z4213 u15 15) u79 79),Z585,Z585⟩,⟨(R Z1462 u124 124),(R (R Z5280 u15 15) u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2258 60),Z6837,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3068 60),Z7756,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3427,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z999 20),Z4764,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1751,Z5966,Z1751,Z1751⟩,⟨(R u113 Z2510 113),Z7093,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3654,Z291,Z291⟩,⟨(R u88 Z1235 88),Z4985,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u109 Z1905 109),Z6358,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7494,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,⟨Z1382,(R (R Z5213 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2151,Z6694,Z2151,Z2151⟩,⟨(R u88 Z2879 88),(R Z7606 u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4238 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),(R Z6861 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3202 126),(R Z7805 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3263 u125 125),(R Z7842 u64 64),(R u65 Z22 65)⟩,⟨(R u16 Z792 16),(R Z4527 u106 106),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5599,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2330 45),Z6950,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z176,Z3530,Z176,Z176⟩,⟨(R Z1116 u24 24),Z4839,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1818,Z6058,Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z7209,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3718,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1292 93),(R (R Z5060 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1960,Z6434,Z1960,Z1960⟩,⟨(R u126 Z2771 126),Z7526,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z547,(R (R Z4055 u15 15) u79 79),Z547,Z547⟩,⟨Z1408,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1408,Z1408⟩,⟨Z2218,(R Z6756 u104 104),Z2218,Z2218⟩,⟨Z2999,(R Z7706 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4650 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5718 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2409 109),Z6987,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3579,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,Z4872,Z1140,Z1140⟩,⟨Z1834,Z6142,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R Z7277 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3764,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1333,Z5122,Z1333,Z1333⟩,⟨(R (R u103 Z2024 103) u104 104),Z6542,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2815,(R Z7542 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4198 u15 15) u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u20 Z1427 20),(R (R Z5262 u15 15) u79 79),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2243,Z6807,Z2243,Z2243⟩,⟨(R Z3047 u124 124),(R Z7732 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3376,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,Z4745,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5807,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7039,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z276,Z3633,Z276,Z276⟩,⟨(R u88 Z1180 88),(R (R Z4926 u15 15) u79 79),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1860,Z6242,Z1860,Z1860⟩,⟨(R u60 Z2639 60),(R Z7354 u104 104),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z475,Z3832,Z475,Z475⟩,⟨Z1356,(R Z5174 u106 106),Z1356,Z1356⟩,⟨(R Z2051 u39 39),Z6642,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2852,(R Z7560 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z599,(R (R Z4218 u15 15) u79 79),Z599,Z599⟩,⟨(R u29 Z1468 29),(R (R (R Z5293 u15 15) u79 79) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,Z6841,Z2273,Z2273⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7769 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1009 20),(R (R Z4771 u15 15) u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1762 u106 106),Z5989,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2514 113),Z7122,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z295,Z3672,Z295,Z295⟩,⟨(R u88 Z1242 88),Z4998,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1924,(R Z6370 u104 104),Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z7499,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z509 u106 106),Z3881,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1388,(R (R Z5218 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2158,Z6715,Z2158,Z2158⟩,⟨(R u49 Z2895 49),(R Z7617 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z671,(R (R Z4251 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1494 93),(R Z5489 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2304 45),Z6869,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u126 (R Z3208 u125 125) 126),Z7818,(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3298,(R Z7848 u64 64),(R u65 Z26 65)⟩,⟨(R u16 Z796 16),Z4551,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1553,Z5620,Z1553,Z1553⟩,⟨(R u45 Z2336 45),Z6954,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z185,Z3536,Z185,Z185⟩,⟨(R Z1121 u24 24),(R Z4852 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1822,Z6078,Z1822,Z1822⟩,⟨(R u113 Z2553 113),(R Z7214 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z354,Z3733,Z354,Z354⟩,⟨Z1307,(R (R Z5064 u15 15) u79 79),Z1307,Z1307⟩,⟨Z1970,(R Z6447 u64 64),Z1970,Z1970⟩,⟨(R u126 Z2778 126),(R Z7530 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z559 u79 79),Z4107,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1412,(R (R Z5246 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2222,Z6768,Z2222,Z2222⟩,⟨(R u60 Z3006 60),(R Z7710 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z4670 u106 106),Z926,Z926⟩,⟨(R u88 Z1637 88),Z5742,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2420 109),(R Z7000 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z247,Z3594,Z247,Z247⟩,⟨Z1161,Z4897,Z1161,Z1161⟩,⟨Z1838,Z6170,Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z7307,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3801,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,(R Z5141 u106 106),Z1342,Z1342⟩,⟨(R (R u103 Z2028 103) u104 104),Z6562,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2821 103),Z7546,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4203 u15 15) u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5268 u15 15) u79 79),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 Z2248 60),Z6813,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3054 60),(R Z7741 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z985 u84 84),Z4754,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1712,(R Z5843 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2491 49),Z7085,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z283,Z3641,Z283,Z283⟩,⟨(R u88 Z1184 88),(R (R Z4931 u15 15) u79 79),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1867 u104 104),Z6266,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7371 u104 104),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z483,Z3856,Z483,Z483⟩,⟨Z1360,Z5182,Z1360,Z1360⟩,⟨Z2083,Z6658,Z2083,Z2083⟩,⟨(R (R Z2866 u24 24) u64 64),Z7582,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z606,(R (R (R Z4227 u15 15) u79 79) u106 106),Z606,Z606⟩,⟨(R u29 Z1474 29),(R (R Z5299 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6848 u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7776,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z139,Z3471,Z139,Z139⟩,⟨Z1042,(R (R Z4775 u15 15) u79 79),Z1042,Z1042⟩,⟨(R Z1787 u39 39),(R Z5998 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2518 113),Z7165,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z299,Z3679,Z299,Z299⟩,⟨(R u88 (R Z1249 u84 84) 88),Z5007,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1936,Z6382,Z1936,Z1936⟩,⟨(R u113 Z2720 113),(R Z7514 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z516,Z3885,Z516,Z516⟩,⟨Z1392,(R (R Z5224 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2162,Z6721,Z2162,Z2162⟩,⟨(R u113 Z2928 113),(R Z7626 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z696,Z4355,Z696,Z696⟩,⟨(R u29 Z1501 29),Z5516,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6876,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3233 u64 64),Z7823,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3243,(R Z7831 u64 64),(R u1 Z5 1)⟩,⟨(R Z720 u80 80),Z4426,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),Z5554,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6903,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u20 Z155 20),Z3501,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u93 Z1077 93),(R (R Z4783 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1797 103),Z6018,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2524 49),Z7183,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3707,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1254,Z5025,Z1254,Z1254⟩,⟨Z1946,(R Z6399 u64 64),Z1946,Z1946⟩,⟨Z2750,Z7519,Z2750,Z2750⟩⟩,⟨⟨(R Z534 u15 15),Z4007,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1400,(R (R Z5230 u15 15) u79 79),Z1400,Z1400⟩,⟨Z2198,Z6734,Z2198,Z2198⟩,⟨Z2946,Z7691,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3306 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u16 Z803 16),Z4599,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u29 Z1566 29),Z5662,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6960,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z193 u84 84),Z3566,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 Z1132 88),(R Z4861 u106 106),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1827,(R Z6099 u64 64),Z1827,Z1827⟩,⟨(R u113 Z2558 113),Z7242,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3756,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1321,(R (R Z5072 u15 15) u79 79),Z1321,Z1321⟩,⟨(R Z1976 u104 104),Z6510,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2791,Z7535,Z2791,Z2791⟩⟩,⟨⟨(R Z564 u79 79),Z4138,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u60 Z1417 60),(R (R Z5252 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2236,Z6793,Z2236,Z2236⟩,⟨Z3038,Z7718,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z931 u84 84),(R (R Z4734 u15 15) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u88 Z1647 88),Z5757,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u16 Z2453 16),(R Z7021 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z263,Z3615,Z263,Z263⟩,⟨(R Z1171 u24 24),Z4915,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1847,Z6198,Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z7313,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3825,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z5152,Z1347,Z1347⟩,⟨Z2044,Z6578,Z2044,Z2044⟩,⟨(R u103 Z2830 103),(R Z7551 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4210 u15 15) u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1445,(R (R Z5276 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u60 Z2254 60),Z6832,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3062 60),Z7750,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3417,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z993 20),(R Z4761 u106 106),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1736,Z5954,Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z7090,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z288,Z3649,Z288,Z288⟩,⟨(R u88 Z1229 88),Z4974,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u45 Z1879 45),(R Z6290 u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2677 u84 84),Z7491,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z496,Z3862,Z496,Z496⟩,⟨Z1375,(R (R Z5210 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u109 Z2128 109),Z6678,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2873 88),Z7591,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4234 u15 15) u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1485 93),Z5426,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6856 u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u126 Z3198 126),(R Z7799 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3259 u125 125),(R Z7836 u64 64),(R u65 Z19 65)⟩,⟨(R u16 Z789 16),Z4516,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5580,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2326 109),Z6946,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z163,Z3512,Z163,Z163⟩,⟨Z1095,(R Z4831 u106 106),Z1095,Z1095⟩,⟨(R u103 Z1808 103),Z6046,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2530 49),Z7206,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z332,Z3713,Z332,Z332⟩,⟨(R u93 Z1281 93),Z5047,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1950,Z6422,Z1950,Z1950⟩,⟨(R u126 Z2762 126),(R Z7523 u104 104),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z541,Z4035,Z541,Z541⟩,⟨Z1404,(R (R Z5236 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2211,Z6743,Z2211,Z2211⟩,⟨(R u126 Z2979 126),(R Z7697 u104 104),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4608,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),Z5708,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z6982,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3572,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1136 88),(R Z4869 u106 106),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1831,Z6118,Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R Z7266 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3761,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1329,Z5110,Z1329,Z1329⟩,⟨(R u103 Z2021 103),Z6534,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2805,(R Z7539 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z568,(R (R Z4194 u15 15) u79 79),Z568,Z568⟩,⟨(R u60 Z1423 60),(R (R Z5258 u15 15) u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2240,Z6800,Z2240,Z2240⟩,⟨Z3044,(R Z7722 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,Z4741,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5797 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u104 104),(R Z7026 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z270,Z3619,Z270,Z270⟩,⟨(R u88 Z1177 88),(R (R Z4923 u15 15) u79 79),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1854,Z6214,Z1854,Z1854⟩,⟨Z2626,(R Z7345 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z463,Z3829,Z463,Z463⟩,⟨Z1353,Z5164,Z1353,Z1353⟩,⟨Z2048,Z6630,Z2048,Z2048⟩,⟨Z2840,Z7555,Z2840,Z2840⟩⟩,⟨⟨Z593,(R (R Z4214 u15 15) u79 79),Z593,Z593⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5281 u15 15) u79 79),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2259 60),(R Z6838 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3072 60),Z7757,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1003 20),Z4767,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1759 u106 106),Z5974,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2511 113),(R Z7094 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3656,Z292,Z292⟩,⟨(R u88 Z1236 88),Z4986,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z1906 109),Z6362,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,Z7495,Z2681,Z2681⟩⟩,⟨⟨Z506,Z3868,Z506,Z506⟩,⟨Z1383,(R (R (R Z5215 u15 15) u79 79) u106 106),Z1383,Z1383⟩,⟨Z2152,(R Z6709 u64 64),Z2152,Z2152⟩,⟨(R u88 Z2881 88),(R (R Z7611 u64 64) u104 104),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4239 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5464,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7806 u104 104),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3292 126),Z7844,(R u65 Z23 65)⟩,⟨(R u16 Z793 16),(R Z4528 u106 106),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1534 93),Z5603,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),(R Z6951 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z178,Z3531,Z178,Z178⟩,⟨(R Z1117 u24 24),Z4844,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1819,Z6062,Z1819,Z1819⟩,⟨(R u113 Z2550 113),Z7211,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3719,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),(R (R Z5061 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1967,Z6438,Z1967,Z1967⟩,⟨(R u126 Z2774 126),Z7527,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z548,(R (R Z4056 u15 15) u79 79),Z548,Z548⟩,⟨Z1409,(R (R Z5241 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2219,Z6757,Z2219,Z2219⟩,⟨(R u60 Z3002 60),(R Z7707 u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z883,(R Z4654 u106 106),Z883,Z883⟩,⟨(R Z1604 u79 79),Z5719,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6988,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,(R Z4883 u106 106),Z1146,Z1146⟩,⟨Z1835,Z6146,Z1835,Z1835⟩,⟨(R u49 Z2590 49),Z7281,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3765,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1335,Z5132,Z1335,Z1335⟩,⟨(R (R u103 Z2025 103) u104 104),Z6546,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2816 103),(R Z7543 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4199 u15 15) u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z5263 u15 15) u79 79),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2244,(R Z6810 u104 104),Z2244,Z2244⟩,⟨(R Z3048 u124 124),(R Z7733 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3380,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,Z4746,Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5810,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7054,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z277,Z3635,Z277,Z277⟩,⟨(R u88 Z1181 88),(R (R Z4927 u15 15) u79 79),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1864,Z6250,Z1864,Z1864⟩,⟨(R u60 Z2645 60),Z7356,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z478,Z3840,Z478,Z478⟩,⟨Z1357,(R Z5177 u106 106),Z1357,Z1357⟩,⟨(R Z2052 u39 39),(R Z6649 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7563 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z600,(R (R Z4219 u15 15) u79 79),Z600,Z600⟩,⟨(R u29 Z1469 29),(R (R (R Z5294 u15 15) u79 79) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2275,Z6842,Z2275,Z2275⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7770 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u20 Z1011 20) u24 24),(R (R Z4772 u15 15) u79 79),(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨(R Z1763 u106 106),Z5990,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2515 113),Z7124,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z296,Z3674,Z296,Z296⟩,⟨(R u88 Z1243 88),Z5001,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1925,(R Z6371 u104 104),Z1925,Z1925⟩,⟨(R u113 Z2713 113),(R Z7500 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3882,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1389,(R (R Z5221 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2159,Z6717,Z2159,Z2159⟩,⟨Z2916,Z7618,Z2916,Z2916⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4252 u15 15) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1496 93),Z5494,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2305 45),Z6870,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7819,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3299,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u16 Z797 16),Z4552,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1554 29),Z5638,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),Z6955,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3538,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1122 88),Z4854,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1823,Z6082,Z1823,Z1823⟩,⟨(R u113 Z2554 113),Z7216,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3735,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1309,(R (R (R Z5066 u15 15) u79 79) u106 106),Z1309,Z1309⟩,⟨(R Z1971 u104 104),Z6494,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2779,(R Z7531 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4121 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1413,(R (R Z5247 u15 15) u79 79),Z1413,Z1413⟩,⟨Z2223,(R Z6771 u104 104),Z2223,Z2223⟩,⟨(R u60 Z3009 60),Z7712,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3335,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,Z4679,Z927,Z927⟩,⟨Z1639,Z5743,Z1639,Z1639⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7009 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z250,Z3595,Z250,Z250⟩,⟨Z1165,(R (R Z4904 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1839,Z6178,Z1839,Z1839⟩,⟨(R u113 Z2604 113),Z7309,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3811,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1343,Z5144,Z1343,Z1343⟩,⟨(R u103 Z2029 103),(R Z6565 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2822,Z7547,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4204 u15 15) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u60 Z1432 60),(R (R (R Z5270 u15 15) u79 79) u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2249,(R Z6817 u64 64),Z2249,Z2249⟩,⟨(R u60 Z3055 60),(R Z7742 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3386,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z986 u84 84),Z4755,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1723,(R Z5846 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2492 49),Z7086,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z284,Z3642,Z284,Z284⟩,⟨Z1186,(R (R Z4932 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1868,Z6270,Z1868,Z1868⟩,⟨Z2660,Z7381,Z2660,Z2660⟩⟩,⟨⟨Z485,Z3858,Z485,Z485⟩,⟨Z1368,Z5183,Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z6662,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,Z7583,Z2867,Z2867⟩⟩,⟨⟨Z607,(R (R Z4229 u15 15) u79 79),Z607,Z607⟩,⟨(R u29 Z1475 29),(R (R Z5302 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2290 u106 106),Z6849,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7778,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z141,Z3472,Z141,Z141⟩,⟨(R u29 Z1044 29),(R (R (R Z4777 u15 15) u79 79) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),Z6001,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2519 113),Z7174,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3689,Z300,Z300⟩,⟨(R u88 (R Z1250 u84 84) 88),Z5012,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z1937,Z6383,Z1937,Z1937⟩,⟨(R Z2731 u125 125),Z7515,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z522,Z3886,Z522,Z522⟩,⟨Z1393,(R (R Z5225 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2189,Z6722,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R Z7632 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z714,Z4374,Z714,Z714⟩,⟨(R u29 Z1502 29),Z5527,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),(R Z6883 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),Z7825,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3245,(R Z7832 u64 64),(R u1 Z12 1)⟩,⟨(R Z721 u80 80),Z4451,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5567 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z6906,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u20 Z158 20),Z3505,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1082 93),Z4808,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1798 103),Z6022,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2525 49),Z7202,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3708,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨(R u29 Z1255 29),(R Z5036 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,Z6406,Z1947,Z1947⟩,⟨Z2753,Z7520,Z2753,Z2753⟩⟩,⟨⟨Z536,Z4015,Z536,Z536⟩,⟨Z1401,(R (R Z5231 u15 15) u79 79),Z1401,Z1401⟩,⟨Z2199,Z6735,Z2199,Z2199⟩,⟨(R u60 Z2949 60),Z7692,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3310,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4603,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5675,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6961,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z194,Z3568,Z194,Z194⟩,⟨(R u88 Z1133 88),Z4862,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1828,Z6102,Z1828,Z1828⟩,⟨Z2575,Z7243,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z364 16),Z3758,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1323,Z5091,Z1323,Z1323⟩,⟨(R u103 Z2015 103),Z6514,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2794,Z7536,Z2794,Z2794⟩⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,⟨(R u20 Z1418 20),(R (R Z5253 u15 15) u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2237,Z6795,Z2237,Z2237⟩,⟨Z3041,Z7719,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z932 u84 84),Z4736,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u88 Z1650 88),(R Z5769 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2456 u64 64),Z7022,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z267,Z3616,Z267,Z267⟩,⟨(R Z1172 u24 24),Z4916,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1848,(R Z6202 u104 104),Z1848,Z1848⟩,⟨(R u113 Z2615 113),Z7314,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3826,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,Z5156,Z1348,Z1348⟩,⟨Z2045,Z6582,Z2045,Z2045⟩,⟨(R u103 Z2832 103),Z7552,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4211 u15 15) u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1451,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1451,Z1451⟩,⟨Z2255,Z6833,Z2255,Z2255⟩,⟨(R u60 Z3066 60),Z7752,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3422,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z997 20),Z4762,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1737,Z5958,Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z7091,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3651,Z289,Z289⟩,⟨(R u88 Z1230 88),Z4980,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u45 Z1880 45),Z6350,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7492,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z497,Z3863,Z497,Z497⟩,⟨Z1377,(R (R Z5211 u15 15) u79 79),Z1377,Z1377⟩,⟨(R Z2133 u106 106),Z6682,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2875 88),(R Z7597 u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4235 u15 15) u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1486 93),Z5438,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),(R Z6857 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u126 Z3199 126),(R (R Z7802 u64 64) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3260 u125 125),Z7838,(R u65 Z20 65)⟩,⟨(R u16 Z790 16),Z4520,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1531 93),Z5593,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6948,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z172,Z3527,Z172,Z172⟩,⟨Z1114,Z4833,Z1114,Z1114⟩,⟨(R u103 Z1809 103),Z6047,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),(R Z7207 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3715,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1286 93),(R (R Z5058 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1956,Z6426,Z1956,Z1956⟩,⟨(R u126 Z2768 126),Z7524,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z542,Z4050,Z542,Z542⟩,⟨Z1406,(R (R Z5237 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2212,Z6753,Z2212,Z2212⟩,⟨(R u126 Z2990 126),Z7699,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4619,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5711,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),(R Z6984 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1137 88),Z4870,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1832,Z6126,Z1832,Z1832⟩,⟨(R u49 Z2587 49),Z7272,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z380,Z3762,Z380,Z380⟩,⟨Z1330,Z5116,Z1330,Z1330⟩,⟨(R u103 Z2022 103),(R Z6538 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2808 u39 39),(R Z7540 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z569,(R (R Z4195 u15 15) u79 79),Z569,Z569⟩,⟨(R u20 Z1424 20),(R (R Z5259 u15 15) u79 79),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2241,Z6801,Z2241,Z2241⟩,⟨Z3045,Z7725,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z87,Z3373,Z87,Z87⟩,⟨(R u20 Z941 20),Z4742,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5802,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7029,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z273,Z3620,Z273,Z273⟩,⟨(R u88 Z1178 88),(R (R Z4924 u15 15) u79 79),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1858,Z6226,Z1858,Z1858⟩,⟨Z2628,Z7346,Z2628,Z2628⟩⟩,⟨⟨Z471,Z3830,Z471,Z471⟩,⟨Z1354,(R Z5172 u106 106),Z1354,Z1354⟩,⟨Z2049,Z6634,Z2049,Z2049⟩,⟨Z2843,(R Z7556 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z594,(R (R Z4215 u15 15) u79 79),Z594,Z594⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5284 u15 15) u79 79),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2261 60),Z6839,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7758 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3452,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1004 20),(R (R Z4769 u15 15) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1760 u106 106),Z5978,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2512 113),Z7101,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3658,Z293,Z293⟩,⟨(R u88 Z1237 88),Z4991,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6366,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),Z7496,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z507 u106 106),Z3875,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1384,(R (R Z5216 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2156,Z6713,Z2156,Z2156⟩,⟨(R u88 Z2884 88),Z7612,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4240 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z5468,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),Z6863,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7807 u64 64) u104 104),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3293 126),Z7846,(R u65 Z24 65)⟩,⟨(R u16 Z794 16),Z4532,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5612,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2333 45),Z6952,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z180,Z3533,Z180,Z180⟩,⟨(R Z1118 u24 24),Z4848,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1820,(R Z6070 u104 104),Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z7212,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3722,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1299 93),(R (R Z5062 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1968,(R Z6445 u64 64),Z1968,Z1968⟩,⟨(R u126 Z2775 126),Z7528,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z554,Z4087,Z554,Z554⟩,⟨Z1410,(R (R Z5242 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2220,Z6758,Z2220,Z2220⟩,⟨(R u60 Z3003 60),(R Z7708 u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z894 20),(R Z4655 u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1606,Z5721,Z1606,Z1606⟩,⟨(R u109 Z2411 109),Z6990,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,Z4889,Z1148,Z1148⟩,⟨Z1836,Z6150,Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z7285,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3767,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1336,Z5133,Z1336,Z1336⟩,⟨(R (R u103 Z2026 103) u104 104),Z6550,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2818,(R Z7544 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z573,(R (R Z4200 u15 15) u79 79),Z573,Z573⟩,⟨(R u60 Z1429 60),(R (R Z5264 u15 15) u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2245 60),Z6811,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3049 u124 124),Z7734,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z983 u84 84),Z4747,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5838 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7082,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z281,Z3637,Z281,Z281⟩,⟨(R u88 Z1182 88),(R (R Z4928 u15 15) u79 79),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1865 u104 104),Z6254,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7362 u104 104),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z480,Z3847,Z480,Z480⟩,⟨Z1358,Z5178,Z1358,Z1358⟩,⟨(R Z2053 u39 39),(R Z6651 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7566 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z601,(R (R Z4220 u15 15) u79 79),Z601,Z601⟩,⟨(R u29 Z1470 29),(R (R (R Z5297 u15 15) u79 79) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2277,Z6846,Z2277,Z2277⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7774 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1013 20),(R (R Z4773 u15 15) u79 79),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1765,Z5993,Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z7154,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z297,Z3675,Z297,Z297⟩,⟨(R u88 Z1247 88),Z5002,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1927,Z6374,Z1927,Z1927⟩,⟨(R u113 Z2714 113),Z7512,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z511 u106 106),Z3883,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1390,(R (R Z5222 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2160,Z6718,Z2160,Z2160⟩,⟨(R u113 Z2921 113),(R Z7622 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z683 16),Z4334,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5499,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2306 45),Z6872,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z7821,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3300,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u16 (R Z798 u15 15) 16),Z4554,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u29 Z1555 29),Z5646,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6956,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3540,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1124 88),Z4855,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1824,Z6094,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z7221,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z357,Z3737,Z357,Z357⟩,⟨Z1310,(R (R Z5067 u15 15) u79 79),Z1310,Z1310⟩,⟨(R Z1972 u104 104),Z6498,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2780 126),Z7532,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4122 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1414,(R (R Z5248 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2224,Z6772,Z2224,Z2224⟩,⟨Z3018,Z7714,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,Z4707,Z928,Z928⟩,⟨(R u88 Z1641 88),Z5746,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2435,(R Z7010 u104 104),Z2435,Z2435⟩⟩,⟨⟨Z256,Z3596,Z256,Z256⟩,⟨Z1167,Z4906,Z1167,Z1167⟩,⟨Z1842,Z6182,Z1842,Z1842⟩,⟨(R u113 Z2605 113),Z7310,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,Z5147,Z1344,Z1344⟩,⟨Z2041,(R Z6570 u104 104),Z2041,Z2041⟩,⟨(R u103 Z2823 103),Z7548,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4207 u15 15) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5271 u15 15) u79 79),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u60 Z2250 60),Z6829,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3056 60),(R Z7746 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3390,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z988,Z4757,Z988,Z988⟩,⟨Z1730,Z5853,Z1730,Z1730⟩,⟨(R u49 Z2493 49),(R Z7087 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z285,Z3644,Z285,Z285⟩,⟨Z1187,(R (R Z4933 u15 15) u79 79),Z1187,Z1187⟩,⟨(R Z1869 u104 104),Z6274,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,(R Z7382 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z486,Z3859,Z486,Z486⟩,⟨Z1369,Z5186,Z1369,Z1369⟩,⟨(R u45 Z2089 45),Z6666,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2868,Z7584,Z2868,Z2868⟩⟩,⟨⟨Z611,(R (R Z4230 u15 15) u79 79),Z611,Z611⟩,⟨(R u29 Z1477 29),(R (R Z5303 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6850,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u126 Z3195 126),Z7785,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3493,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u29 Z1057 29),(R (R Z4778 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1789,Z6002,Z1789,Z1789⟩,⟨(R u113 Z2521 113),Z7177,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3690,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u88 Z1251 88),(R Z5014 u106 106),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z1940,Z6386,Z1940,Z1940⟩,⟨Z2734,Z7516,Z2734,Z2734⟩⟩,⟨⟨Z528,(R (R Z3982 u15 15) u79 79),Z528,Z528⟩,⟨Z1394,(R (R Z5226 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2193,(R Z6723 u104 104),Z2193,Z2193⟩,⟨(R u113 Z2934 113),Z7688,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z715,Z4402,Z715,Z715⟩,⟨(R u29 Z1503 29),Z5532,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z6887,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),Z7827,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3246,Z7833,(R u1 Z15 1)⟩,⟨Z722,Z4455,Z722,Z722⟩,⟨(R u93 Z1528 93),Z5572,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),Z6911,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3506,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1083 93),Z4814,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1799,(R Z6026 u64 64),Z1799,Z1799⟩,⟨(R u49 Z2527 49),Z7204,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z329,Z3710,Z329,Z329⟩,⟨(R u29 Z1266 29),(R Z5037 u106 106),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1948,Z6410,Z1948,Z1948⟩,⟨(R Z2756 u62 62),(R Z7521 u64 64),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z537 u15 15),Z4031,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1402,(R (R Z5234 u15 15) u79 79),Z1402,Z1402⟩,⟨Z2209,Z6737,Z2209,Z2209⟩,⟨(R u60 Z2962 60),Z7694,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨Z35,(R Z3315 u124 124),Z35,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),Z4606,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z5693,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6969,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u1 Z195 1),Z3569,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1134 88),Z4863,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1829,Z6106,Z1829,Z1829⟩,⟨(R u49 Z2578 49),(R Z7257 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z366,Z3759,Z366,Z366⟩,⟨Z1327,Z5097,Z1327,Z1327⟩,⟨(R u103 Z2016 103),Z6518,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2796,Z7537,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z566 16),Z4155,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1420 60),(R (R Z5254 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2238,(R Z6798 u104 104),Z2238,Z2238⟩,⟨Z3042,Z7720,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3355,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z933 u84 84),Z4737,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1655 u80 80),Z5774,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2467,Z7023,Z2467,Z2467⟩⟩,⟨⟨Z268,Z3617,Z268,Z268⟩,⟨(R Z1173 u24 24),Z4917,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1852,Z6206,Z1852,Z1852⟩,⟨(R u113 Z2616 113),Z7318,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z3827,Z455,Z455⟩,⟨Z1349,(R Z5158 u106 106),Z1349,Z1349⟩,⟨Z2046,(R Z6606 u104 104),Z2046,Z2046⟩,⟨(R u103 Z2833 103),Z7553,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4212 u15 15) u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5279 u15 15) u79 79),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2256 60),Z6834,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3067 60),(R Z7753 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3424,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z998 20),Z4763,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1750,Z5962,Z1750,Z1750⟩,⟨(R u113 Z2509 113),Z7092,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3653,Z290,Z290⟩,⟨(R u88 Z1231 88),Z4981,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6351,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7493 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z499,Z3864,Z499,Z499⟩,⟨Z1380,(R (R Z5212 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2150,Z6690,Z2150,Z2150⟩,⟨Z2877,(R Z7605 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4236 u15 15) u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1487 93),Z5449,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),(R Z6858 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z3200 126),(R Z7803 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3261 u125 125),(R Z7839 u64 64),(R u65 Z21 65)⟩,⟨(R u16 Z791 16),(R Z4526 u106 106),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1532 93),Z5598,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,Z6949,Z2329,Z2329⟩⟩,⟨⟨Z174,Z3528,Z174,Z174⟩,⟨Z1115,Z4838,Z1115,Z1115⟩,⟨Z1815,Z6050,Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z7208,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3716,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1287 93),(R (R Z5059 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1957,Z6430,Z1957,Z1957⟩,⟨(R u126 Z2769 126),Z7525,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z546,(R (R Z4054 u15 15) u79 79),Z546,Z546⟩,⟨Z1407,(R (R Z5238 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2217,Z6755,Z2217,Z2217⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7705 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4649 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),Z5716,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6986,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3577,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,Z4871,Z1138,Z1138⟩,⟨Z1833,Z6130,Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z7274,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3763,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1331,Z5117,Z1331,Z1331⟩,⟨(R u103 Z2023 103),Z6541,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2810 u39 39),(R Z7541 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4196 u15 15) u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 Z1426 60),(R (R (R Z5261 u15 15) u79 79) u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2242,(R Z6805 u64 64),Z2242,Z2242⟩,⟨(R Z3046 u124 124),(R Z7726 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z88,Z88⟩,⟨Z962,(R Z4744 u106 106),Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5803,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2484 u80 80),(R Z7036 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z275,Z3632,Z275,Z275⟩,⟨(R u88 Z1179 88),(R (R Z4925 u15 15) u79 79),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1859,Z6238,Z1859,Z1859⟩,⟨(R u60 Z2633 60),Z7353,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z472,Z3831,Z472,Z472⟩,⟨Z1355,(R Z5173 u106 106),Z1355,Z1355⟩,⟨Z2050,Z6638,Z2050,Z2050⟩,⟨Z2846,Z7559,Z2846,Z2846⟩⟩,⟨⟨Z595,(R (R Z4216 u15 15) u79 79),Z595,Z595⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R Z5292 u15 15) u79 79) u106 106),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2264,(R Z6840 u104 104),Z2264,Z2264⟩,⟨(R (R u60 Z3074 60) u64 64),Z7761,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1005 20),(R (R Z4770 u15 15) u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1761,Z5986,Z1761,Z1761⟩,⟨(R u113 Z2513 113),Z7121,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z294,Z3671,Z294,Z294⟩,⟨(R u88 Z1241 88),Z4997,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6369 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2705,Z7498,Z2705,Z2705⟩⟩,⟨⟨(R Z508 u106 106),Z3880,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1385,(R (R Z5217 u15 15) u79 79),Z1385,Z1385⟩,⟨Z2157,Z6714,Z2157,Z2157⟩,⟨Z2893,Z7614,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4250 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z5476,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z6865,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7810 u104 104),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z3294 126),(R Z7847 u64 64),(R u65 Z25 65)⟩,⟨(R u16 Z795 16),Z4539,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5618 u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2334 45),Z6953,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z182,Z3534,Z182,Z182⟩,⟨(R Z1119 u24 24),Z4850,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1821,Z6074,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z7213,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z353,Z3729,Z353,Z353⟩,⟨Z1304,(R (R Z5063 u15 15) u79 79),Z1304,Z1304⟩,⟨Z1969,(R Z6446 u64 64),Z1969,Z1969⟩,⟨(R u126 Z2777 126),Z7529,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z558,Z4100,Z558,Z558⟩,⟨Z1411,(R (R Z5243 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2221,Z6759,Z2221,Z2221⟩,⟨(R u60 Z3005 60),(R Z7709 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R Z4659 u106 106),Z908,Z908⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5733 u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6991 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z244,Z3593,Z244,Z244⟩,⟨Z1160,Z4894,Z1160,Z1160⟩,⟨Z1837,Z6158,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z7286 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,Z3773,Z406,Z406⟩,⟨Z1337,Z5137,Z1337,Z1337⟩,⟨(R (R u103 Z2027 103) u104 104),Z6558,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2819 103),(R (R Z7545 u64 64) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z574,(R (R Z4202 u15 15) u79 79),Z574,Z574⟩,⟨(R u20 Z1430 20),(R (R Z5267 u15 15) u79 79),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2246,Z6812,Z2246,Z2246⟩,⟨(R Z3050 u124 124),Z7735,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z984 u84 84),(R (R Z4751 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5842 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z7084,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z282,Z3639,Z282,Z282⟩,⟨(R u88 Z1183 88),(R (R (R Z4930 u15 15) u79 79) u106 106),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1866 u104 104),Z6258,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u20 Z2647 20),Z7364,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z481,Z3854,Z481,Z481⟩,⟨Z1359,Z5179,Z1359,Z1359⟩,⟨(R Z2055 u39 39),Z6654,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7580 u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z605,(R (R (R Z4226 u15 15) u79 79) u106 106),Z605,Z605⟩,⟨(R u29 Z1473 29),(R (R Z5298 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2286,(R Z6847 u64 64),Z2286,Z2286⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7775 u64 64) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3469,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u20 Z1014 20) u24 24),(R (R Z4774 u15 15) u79 79),(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨(R Z1786 u39 39),Z5994,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2517 113),(R Z7157 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z298,Z3677,Z298,Z298⟩,⟨(R u88 (R Z1248 u84 84) 88),(R Z5005 u106 106),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z1928,Z6378,Z1928,Z1928⟩,⟨(R u113 Z2719 113),Z7513,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z3884,Z512,Z512⟩,⟨Z1391,(R (R Z5223 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2161,Z6720,Z2161,Z2161⟩,⟨(R u113 Z2927 113),Z7625,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z684 16),Z4335,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1500,Z5502,Z1500,Z1500⟩,⟨(R u45 Z2312 45),(R Z6873 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3232 u64 64),(R Z7822 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u126 Z3304 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u16 (R Z799 u15 15) 16),(R Z4595 u106 106),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u29 Z1557 29),Z5657,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6957,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z191 u84 84),Z3563,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1125 88),Z4858,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1825,(R Z6097 u64 64),Z1825,Z1825⟩,⟨(R u113 Z2556 113),(R Z7240 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3739,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1315,(R (R Z5068 u15 15) u79 79),Z1315,Z1315⟩,⟨(R Z1973 u104 104),(R Z6502 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2783,Z7533,Z2783,Z2783⟩⟩,⟨⟨Z562,(R (R Z4123 u15 15) u79 79),Z562,Z562⟩,⟨(R u20 Z1415 20),(R (R Z5249 u15 15) u79 79),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2225,Z6773,Z2225,Z2225⟩,⟨Z3025,Z7716,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z929,Z4719,Z929,Z929⟩,⟨(R u88 Z1643 88),(R Z5754 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u16 Z2442 16),(R (R Z7015 u64 64) u104 104),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z261,Z3613,Z261,Z261⟩,⟨(R Z1169 u24 24),Z4907,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1844,Z6190,Z1844,Z1844⟩,⟨(R u113 Z2612 113),Z7311,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,Z5148,Z1345,Z1345⟩,⟨Z2042,Z6573,Z2042,Z2042⟩,⟨(R u103 Z2827 103),Z7549,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z579,(R (R Z4208 u15 15) u79 79),Z579,Z579⟩,⟨Z1440,(R (R Z5272 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u60 Z2252 60),Z6830,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3060 60),(R (R Z7747 u64 64) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3412,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z991 20),Z4758,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1734,Z5856,Z1734,Z1734⟩,⟨(R u49 Z2505 49),Z7088,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z286,Z3645,Z286,Z286⟩,⟨Z1193,(R (R Z4936 u15 15) u79 79),Z1193,Z1193⟩,⟨(R Z1870 u104 104),Z6278,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2675 u124 124),Z7390,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z488,Z3860,Z488,Z488⟩,⟨Z1370,(R (R Z5208 u15 15) u79 79),Z1370,Z1370⟩,⟨(R u109 Z2121 109),(R Z6670 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2870 88),Z7586,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4231 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5306 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6851,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u126 Z3196 126),Z7789,(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3498,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R u93 Z1070 93),(R (R Z4779 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),Z6006,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2522,(R Z7180 u104 104),Z2522,Z2522⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3691,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u88 (R Z1252 u84 84) 88),Z5015,(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨Z1943,Z6394,Z1943,Z1943⟩,⟨Z2737,Z7517,Z2737,Z2737⟩⟩,⟨⟨Z532,(R (R Z3983 u15 15) u79 79),Z532,Z532⟩,⟨Z1395,(R (R (R Z5228 u15 15) u79 79) u106 106),Z1395,Z1395⟩,⟨Z2196,Z6725,Z2196,Z2196⟩,⟨(R u113 Z2939 113),(R Z7689 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z718 u80 80),Z4404,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),Z5537,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z6896,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z7828,Z3237,Z3237⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38954 ok38954)
