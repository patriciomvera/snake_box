import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s22077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371846801737359360040) (lf 57349) (lf 57349)) (node (lf 12282405043) (lf 140750642700356) (lf 12282405043) (lf 12282405043)) (lf 65426781003799) (lf 3195139)) (node (node (lf 11342520455) (lf 138550143057966) (lf 11342520455) (lf 11342520455)) (node (lf 1548459) (lf 91268860657676) (lf 1548459) (lf 1548459)) (lf 1585320401457348688) (lf 3293509)) (node (node (lf 47832447049751) (lf 139651399532616) (lf 47832447049751) (lf 47832447049751)) (node (lf 125908377247941) (lf 130855037943876) (lf 125908377247941) (lf 125908377247941)) (lf 13282128667113555558440) (lf 138549404860446)) (node (node (lf 127005875364007) (lf 1130533258775068692) (lf 127005875364007) (lf 127005875364007)) (lf 59928820162629) (lf 16577896691) (lf 94564442800158))) (node (node (node (lf 1409359877) (lf 9297942734051098345516) (lf 1409359877) (lf 1409359877)) (node (lf 134702322573477) (lf 138004547862616) (lf 134702322573477) (lf 134702322573477)) (lf 12691792317210438565960) (lf 3326217)) (node (node (lf 9887797121270128132100) (lf 138550545711156) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 532541) (lf 107761669537806) (lf 532541) (lf 532541)) (lf 1990819) (lf 3211609)) (node (node (lf 1515657) (lf 14362083414) (lf 1515657) (lf 1515657)) (node (lf 963880284776317062) (lf 2097240) (lf 963880284776317062) (lf 963880284776317062)) (lf 1941613) (lf 819750800632234030)) (node (node (lf 57727112224777) (lf 11141341222) (lf 57727112224777) (lf 57727112224777)) (lf 8707800064226900869260) (lf 1103514964915290292) (lf 100062001020958))) (node (node (node (lf 11074183301) (lf 109962706092076) (lf 11074183301) (lf 11074183301)) (node (lf 65424633258007) (lf 82472499068936) (lf 65424633258007) (lf 65424633258007)) (lf 1728715) (lf 3408159)) (node (node (lf 1171597) (lf 1144014369366736950) (lf 1171597) (lf 1171597)) (node (lf 4228309039) (lf 108862657576996) (lf 4228309039) (lf 4228309039)) (lf 15638241445) (lf 3211625)) (node (node (lf 1400995) (lf 137997836812296) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 1153035866970128452) (lf 57729796874309) (lf 57729796874309)) (lf 139104127590573) (lf 139648916504640)) (node (node (lf 3154485291) (lf 16845946950) (lf 3154485291) (lf 3154485291)) (lf 6510223437) (lf 1144050110474928310) (lf 13690830878))) (node (node (node (lf 13355786375) (lf 819750793988456494) (lf 13355786375) (lf 13355786375)) (node (lf 35737953542185) (lf 882780299661443080) (lf 35737953542185) (lf 35737953542185)) (lf 14832804045) (lf 3506479)) (node (node (lf 7748434236364146507923) (lf 1144030862041055296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 11140792358) (lf 581699) (lf 581699)) (lf 6912794663) (lf 3506557)) (node (node (lf 8412490009117514285188) (lf 1130531059214909452) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114912455598217) (lf 17248936169) (lf 1335392)) (node (node (lf 1062952877763674276) (lf 2097403) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 64327403610181) (lf 9445872513900345000124) (lf 774711501327269928)))) (node (node (node (node (lf 548871) (lf 9298077839840896450600) (lf 548871) (lf 548871)) (node (lf 16308953267) (lf 1130531063107223622) (lf 16308953267) (lf 16308953267)) (lf 135804116164807) (lf 3293443)) (node (node (lf 1384585) (lf 918833285130879028) (lf 1384585) (lf 1384585)) (node (lf 1564843) (lf 9395961868) (lf 1564843) (lf 1564843)) (lf 827459) (lf 3260743)) (node (node (lf 12282159239) (lf 117661435084876) (lf 12282159239) (lf 12282159239)) (node (lf 8412634141899923931268) (lf 13288276038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257865) (lf 900827139132686376)) (node (node (lf 8486285992611741450374) (lf 1130494776001740822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 100344237589254090412032012) (lf 68727329169461) (lf 918829986595848222))) (node (node (node (lf 2483134469) (lf 7896017206044386557996) (lf 2483134469) (lf 2483134469)) (node (lf 134702322458773) (lf 17180876888) (lf 134702322458773) (lf 134702322458773)) (lf 1549291054346960968) (lf 3277077)) (node (node (lf 13758472325) (lf 100062001102902) (lf 13758472325) (lf 13758472325)) (node (lf 8389107765) (lf 90169885884436) (lf 8389107765) (lf 8389107765)) (lf 7852597349) (lf 3359067)) (node (node (lf 156136825651220) (lf 16912449632) (lf 156136825651220) (lf 156136825651220)) (node (lf 1646665) (lf 17181868148) (lf 1646665) (lf 1646665)) (lf 16980484331) (lf 12080930868)) (node (node (lf 128104447402149) (lf 1130512369261789222) (lf 128104447402149) (lf 128104447402149)) (lf 5436432399) (lf 69826975031351) (lf 112155286831134))) (node (node (node (lf 1105927) (lf 918828888426643500) (lf 1105927) (lf 1105927)) (node (lf 135802102669463) (lf 107761266884616) (lf 135802102669463) (lf 135802102669463)) (lf 1663131) (lf 3522847)) (node (node (lf 1155209) (lf 109957605818432) (lf 1155209) (lf 1155209)) (node (lf 8523341871) (lf 129753378816036) (lf 8523341871) (lf 8523341871)) (lf 16443547845) (lf 3178861)) (node (node (lf 88255274378863047984037892) (lf 1130537656016338952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 1153055658179723332) (lf 57729259970569) (lf 57729259970569)) (lf 8523735087) (lf 13423370312)) (node (node (lf 11745452171) (lf 2056280) (lf 11745452171) (lf 11745452171)) (lf 14027432137) (lf 2072827) (lf 14227767326))) (node (node (node (lf 11208417415) (lf 954858784151830574) (lf 11208417415) (lf 11208417415)) (node (lf 12416639145) (lf 891787498916200456) (lf 12416639145) (lf 12416639145)) (lf 794719) (lf 3359035)) (node (node (lf 3556941829) (lf 138546787385408) (lf 3556941829) (lf 3556941829)) (node (lf 1630403) (lf 107764488110136) (lf 1630403) (lf 1630403)) (lf 15638257831) (lf 3408255)) (node (node (lf 30239724216359) (lf 10403037198) (lf 30239724216359) (lf 30239724216359)) (lf 936859236700815496) (lf 15906709713) (lf 16912449603)) (node (node (lf 1433647) (lf 1130531062167699512) (lf 1433647) (lf 1433647)) (lf 134705007206597) (lf 14093884496544902398014) (lf 95668786282536)))) (node (node (node (node (lf 1335429) (lf 117659019165736) (lf 1335429) (lf 1335429)) (node (lf 64324987412501) (lf 140750776918086) (lf 64324987412501) (lf 64324987412501)) (lf 1108007568553951382) (lf 3449251)) (node (node (lf 1006739467) (lf 1144013269854847028) (lf 1006739467) (lf 1006739467)) (node (lf 1466523) (lf 90169483231246) (lf 1466523) (lf 1466523)) (lf 1925349) (lf 3457357)) (node (node (lf 1237141) (lf 138552156323916) (lf 1237141) (lf 1237141)) (node (lf 5839069255) (lf 17181491270) (lf 5839069255) (lf 5839069255)) (lf 128108474212521) (lf 11275624488)) (node (node (lf 31338833174565) (lf 1130511268676403222) (lf 31338833174565) (lf 31338833174565)) (lf 121510062301381) (lf 134706483601589) (lf 1135002771930857502))) (node (node (node (lf 4630814725) (lf 819749696624312364) (lf 4630814725) (lf 4630814725)) (node (lf 9002839869819446395028) (lf 1130537662458789992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810643) (lf 3326231)) (node (node (lf 2080497675) (lf 918834385984782390) (lf 2080497675) (lf 2080497675)) (node (lf 12685058221) (lf 7231862349700968775702) (lf 12685058221) (lf 12685058221)) (lf 7315693637) (lf 3318163)) (node (node (lf 1288081174635470862) (lf 1130484879457419272) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 40136939708425) (lf 1153030368606601272) (lf 40136939708425) (lf 40136939708425)) (lf 139104127639725) (lf 963877534855512118)) (node (node (lf 128105521160357) (lf 1130533259983028262) (lf 128105521160357) (lf 128105521160357)) (lf 5033746447) (lf 140204310323415) (lf 524318))) (node (node (node (lf 4764803079) (lf 116559775957036) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925158) (lf 127552476479496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389402717) (lf 3309861)) (node (node (lf 114358739894408) (lf 963882476215304256) (lf 114358739894408) (lf 114358739894408)) (node (lf 17114325167) (lf 17181212708) (lf 17114325167) (lf 17114325167)) (lf 7449944167) (lf 3195253)) (node (node (lf 125905692598437) (lf 1130484879725854732) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745161) (lf 1044943972181147718) (lf 57730333745161) (lf 57730333745161)) (lf 16040911023) (lf 1135019264605519939)) (node (node (lf 59926403915789) (lf 16846258284) (lf 59926403915789) (lf 59926403915789)) (lf 102158438002440724053245970) (lf 2072701) (lf 1144031961552699422))) (node (node (node (lf 1122313) (lf 7527172397661583638574) (lf 1122313) (lf 1122313)) (node (lf 1007677) (lf 8560226073697495678984) (lf 1007677) (lf 1007677)) (lf 8523604055) (lf 3408193)) (node (node (lf 12147925139) (lf 1144052852273938496) (lf 12147925139) (lf 12147925139)) (node (lf 46734412161093) (lf 127555697705016) (lf 46734412161093) (lf 46734412161093)) (lf 16577781959) (lf 92369916026920)) (node (node (lf 88859811120682653817520134) (lf 1130494775867523092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1044949476249731208) (lf 140753462198504) (lf 92365419511838)) (node (node (lf 131403384938639) (lf 1130512371275055172) (lf 131403384938639) (lf 131403384938639)) (lf 1098999269653364884) (lf 9445881521099734106334) (lf 819747497601056808)))) (node (node (node (node (lf 1335435) (lf 138549740404776) (lf 1335435) (lf 1335435)) (node (lf 93089501971846011145191444) (lf 1130533262801600592) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 53332287348821) (lf 3178761)) (node (node (lf 3020005387) (lf 9371864822732938641460) (lf 3020005387) (lf 3020005387)) (node (lf 2056347) (lf 738668410120208398) (lf 2056347) (lf 2056347)) (lf 1925351) (lf 3342675)) (node (node (lf 12416376969) (lf 14227865684) (lf 12416376969) (lf 12416376969)) (node (lf 118210990497927) (lf 17181573200) (lf 118210990497927) (lf 118210990497927)) (lf 16040960235) (lf 810742501865848876)) (node (node (lf 57728185999399) (lf 1130537656955863062) (lf 57728185999399) (lf 57728185999399)) (lf 121509793800333) (lf 134705544077493) (lf 12080021534))) (node (node (node (lf 13221568645) (lf 94564442964012) (lf 13221568645) (lf 13221568645)) (node (lf 31339772796951) (lf 1130537662861443182) (lf 31339772796951) (lf 31339772796951)) (lf 1827027) (lf 3473693)) (node (node (lf 11745222795) (lf 963870382258569270) (lf 11745222795) (lf 11745222795)) (node (lf 4362592311) (lf 17181098006) (lf 4362592311) (lf 4362592311)) (lf 6778560549) (lf 3514795)) (node (node (lf 352291) (lf 1130504670667014152) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 891820484265033796) (lf 57730333745223) (lf 57730333745223)) (lf 16980484301) (lf 117653516058659)) (node (node (lf 1044928033423917192) (lf 16845832248) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12322920488879407054862) (lf 1144050111280365782) (lf 13422362654))) (node (node (node (lf 4764917767) (lf 1144008871808598060) (lf 4764917767) (lf 4764917767)) (node (lf 9076653868811560468630) (lf 17180983304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 761941) (lf 3309863)) (node (node (lf 5570207763) (lf 1144026463994478656) (lf 5570207763) (lf 5570207763)) (node (lf 175926223028284) (lf 101166210285606) (lf 175926223028284) (lf 175926223028284)) (lf 7449927751) (lf 3375485)) (node (node (lf 99517413499013) (lf 16845471756) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035271) (lf 140751447720016) (lf 128107132035271) (lf 128107132035271)) (lf 1144045712696983726) (lf 14362001475)) (node (node (lf 95119232770189) (lf 16846323828) (lf 95119232770189) (lf 95119232770189)) (lf 14430134419) (lf 141304224719085) (lf 16912449566))) (node (node (node (lf 9740205152082650513412) (lf 954858784957300782) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 417835) (lf 1153049057083326472) (lf 417835) (lf 417835)) (lf 8523603999) (lf 3547567)) (node (node (lf 14295408773) (lf 116561655005256) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115941660810297348) (lf 114362363281476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1908841) (lf 10939269150)) (node (node (lf 100616656707719) (lf 1130511268542185492) (lf 100616656707719) (lf 100616656707719)) (lf 13758980235) (lf 140753327947984) (lf 94562295316510)) (node (node (lf 1071961176664260750) (lf 1130531062973005892) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1761367) (lf 9408965512754617893054) (lf 7822320299542938452008))))) (node (node (node (node (node (lf 155653) (lf 7822338313941447966760) (lf 155653) (lf 155653)) (node (lf 12148170899) (lf 140754334285892) (lf 12148170899) (lf 12148170899)) (lf 65426780905495) (lf 3219847)) (node (node (lf 1122437) (lf 139649654702126) (lf 1122437) (lf 1122437)) (node (lf 1548443) (lf 107761535320076) (lf 1548443) (lf 1548443)) (lf 1585320401457315920) (lf 3342661)) (node (node (lf 10256777044238822162438) (lf 954875277631717452) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 117111747289221) (lf 135253084520516) (lf 117111747289221) (lf 117111747289221)) (lf 13282128667113555558440) (lf 139648916504606)) (node (node (lf 127005875298439) (lf 1130534358286712852) (lf 127005875298439) (lf 127005875298439)) (lf 44535388872717) (lf 16577880275) (lf 11543085086))) (node (node (node (lf 2483101701) (lf 810742495222071340) (lf 2483101701) (lf 2483101701)) (node (lf 103916265447589) (lf 138004682096728) (lf 103916265447589) (lf 103916265447589)) (lf 1549291054346977364) (lf 3178765)) (node (node (lf 11610988683) (lf 139650057355316) (lf 11610988683) (lf 11610988683)) (node (lf 8389140541) (lf 9530179598) (lf 8389140541) (lf 8389140541)) (lf 8929278100447367282850) (lf 3277145)) (node (node (lf 101165137297544) (lf 1144031961552781398) (lf 101165137297544) (lf 101165137297544)) (node (lf 1035937878814244998) (lf 17181769832) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 68726792478765) (lf 95668450885678)) (node (node (lf 57728185999369) (lf 16845684774) (lf 57728185999369) (lf 57728185999369)) (lf 8707854109071898132620) (lf 9298262528114529304756) (lf 12214255646))) (node (node (node (lf 13221666949) (lf 9298059827641410191404) (lf 13221666949) (lf 13221666949)) (node (lf 65424633159703) (lf 90169080578056) (lf 65424633159703) (lf 65424633159703)) (lf 2056403) (lf 3440927)) (node (node (lf 1171593) (lf 138550679928886) (lf 1171593) (lf 1171593)) (node (lf 4228309023) (lf 114360215797796) (lf 4228309023) (lf 4228309023)) (lf 16443613413) (lf 3260777)) (node (node (lf 1466531) (lf 1130531058946473992) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 1044942872669519940) (lf 44535120437257) (lf 44535120437257)) (lf 139104127393965) (lf 918844288233209928)) (node (node (lf 11745468587) (lf 13959913552) (lf 11745468587) (lf 11745468587)) (lf 6510223433) (lf 9372058511608756486326) (lf 1135019264605519902))) (node (node (node (lf 10134610055) (lf 819750796135940142) (lf 10134610055) (lf 10134610055)) (node (lf 1405154423445291048) (lf 8560172030501967134728) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 16980353237) (lf 3391797)) (node (node (lf 1220629) (lf 117654187327552) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 127554489745446) (lf 614467) (lf 614467)) (lf 16040927463) (lf 3539325)) (node (node (lf 8412526037914533249156) (lf 1130537656284774412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 128106595131529) (lf 16040927441) (lf 786499)) (node (node (lf 1062944631225090188) (lf 1130511270958104632) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 48933972254741) (lf 9445872513899808129212) (lf 94569274638376)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896161319033439420456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 1130534361642156102) (lf 1482805) (lf 1482805)) (lf 135804653068487) (lf 3326211)) (node (node (lf 1646729) (lf 98962489475124) (lf 1646729) (lf 1646729)) (node (lf 1564827) (lf 135249326424076) (lf 1564827) (lf 1564827)) (lf 843843) (lf 3293511)) (node (node (lf 14429642887) (lf 13690994764) (lf 14429642887) (lf 14429642887)) (node (lf 8412670170696942895236) (lf 127556637229126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257833) (lf 954870334661230632)) (node (node (lf 8486322021408760414342) (lf 10403102742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 100344827939109294114947084) (lf 13724904574675183108148) (lf 954858784151683102))) (node (node (node (lf 4630618117) (lf 98967589650476) (lf 4630618117) (lf 4630618117)) (node (lf 6936804533563976614036) (lf 17181925464) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778333) (lf 3162391)) (node (node (lf 13758734477) (lf 12214337590) (lf 13758734477) (lf 13758734477)) (node (lf 499757) (lf 6789140490831622602772) (lf 499757) (lf 499757)) (lf 7047258181) (lf 3391835)) (node (node (lf 156136825651212) (lf 17046683744) (lf 156136825651212) (lf 156136825651212)) (node (lf 44535120453701) (lf 17181884534) (lf 44535120453701) (lf 44535120453701)) (lf 15906726093) (lf 1135006070465912884)) (node (node (lf 101716168335497) (lf 1130517866820010022) (lf 101716168335497) (lf 101716168335497)) (lf 7449747527) (lf 140204310421719) (lf 116553870213150))) (node (node (node (lf 1006706695) (lf 112161729380396) (lf 1006706695) (lf 1006706695)) (node (lf 135802505322663) (lf 108860778528776) (lf 135802505322663) (lf 135802505322663)) (lf 9224371956932425629850) (lf 3178789)) (node (node (lf 14026907785) (lf 13422362688) (lf 14026907785) (lf 14026907785)) (node (lf 8523341855) (lf 130852890460196) (lf 8523341855) (lf 8523341855)) (lf 16443547813) (lf 3195245)) (node (node (lf 88255274414891845003001860) (lf 1130538755527983112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333810761) (lf 936857580050448454) (lf 57730333810761) (lf 57730333810761)) (lf 17114718443) (lf 1135017065582231619)) (node (node (lf 15772016811) (lf 15570526312) (lf 15772016811) (lf 15772016811)) (lf 1712333) (lf 2089211) (lf 1135023662652096542))) (node (node (node (lf 13355901063) (lf 95663954591790) (lf 13355901063) (lf 13355901063)) (node (lf 12416622761) (lf 8560181037701221892104) (lf 12416622761) (lf 12416622761)) (lf 8523620447) (lf 3391803)) (node (node (lf 5704425477) (lf 139646433230912) (lf 5704425477) (lf 5704425477)) (node (lf 1663171) (lf 108863999754296) (lf 1663171) (lf 1663171)) (lf 16577847527) (lf 3473791)) (node (node (lf 30239724199943) (lf 16845488142) (lf 30239724199943) (lf 30239724199943)) (lf 8560226109437932765320) (lf 17248919761) (lf 17046683715)) (node (node (lf 61026049777679) (lf 1130533261190987832) (lf 61026049777679) (lf 61026049777679)) (lf 134704470204565) (lf 14093884496544365527102) (lf 7379508369780556333096)))) (node (node (node (node (lf 1138823) (lf 11275075624) (lf 1138823) (lf 1138823)) (node (lf 31339638464533) (lf 140754334302278) (lf 31339638464533) (lf 31339638464533)) (lf 1108003719927611542) (lf 3482023)) (node (node (lf 9597722763) (lf 109963242962996) (lf 9597722763) (lf 9597722763)) (node (lf 2056371) (lf 6789140487533087719438) (lf 2056371) (lf 2056371)) (lf 1990885) (lf 3359055)) (node (node (lf 10134659209) (lf 139651667968076) (lf 10134659209) (lf 10134659209)) (node (lf 4899528711) (lf 13959364688) (lf 4899528711) (lf 4899528711)) (lf 15638012073) (lf 1134999476013858856)) (node (node (lf 22542605918217) (lf 1130512368188047382) (lf 22542605918217) (lf 22542605918217)) (lf 130306155323589) (lf 139104664461525) (lf 1144009971319816222))) (node (node (node (lf 9463472261) (lf 100067101294636) (lf 9463472261) (lf 9463472261)) (node (lf 9002857884217955877012) (lf 1130538761970434152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810635) (lf 3375389)) (node (node (lf 25840603750407) (lf 112162400469046) (lf 25840603750407) (lf 25840603750407)) (node (lf 16980091061) (lf 107762206408726) (lf 16980091061) (lf 16980091061)) (lf 7315693605) (lf 3375457)) (node (node (lf 1335331) (lf 1130494775062216712) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 140749837107256) (lf 48933703852103) (lf 48933703852103)) (lf 16980484325) (lf 13087719478)) (node (node (lf 128104447385737) (lf 1130534359494672422) (lf 128104447385737) (lf 128104447385737)) (lf 7449698319) (lf 140204310323383) (lf 139646432968734))) (node (node (node (lf 1543626759) (lf 963864884700430380) (lf 1543626759) (lf 1543626759)) (node (lf 9076653869361651925142) (lf 129751499767816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 794717) (lf 3326245)) (node (node (lf 1204243) (lf 112156629106752) (lf 1204243) (lf 1204243)) (node (lf 1441187619047702584) (lf 7231952429390097743908) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986815079) (lf 3449251)) (node (node (lf 99517145063557) (lf 738675560435449868) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455614661) (lf 140750776631366) (lf 114912455614661) (lf 114912455614661)) (lf 17114718383) (lf 14228414548)) (node (node (lf 11068532865973856059428) (lf 15973179502) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 14430150867) (lf 14020088513050675216444) (lf 786462))) (node (node (node (lf 1188972292462395396) (lf 109962840309806) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 516147) (lf 1153035862943596552) (lf 516147) (lf 516147)) (lf 6376054815) (lf 3473729)) (node (node (lf 14295408787) (lf 7822338331533634011208) (lf 14295408787) (lf 14295408787)) (node (lf 97926681115943860034904130) (lf 130854232637496) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16577781927) (lf 94568939094046)) (node (node (lf 100617059377319) (lf 10403086356) (lf 100617059377319) (lf 100617059377319)) (lf 630859) (lf 130857723298000) (lf 11274616862)) (node (node (lf 855780147877691534) (lf 1130517868833275972) (lf 855780147877691534) (lf 855780147877691534)) (lf 1098995421161226388) (lf 9445881521099734106302) (lf 100066832859176)))) (node (node (node (node (lf 7158066364012550996100) (lf 139649252048936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337380) (lf 1130537660848177232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 48934106603593) (lf 3211529)) (node (node (lf 5167489035) (lf 116560312827956) (lf 5167489035) (lf 5167489035)) (node (lf 9224227824150015983770) (lf 8560027918612425900046) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1990887) (lf 3424599)) (node (node (lf 1220745) (lf 1144030862041153620) (lf 1220745) (lf 1220745)) (node (lf 127007083520135) (lf 15570108504) (lf 127007083520135) (lf 127007083520135)) (lf 15906726091) (lf 918828892922937388)) (node (node (lf 57727112241161) (lf 1130538756467507222) (lf 57727112241161) (lf 57727112241161)) (lf 130305886822541) (lf 1135041812513980628) (lf 1135006070465789982))) (node (node (node (lf 10000375941) (lf 11543248940) (lf 10000375941) (lf 10000375941)) (node (lf 31339772698647) (lf 1130538762373087342) (lf 31339772698647) (lf 31339772698647)) (lf 1827019) (lf 3490077)) (node (node (lf 11745222791) (lf 117659958689846) (lf 11745222791) (lf 11745222791)) (node (lf 4362592303) (lf 91270471270436) (lf 4362592303) (lf 4362592303)) (lf 15906709733) (lf 3539297)) (node (node (lf 417827) (lf 1130511267736879112) (lf 417827) (lf 417827)) (node (lf 48933166964745) (lf 1153030369411907652) (lf 48933166964745) (lf 48933166964745)) (lf 16980484269) (lf 1335360)) (node (node (lf 1044936279962468488) (lf 13154607172) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 12322920488879004368910) (lf 1144050111280365750) (lf 1135017065582231582))) (node (node (node (lf 4765048839) (lf 138550008840236) (lf 4765048839) (lf 4765048839)) (node (lf 1515577) (lf 1153022668803866632) (lf 1515577) (lf 1515577)) (lf 8389369933) (lf 3326247)) (node (node (lf 5570224147) (lf 116554675683392) (lf 5570224147) (lf 5570224147)) (node (lf 175926223028280) (lf 107763280150566) (lf 175926223028280) (lf 175926223028280)) (lf 7449927719) (lf 3391869)) (node (node (lf 125906229502117) (lf 1130504670935449612) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 140753863868504) (lf 114912455614601) (lf 114912455614601)) (lf 16040960233) (lf 14362894422)) (node (node (lf 130303739125925) (lf 16510050422) (lf 130303739125925) (lf 130303739125925)) (lf 16309182611) (lf 141304224719037) (lf 17046683678))) (node (node (node (lf 1188989886728839174) (lf 116559910174766) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11585104751533025017898) (lf 1153055654153191432) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 17114587351) (lf 3178821)) (node (node (lf 14295670933) (lf 117661166649416) (lf 14295670933) (lf 14295670933)) (node (lf 117111747322053) (lf 13154058308) (lf 117111747322053) (lf 117111747322053)) (lf 57731139051561) (lf 4496818206)) (node (node (lf 127005875314855) (lf 1130517865612050452) (lf 127005875314855) (lf 127005875314855)) (lf 1053954476615417994) (lf 7986913395) (lf 918828887084204062)) (node (node (lf 1071961176664227982) (lf 1130534361507938372) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 65426915254343) (lf 17249067261) (lf 7896107275837910876200))))) (node (node (node (node (node (lf 548869) (lf 918826689403387944) (lf 548869) (lf 548869)) (node (lf 16308936883) (lf 1130517868967493702) (lf 16308936883) (lf 16308936883)) (lf 103366625961301253300994070) (lf 3260675)) (node (node (lf 11342520453) (lf 819754094670823476) (lf 11342520453) (lf 11342520453)) (node (lf 2056381) (lf 108861046964236) (lf 2056381) (lf 2056381)) (lf 1585320401323098192) (lf 3162439)) (node (node (lf 12282159251) (lf 116561923440716) (lf 12282159251) (lf 12282159251)) (node (lf 8412670172896167502018) (lf 17181474884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1621353597059530792) (lf 774711505823563816)) (node (node (lf 6715398561535624495238) (lf 1130537656821645332) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 59928820162573) (lf 9224480056519836713138) (lf 1135001672419213342))) (node (node (node (lf 4630585349) (lf 7379508371979579588652) (lf 4630585349) (lf 4630585349)) (node (lf 101716973625493) (lf 138005084799064) (lf 101716973625493) (lf 101716973625493)) (lf 1549287205854937160) (lf 3178773)) (node (node (lf 13758472331) (lf 918834384642506806) (lf 13758472331) (lf 13758472331)) (node (lf 4094074925) (lf 17181032462) (lf 4094074925) (lf 4094074925)) (lf 1876069) (lf 3293529)) (node (node (lf 1269907) (lf 138552827412566) (lf 1269907) (lf 1269907)) (node (lf 8486466154191170060422) (lf 135255768875116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792233005) (lf 95663954444323)) (node (node (lf 101716168335525) (lf 1130504672680280102) (lf 101716168335525) (lf 101716168335525)) (lf 8707854107422429315212) (lf 1135041811574325428) (lf 1144014369366392862))) (node (node (node (lf 13221798021) (lf 9371846803936382615596) (lf 13221798021) (lf 13221798021)) (node (lf 101717107859607) (lf 91268592222216) (lf 101717107859607) (lf 101717107859607)) (lf 1728667) (lf 3473695)) (node (node (lf 14026924169) (lf 139650191573046) (lf 14026924169) (lf 14026924169)) (node (lf 8523341879) (lf 11006574628) (lf 8523341879) (lf 8523341879)) (lf 15906676933) (lf 3309929)) (node (node (lf 1351717) (lf 1130533257969762312) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 140750642413636) (lf 57730333745221) (lf 57730333745221)) (lf 9298226494919463764140) (lf 963880284506996808)) (node (node (lf 11611234443) (lf 16846028880) (lf 11611234443) (lf 11611234443)) (lf 53331750395977) (lf 1024123) (lf 1144026463994478622))) (node (node (node (lf 11208351879) (lf 100067235512366) (lf 11208351879) (lf 11208351879)) (node (lf 101717107974313) (lf 1153029265873731592) (lf 101717107974313) (lf 101717107974313)) (lf 16980353229) (lf 3424565)) (node (node (lf 3556941843) (lf 14362001472) (lf 3556941843) (lf 3556941843)) (node (lf 680003) (lf 129753513033766) (lf 680003) (lf 680003)) (lf 16577798375) (lf 3359103)) (node (node (lf 8412526040113556504708) (lf 1130538755796418572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 128107132035209) (lf 17248936145) (lf 138549404860512)) (node (node (lf 1062952877763674252) (lf 1130512370469748792) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 64327403610133) (lf 9335178535360133824700) (lf 7379481348182792060968)))) (node (node (node (node (lf 1106053) (lf 954855486422417448) (lf 1106053) (lf 1106053)) (node (lf 31339638579221) (lf 1130537660177088582) (lf 31339638579221) (lf 31339638579221)) (lf 1108007568553951430) (lf 3350935)) (node (node (lf 13490266249) (lf 12080119860) (lf 13490266249) (lf 13490266249)) (node (lf 2056383) (lf 6051198666989325418510) (lf 2056383) (lf 2056383)) (lf 106994141370981130044981282) (lf 3342663)) (node (node (lf 14429905047) (lf 1135019264605683788) (lf 14429905047) (lf 14429905047)) (node (lf 8412670172895966150788) (lf 129755660517446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241481) (lf 963877533915988008)) (node (node (lf 8486322024707295297670) (lf 16845553686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114912724082885) (lf 139104664576213) (lf 95663954444318))) (node (node (node (lf 2483200005) (lf 9297969755648862617644) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424759972) (lf 1130533264412213352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12765696389844770111562) (lf 3211543)) (node (node (lf 918828891447050372) (lf 1144014369366474806) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107757) (lf 17181081620) (lf 8389107757) (lf 8389107757)) (lf 7047258149) (lf 3490139)) (node (node (lf 1288063580368977934) (lf 1144052852273938528) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 48933166964805) (lf 8560172056890246201400) (lf 48933166964805) (lf 48933166964805)) (lf 15906726061) (lf 100059853537315)) (node (node (lf 128105521160359) (lf 137999850078246) (lf 128105521160359) (lf 128105521160359)) (lf 5436399631) (lf 140204310421687) (lf 117653516058654))) (node (node (node (lf 1543577607) (lf 9371864818334892130348) (lf 1543577607) (lf 1543577607)) (node (lf 135801968320663) (lf 114358336749576) (lf 135801968320663) (lf 135801968320663)) (lf 6510321749) (lf 3195173)) (node (node (lf 1712269) (lf 1144024264971190336) (lf 1712269) (lf 1712269)) (node (lf 12819292335) (lf 134151425392676) (lf 12819292335) (lf 12819292335)) (lf 15369543845) (lf 3285391)) (node (node (lf 99517413531813) (lf 140746616168456) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852041) (lf 8560226107782356140102) (lf 48933703852041) (lf 48933703852041)) (lf 16040943791) (lf 13690830915)) (node (node (lf 1417261) (lf 16846225512) (lf 1417261) (lf 1417261)) (lf 1712329) (lf 2056435) (lf 14362001438))) (node (node (node (lf 13356032135) (lf 11677466670) (lf 13356032135) (lf 13356032135)) (node (lf 101717040857256) (lf 1153030365385375752) (lf 101717040857256) (lf 101717040857256)) (lf 6510338079) (lf 3350935)) (node (node (lf 5704687637) (lf 16912449600) (lf 5704687637) (lf 5704687637)) (node (lf 1728707) (lf 114361557975096) (lf 1728707) (lf 1728707)) (lf 16040911047) (lf 3506559)) (node (node (lf 56628540203047) (lf 1130531059349127182) (lf 56628540203047) (lf 56628540203047)) (lf 1044945627757707400) (lf 17248886993) (lf 17047249022)) (node (node (lf 11142112669538808283150) (lf 1130534360702631992) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1098999269653364932) (lf 115457101795695841518534718) (lf 7822230227550390878248)))) (node (node (node (node (lf 1335431) (lf 1134999473396383784) (lf 1335431) (lf 1335431)) (node (lf 64325255864341) (lf 138002668650576) (lf 64325255864341) (lf 64325255864341)) (lf 1108007568553853078) (lf 3514795)) (node (node (lf 7453250302387237781643) (lf 918833286473154612) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400987) (lf 7231862345302922264590) (lf 1400987) (lf 1400987)) (lf 1876163) (lf 3457359)) (node (node (lf 1237129) (lf 963886874932985940) (lf 1237129) (lf 1237129)) (node (lf 98531217821732469624815622) (lf 129756331606096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1049465172316979368) (lf 783720904101576748)) (node (node (lf 57727112241189) (lf 137998776336406) (lf 57727112241189) (lf 57727112241189)) (lf 114912724033677) (lf 139104664461493) (lf 98960341893150))) (node (node (node (lf 10000343173) (lf 954857684640202796) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424645268) (lf 140753058619496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056413) (lf 3391773)) (node (node (lf 2080497671) (lf 954863183003811894) (lf 2080497671) (lf 2080497671)) (node (lf 16980091053) (lf 114359276273686) (lf 16980091053) (lf 16980091053)) (lf 7852564549) (lf 3408225)) (node (node (lf 303139) (lf 10402988040) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 1153055657374416952) (lf 57729796874311) (lf 57729796874311)) (lf 15906676941) (lf 112155286855744)) (node (node (lf 828755251310133384) (lf 1130538757541249062) (lf 828755251310133384) (lf 828755251310133384)) (lf 7449665551) (lf 140204310192311) (lf 918844280247222302))) (node (node (node (lf 2617368583) (lf 117659287601196) (lf 2617368583) (lf 2617368583)) (node (lf 9076626847213796245654) (lf 130851011411976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241820749) (lf 3162407)) (node (node (lf 1543675923) (lf 13690830912) (lf 1543675923) (lf 1543675923)) (node (lf 1441187619047702584) (lf 828752497295687716) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274567) (lf 3187075)) (node (node (lf 125906229469349) (lf 1130494775330652172) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147973) (lf 1153049061244076102) (lf 128106595147973) (lf 128106595147973)) (lf 140203773485231) (lf 14227767363)) (node (node (lf 11068532865973856059404) (lf 16846274670) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 16309199059) (lf 14020088513050138345532) (lf 138546787385374))) (node (node (node (lf 1188989884648439812) (lf 918829987938271278) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 516139) (lf 1044909887320686600) (lf 516139) (lf 516139)) (lf 1040479) (lf 3506497)) (node (node (lf 117110136283283) (lf 112163608428616) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926090784102505085681668) (lf 17181376568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15503777959) (lf 95668450738206)) (node (node (lf 96218610196615) (lf 16845537300) (lf 96218610196615) (lf 96218610196615)) (lf 876619) (lf 140753462198480) (lf 783720896249823262)) (node (node (lf 1071961176664260774) (lf 107762542116932) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 9003002017000365523092) (lf 9445881521099733975230) (lf 92365419708456)))) (node (node (node (node (lf 1089541) (lf 6715398563727063498796) (lf 1089541) (lf 1089541)) (node (lf 93091568025198314593337364) (lf 140754334384208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 53332287348809) (lf 3260681)) (node (node (lf 3020005381) (lf 117659824472116) (lf 3020005381) (lf 3020005381)) (node (lf 4362575925) (lf 8781388847497343172622) (lf 4362575925) (lf 4362575925)) (lf 1892515) (lf 3490135)) (node (node (lf 1515669) (lf 138552693194836) (lf 1515669) (lf 1515669)) (node (lf 127008023044231) (lf 15838576728) (lf 127008023044231) (lf 127008023044231)) (lf 16040943819) (lf 918841537910636588)) (node (node (lf 31338833158153) (lf 11007123492) (lf 31338833158153) (lf 31338833158153)) (lf 8707854109071898132676) (lf 1135041812513980596) (lf 1144013269854748702))) (node (node (node (lf 11074117765) (lf 1135001672419377196) (lf 11074117765) (lf 11074117765)) (node (lf 65424767508519) (lf 76974940848136) (lf 65424767508519) (lf 65424767508519)) (lf 2056415) (lf 3522845)) (node (node (lf 95667109314694) (lf 12214599734) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362592287) (lf 101166076067876) (lf 4362592287) (lf 4362592287)) (lf 16443580645) (lf 3309923)) (node (node (lf 1351843) (lf 1130512367248523272) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 936856480538820676) (lf 57729259986953) (lf 57729259986953)) (lf 15906480301) (lf 548928)) (node (node (lf 1044936279962452104) (lf 16845930564) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1712209) (lf 1144050111280234678) (lf 954875276826345502))) (node (node (node (lf 9597689991) (lf 139649520484396) (lf 9597689991) (lf 9597689991)) (node (lf 35737953558581) (lf 7305793433487435923464) (lf 35737953558581) (lf 35737953558581)) (lf 761933) (lf 3457325)) (node (node (lf 10134659219) (lf 14227767360) (lf 10134659219) (lf 10134659219)) (node (lf 175926223011896) (lf 108862791794726) (lf 175926223011896) (lf 175926223011896)) (lf 7986798663) (lf 3416479)) (node (node (lf 6641602578041397330052) (lf 85221547114508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 128106595147913) (lf 17248936173) (lf 1135024762163740739)) (node (node (lf 130303739076749) (lf 16846340214) (lf 130303739076749) (lf 130303739076749)) (lf 1744981) (lf 9445872513900345131228) (lf 7379472340983537303592))) (node (node (node (lf 1188989886728839172) (lf 117659421818926) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1564861) (lf 82472767504396) (lf 1564861) (lf 1564861)) (lf 53332555800657) (lf 3195205)) (node (node (lf 117110136283269) (lf 13422559304) (lf 117110136283269) (lf 117110136283269)) (node (lf 112713432342661) (lf 127556503011396) (lf 112713432342661) (lf 112713432342661)) (lf 1621353597059760200) (lf 1335326)) (node (node (lf 127004935774343) (lf 137998642118676) (lf 127004935774343) (lf 127004935774343)) (lf 1679437) (lf 7852679219) (lf 954857684640038942)) (node (node (lf 1466419) (lf 1130537660042870852) (lf 1466419) (lf 1466419)) (lf 48934106488855) (lf 17249059068) (lf 109962437656616))))) (node (node (node (node (node (lf 155655) (lf 112161460944936) (lf 155655) (lf 155655)) (node (lf 12282388627) (lf 138001997561926) (lf 12282388627) (lf 12282388627)) (lf 103367511432038939215151126) (lf 3285391)) (node (node (lf 11342520453) (lf 100067638165556) (lf 11342520453) (lf 11342520453)) (node (lf 1564851) (lf 114358605185036) (lf 1564851) (lf 1564851)) (lf 843877) (lf 3211591)) (node (node (lf 14429642899) (lf 963882476886474828) (lf 14429642899) (lf 14429642899)) (node (lf 7822338331541218279556) (lf 114362497499206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1621353596925313064) (lf 900812295390167080)) (node (node (lf 8486322024707362447522) (lf 1130538756333289492) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 59928551661581) (lf 2007157) (lf 900815587817930782))) (node (node (node (lf 1409392645) (lf 7527082324569524437036) (lf 1409392645) (lf 1409392645)) (node (lf 134702591025317) (lf 138005219033176) (lf 134702591025317) (lf 134702591025317)) (lf 1549291054346977352) (lf 3195157)) (node (node (lf 11610988677) (lf 954863182198341686) (lf 11610988677) (lf 11610988677)) (node (lf 499765) (lf 6051207677487115059220) (lf 499765) (lf 499765)) (lf 7315726437) (lf 3342681)) (node (node (lf 1269899) (lf 139652339056726) (lf 1269899) (lf 1269899)) (node (lf 1035945575395639430) (lf 17181818990) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13429720636300764741676) (lf 11677319203)) (node (node (lf 92919941079177) (lf 1130511269750145062) (lf 92919941079177) (lf 92919941079177)) (lf 8707854109071898083468) (lf 2023543) (lf 109955995140126))) (node (node (node (lf 7231862348606289805445) (lf 7822338316140471222316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135802102669479) (lf 101164197019656) (lf 135802102669479) (lf 135802102669479)) (lf 2056395) (lf 3490079)) (node (node (lf 1712271) (lf 918844280247222336) (lf 1712271) (lf 1712271)) (node (lf 4228243487) (lf 127554355527716) (lf 4228243487) (lf 4228243487)) (lf 15906676901) (lf 3342697)) (node (node (lf 29140078370853) (lf 1130534357481406472) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166948361) (lf 1153049061109858372) (lf 48933166948361) (lf 48933166948361)) (lf 1957999) (lf 13422362691)) (node (node (lf 15772000427) (lf 1269848) (lf 15772000427) (lf 15772000427)) (lf 14027432137) (lf 1040507) (lf 116554675683358))) (node (node (node (lf 13355835527) (lf 900815587818078254) (lf 13355835527) (lf 13355835527)) (node (lf 12416639157) (lf 7674737322161552801800) (lf 12416639157) (lf 12416639157)) (lf 6510338135) (lf 3277113)) (node (node (lf 5704425491) (lf 786496) (lf 5704425491) (lf 5704425491)) (node (lf 1614019) (lf 17181229094) (lf 1614019) (lf 1614019)) (lf 15638257863) (lf 3383707)) (node (node (lf 1368103) (lf 747682759824424974) (lf 1368103) (lf 1368103)) (lf 1044949476249747652) (lf 17248919785) (lf 16912769148)) (node (node (lf 1062952877763625100) (lf 138001058037816) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 64327135043605) (lf 2089087) (lf 783718700582027304)))) (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (node (lf 64324987412517) (lf 1130538759688732742) (lf 64324987412517) (lf 64324987412517)) (lf 999917328870719638) (lf 3416479)) (node (node (lf 13490266249) (lf 1135006070465888308) (lf 13490266249) (lf 13490266249)) (node (lf 1466539) (lf 6051207674188580175886) (lf 1466539) (lf 1466539)) (lf 1892581) (lf 3391821)) (node (node (lf 963870385950048390) (lf 1144026463994642508) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 130855172161606) (lf 1630279) (lf 1630279)) (lf 15638241449) (lf 92365419511843)) (node (node (lf 1384489) (lf 1130504671606538262) (lf 1384489) (lf 1384489)) (lf 112713566560397) (lf 139104664576181) (lf 11677319198))) (node (node (node (lf 4630683653) (lf 819749694476828716) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424759956) (lf 1130534363923857512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827037) (lf 3277079)) (node (node (lf 1171471) (lf 109963377180726) (lf 1171471) (lf 1171471)) (node (lf 1024061) (lf 90170020102166) (lf 1024061) (lf 1024061)) (lf 7852630117) (lf 3539291)) (node (node (lf 1288081174635470870) (lf 139654889193596) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 57729259987013) (lf 1153029269094957112) (lf 57729259987013) (lf 57729259987013)) (lf 139104127639757) (lf 100066497396790)) (node (node (lf 101716168319113) (lf 1130531060959739942) (lf 101716168319113) (lf 101716168319113)) (lf 7449747471) (lf 135805995245751) (lf 6442975262))) (node (node (node (lf 2617319431) (lf 7896161321232462676012) (lf 2617319431) (lf 2617319431)) (node (lf 7010591510958326464662) (lf 9127526408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321741) (lf 3260709)) (node (node (lf 1712265) (lf 954875276826345536) (lf 1712265) (lf 1712265)) (node (lf 17114325175) (lf 135250937036836) (lf 17114325175) (lf 17114325175)) (lf 1892455) (lf 3482023)) (node (node (lf 95119098552453) (lf 140754333794312) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874249) (lf 1153035867104346182) (lf 57729796874249) (lf 57729796874249)) (lf 17114718439) (lf 1135019264605519907)) (node (node (lf 59926403964941) (lf 15838961772) (lf 59926403964941) (lf 59926403964941)) (lf 5839167571) (lf 2056427) (lf 1135024762163740702))) (node (node (node (lf 7305658333200028598407) (lf 1144009971319963694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516157) (lf 936823495189987336) (lf 516157) (lf 516157)) (lf 778327) (lf 3375425)) (node (node (lf 10182981059645083369476) (lf 17046683712) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1613893) (lf 12348751928) (lf 1613893) (lf 1613893)) (lf 16040911015) (lf 3539327)) (node (node (lf 88859811084653856798556166) (lf 1130485979774369812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1044949476249747592) (lf 1153052362330144976) (lf 954855485616750622)) (node (node (lf 11142328850567594852366) (lf 1130538758749208632) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 990909030104334484) (lf 141304358953199) (lf 7379517376979811090472)))) (node (node (node (node (lf 1204363) (lf 1144006672785342504) (lf 1204363) (lf 1204363)) (node (lf 64324987297813) (lf 1130531063778312272) (lf 64324987297813) (lf 64324987297813)) (lf 9076798001593970114710) (lf 3547567)) (node (node (lf 1155085) (lf 112162266251316) (lf 1155085) (lf 1155085)) (node (lf 2056363) (lf 7305649321597894688782) (lf 2056363) (lf 2056363)) (lf 1876131) (lf 3277139)) (node (node (lf 1515671) (lf 117661971955796) (lf 1515671) (lf 1515671)) (node (lf 127008023060679) (lf 135253889826896) (lf 127008023060679) (lf 127008023060679)) (lf 7449976939) (lf 878297596391964716)) (node (node (lf 31338833174537) (lf 1130531059885998102) (lf 31338833174537) (lf 31338833174537)) (lf 130306155323533) (lf 139104664330421) (lf 98962489376798))) (node (node (node (lf 11074084997) (lf 963864884029161516) (lf 11074084997) (lf 11074084997)) (node (lf 1499191) (lf 1130537662727225452) (lf 1499191) (lf 1499191)) (lf 1810587) (lf 3440925)) (node (node (lf 3154370575) (lf 116560447045686) (lf 3154370575) (lf 3154370575)) (node (lf 138551150149804) (lf 129752439291926) (lf 138551150149804) (lf 138551150149804)) (lf 7852564517) (lf 3490145)) (node (node (lf 319523) (lf 16845438984) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 7674737355146901635140) (lf 44535120453641) (lf 44535120453641)) (lf 15906676909) (lf 116553870237760)) (node (node (lf 1044936279962468516) (lf 12349300792) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 12322848423588385046542) (lf 135805189939383) (lf 954873077803057182))) (node (node (node (lf 2617434119) (lf 11543511084) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651826838) (lf 135249057988616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369941) (lf 3211559)) (node (node (lf 3422724115) (lf 1135019264605519936) (lf 3422724115) (lf 3422724115)) (node (lf 1441187619047702584) (lf 8560118002699601379364) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274535) (lf 3219847)) (node (node (lf 125905424130181) (lf 10403020812) (lf 125905424130181) (lf 125905424130181)) (node (lf 110514274869385) (lf 1044949469739286608) (lf 110514274869385) (lf 110514274869385)) (lf 140203773452463) (lf 14362001443)) (node (node (lf 90673421238057828838834188) (lf 16375832692) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14295916691) (lf 114852565098911132447113276) (lf 139646433230878))) (node (node (node (lf 9740205152082650513412) (lf 112161863598126) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1007679) (lf 140746615881736) (lf 1007679) (lf 1007679)) (lf 778271) (lf 3522881)) (node (node (lf 12147925125) (lf 9371864833728054919240) (lf 12147925125) (lf 12147925125)) (node (lf 97926681079912863791333380) (lf 108864805060676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076870068535266164902) (lf 100066497314846)) (node (node (lf 127005338443943) (lf 1130504671472320532) (lf 127005338443943) (lf 127005338443943)) (lf 15772262603) (lf 140753462165712) (lf 810742494416699422)) (node (node (lf 1071952929991475342) (lf 138001863344196) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1098999269653250196) (lf 9445881521099197104318) (lf 7527172394363048755240)))) (node (node (node (node (lf 872488965) (lf 95669054717996) (lf 872488965) (lf 872488965)) (node (lf 101716973740197) (lf 138004279394392) (lf 101716973740197) (lf 101716973740197)) (lf 53332287332425) (lf 3293449)) (node (node (lf 5167751181) (lf 12080382004) (lf 5167751181) (lf 5167751181)) (node (lf 4362575917) (lf 9076536752677232869390) (lf 4362575917) (lf 4362575917)) (lf 1990891) (lf 3178841)) (node (node (lf 12416360585) (lf 139652204838996) (lf 12416360585) (lf 12416360585)) (node (lf 1035945575462789314) (lf 15972810840) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9224444023324234301610) (lf 11543085091)) (node (node (lf 57728185999397) (lf 16845668388) (lf 57728185999397) (lf 57728185999397)) (lf 8117504253868195217548) (lf 1135041812513849524) (lf 954863182198259742))) (node (node (node (lf 13221601413) (lf 1144008871808335916) (lf 13221601413) (lf 13221601413)) (node (lf 65424767508503) (lf 78074452492296) (lf 65424767508503) (lf 65424767508503)) (lf 1826971) (lf 3359007)) (node (node (lf 9597722761) (lf 1135007169977778230) (lf 9597722761) (lf 9597722761)) (node (lf 8523358271) (lf 107763145932836) (lf 8523358271) (lf 8523358271)) (lf 15638241477) (lf 3178857)) (node (node (lf 1368227) (lf 1130517864806744072) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 8560226106682844512324) (lf 48933703852101) (lf 48933703852101)) (lf 139104127590605) (lf 138546787147840)) (node (node (lf 1400875) (lf 13288824902) (lf 1400875) (lf 1400875)) (lf 5436448841) (lf 1112522164304265398) (lf 112156629106718))) (node (node (node (lf 11208302727) (lf 98967723868206) (lf 11208302727) (lf 11208302727)) (node (lf 35737953558569) (lf 7674728314962298044424) (lf 35737953558569) (lf 35737953558569)) (lf 1024093) (lf 3457327)) (node (node (lf 14161207443) (lf 1135023662652096576) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 114360350015526) (lf 565315) (lf 565315)) (lf 7986798631) (lf 3441021)) (node (node (lf 8412526040113757855906) (lf 137998105247756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 128107132035269) (lf 16040960209) (lf 786467)) (node (node (lf 846771849111306380) (lf 2097307) (lf 846771849111306380) (lf 846771849111306380)) (lf 64327135158293) (lf 9445872513900345131196) (lf 7527046293573482151976))) (node (node (node (lf 1122439) (lf 11677728814) (lf 1122439) (lf 1122439)) (node (lf 1548467) (lf 90169349013516) (lf 1548467) (lf 1548467)) (lf 1585320401457348696) (lf 3260741)) (node (node (lf 1237015) (lf 138551887888456) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 129755526299716) (lf 117111478853765) (lf 117111478853765)) (lf 1621353597059760168) (lf 548894)) (node (node (lf 100617059360903) (lf 1130531059751780372) (lf 100617059360903) (lf 100617059360903)) (lf 59928551710733) (lf 7986896979) (lf 963864884028997662)) (node (node (lf 3691421747) (lf 1130538759554515012) (lf 3691421747) (lf 3691421747)) (lf 65426915254295) (lf 3162371) (lf 9298059825442386935848))))))
set_option maxRecDepth 524288 in
private def p22077 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc920aec13d02b917962e485e496e70abc5b9430985ce0c22182c2e706092ed60348bb497a301a45e84beb859e2faa5d5c06d17552f0e1738bc2971311945c44c73872a0c22638c28f05120942623c3d30819079e1a28c4683c7078c14081e6985b0d146164c6f80c22ef2636c02f185931ae2768bbc989313146244b7b859a2dea634c05f0356311232dc66d0cb505c60cc817098cf14642514c47805e2fc45ca8c2c97ff2ffc2814bb5827e09345da46318c62040a622c13f188d17662648c450bb20f7460c820b01dd30b616f84ab18593196012807898c72e1c1694c5d85c2317217cc2df05f105c609b84d702e13186159829a831b01a409f824d0319307e2548c1e98b704fc62d4c5f804201e262ec3fd0629223e09f8247111d316e122888e98b3019c1934c4789e6311a62bc06d1759304e60986208813102c2044bd988c20fc236bc46b17b11b2e36b86ca802f005c05e46698dce19a413d4c5581aa0f8c01780ee98a716042dc432385d2139c1ae832287ef04fc44743f387e610c41fb407b80b601ea318c6310cda1a9a185c2e706153146220843b0819313e14781f2989b0a040f9467b805e0f8c06a82f9020619ec315c6d50c5505c611d817098930b9c01f8c4880f7137461a813700f519f633e83e30dae1a8421445178a2e149a625c0d5020530d661a868a98930e6c18444098812112a605c6d70cfa2ff226fc05109b9062e09f818a80fb139c1aa84bf0a2901ee26f8c0a800301ec000807c988f091c0c54c458b0217642cd4c43970a1902620c1cb05353006600867c987f00945fe4c3d826e137c1218170987704dc270817097a313a45e844dd85c213741fd831498731a2c3588c378d8a13f2363c6c70cb530d635886589867127c2ac4bfd85be12d41f082f8882b0ba41ab8bfc8827104c21c8414976f01b45db4c3187a61042617c5810992128a616c3e305f12dc61738b70984f090c61346c78cda1b1c27f440389ba100c18a461f983e0144362807904af1ac430f425584aa0a1c12b4c2b897a14525f9c13517e5309e09b8c26985304dc11e819902e22ffc2824c2789ae015c0b84c258b0216fa18fc2e9063d18be366862e846b019c19140fd82a603f4118c23504fe08c25d0c6e5025d223e0368ba09047309444782ad10453096151829d053e20b2611c435085e0b3c2fa4c21827a00f40ae45a5857a11b45f0459f8b4a124c2cf465d8d9e197260fc4d50a0530762668164983716042ce4c198b0213242ce4c178ab215ca60ac2cd049d304e33686c6829304d401481d1029130462e585c90bf917062c085a08b7b16f424d85c0981f04fc0c6c4f303191b461ea85848d0f1a1c36b86d0981b05040e2801a981708f40b84c0985c2016c18a4c0784020a6a602c13f09de128a601c6550c31300636b861a97ff195435f46858d0a1b5430c4bfd80720c2a2c1c4a30b9a160c2254bfb84f619bc373866885ef0b7c17b4bf98daa1a123f7c23d0fdd2fde09a814897eb0b7c255834105ed2fce10984ad005a052a5f8c4ab068a140a5f7c5970bc12f865f0847e97db118417d839e97d7172c23d85b50be92fa616380b702611a8e15d86a297cf164c2c684a297cb0ab429285d497c712045f0c2d90c871adc35c86748c2318443214bdf88fe0f9409445e388ca178a5eec5c90bc2178c2c084c309452f6e09e80370996089c0d781628c07010c18346018016180c300437b8a3a0dea5ecc4810bd62f5e31d86b297ab0b442fc4bd3897e0c125e8c13f048a06b40c54bcf895a05225e6c2cf0be52f2e104829a979311841d146a385460b62303c6070d4610922fcc5cb0bf1199e3668666978f0b9c09e804500352f161e9844a97330d543294007800e00045cc46278dae189a5e1c4cd008a0c22340c6b10d012e660778b990849193636b864c97830d64329c4e7177918363068652812b049c04a4bbf8d9a1a8a190c2e906412ef61748322977713b427a81f4976f0ba45db4bb3850207e231fcbb30c7d2ee62a381f896d7184c322469596d61a525dbc4f506452ed6279818a97671b9c35940f981e603e400d4bb1838607e25d7c46107dd0c9e1748326975b0ba427a8326975704fc27a818c97530f4c1fa46938dce1a4a314c6cd0c512e9e2c0859a97332e643134ba58b92178a5d1c6d70cf92e8627a818a973f2e1435a46138c261a5234ec6b309011a6e35c869c8c23184434d4b9d884a2e6e33e8b998dae1a8231ac6650da618da307c60f0c6a04a22f9c5cb0be52e5e2818b958cfa1b5c3604867857e0b2443346df8cca1b4c36f4b93838607d25c8c2db0dc12e3e04b852117152e360a0814305352e2e0e181e49713172415a85430bc92dce2e28b72970f19c45c2c6dd0c692e0e5ba82d49703053415881de8cc71b743314b7f85d60bb42254407879e101a5bec0e30b0e0fc25bdc20116f3070c158829a96ef117c0944b758db619c25b9c45f0ba52dc6264830a8cab1b5432a4b6f8cde0b525b6c6ef0cef0b5430bc6170ced2dae36786ea8cbf1b3c32f40dd81ba006a5b4c3d307e11b6e36e86da96cf0af416c8b6582622d8e3378b618dce18fa5afc1310dcb1bb4323c6b90c8d18ee37386e48c2b0ac40f042dd8dca1b9c33742db8c2a18ea137c2dd04de0b6a5aec453054204a2242c46d057a04ba241c377073910ae242842b0905) (ReplayFast.packedGroup 6 0xe2a691c5330a52128a690c58f0b2a128a68fc49b091e168268ec37106d2139c1934d1b8a120c5c1b34d198262345e31f847e9a2b11ac23687b29a2705cc0fb4d11891e12642a2857296b70a7c5ad41fb82ea06d20fbc1fb051207da687c3cf0d3134362a98d069a0316d46804d0b912609744574d0982e631c40fa4d0785a217da682c2d505ba17a2681c4f3030d3406086825299bb0b2c23c85ea9773038c66e4661815e2ee20f7c66103dd057e263815e8cc3191c3304b5b83820752355c45b0d551b7e2c486de87170dcc1c5460982fe3052246c6090919167e2cf8b5a99ff14dc29684a299fb161c5b94cfb857e17a2154c2a90b12174a67cc0a70146006a67bc43b074533d65c185d299e70b545ba85d499e30fc422083a28dbf0aa436f85d299df13bc0c34ced8aa60b440fa806503f133ae31d85ea99d30f5c0704ce783262b8a672c2af08be338e29085d499c305341164cdf87a6103a66ec587045d336e032801a99b314ec5d24cd78a7a2dae05581e487732dac1dc4b5f85962d7c2f44cd589e20c7a669c5490bd51b7e36f821c8d2b17ac34a83b8846708cc668c28f03c1333e1778bc30712025c0f1420f8b5217a20ebc20f03ad333627481868d231a4431c469b8d361bb2665c4f118dd332607f85a704a5331e0b981f2998b13040af4685809e0cec27080790d0a0c525cec3e3005e2e7417c4cc38982330601b816081bb018c06e4cbf89c205ba630c5a10b360804630401780c6005c0874cbd8ca2095c0004c2d80ce31aa600c02118be30046164c7387ce31ca0f8c06503e132ee26b8bf0873300fc1cc8308997300841a38a9c996f19bc16c4cb5869e1402654c4cd195132ce02084cb0452058a183c03f060d32c62668045061932be24f84910b4132b600f804b00ed32ae0d28c5a99530114185464f8c9e052a33dc1eb0cf5329e25f835f0d612dc60218b708d6300fc3584a9b83522a6a64bc4bf192d32961128162973301b45cc4ca380d6194a64cc4e71931326e26d801f1935328607d822e993f0ddc28f464f8c9e03ba64ec4db009e326e0f58077180605ba64cc3590469325e1aa8308992b13d40c44c938996058a648c201059a094a647c42f082131ee2478bbc96d30ac45c54a9f81560e82306c0fb16d112e608380e0806300c425c8a9d04261a0c306814a953b0f8c17c4a9b89d213040c5818902c62dec0b04a99899a058a54bc28903c92a562668160952712ac640432380c20c8a547cc5d07fa181e3038688951b00dc0ae46cd80c2194a327c6290c9d19ee26b819b02dd0e9e027819b18bd0e861d08433074d141e29e857283e307c436641e783ce017c63d8507175a2a5a283cc7b03ce141c194808f153219ec54e84d9022a2a3c02c83fd18ba1a24317805f023604845468a93189608dc11f818b09e62a7a33dca99011e0b8402f832909de062c11b811b022a2a34547805907fa312c317868918ba121c26a867b15360d8c54a4c5d80b23172646c47f0cd61ad2645c3fd022a2aba641c201045531ee63d8c82991308241bd4c8399062b02643c1cb0945321636084fc9907079c02f8bac990319e463fcb9509f9079e5488c7b0a0e2b0c090811503ce0d7456041e7875a2aec367805506522b14560835703ce2b1a63ec38117e910961f1842498f70eb45614c79977e1a22558c4dd07f62ac256bc4a709f92ac63448bbf084d2aae276832682e3015c0b84aa78d3218ca33ec67d0cf1079e28286bf0caa046c26b8aab02e22ac40f38aa695572b5c26b8aaa98ef03d40704c758952140a36ec02b0db931ce25a82f898db2b141ff8ace987700e456ac4bf06112b4e272851495572b4c5558ad703ce2b5261ac4e518a51b3e3678abc985f1184614c3ef08820e7a283ca91183e2b0c1d68ac08a0b141c243850496e30fac5b84c1f80c20c825f7c8fb020222ba5f2c28f04b12f7e5e784ab005e1b045d182f8979f12ac28046e7986a307236ec38317e91b5626283088da708dc2e146cf958e066455d46cd89de062235ec62900150c9627a83248d73114c5ef46b789ae30a230fc33d0c3d1ac61738c728d5f0ce460f46ad85ce30ba201c2e1080504d609a8bce8d5717145f246a98b922fba2ebc5c50bad052e09a814a85e70b7c17942f585be0bd218ac2e1062905be09b816e8bdb171c2f645e98b8e17a22e9c5c50ba517562e285d48bd7171c2f54679868a31b2324c6790c9118f633c863c8d2f1ae434b466d8d721ada305c66d0c15188633686208c131ac430446a58d621a92345c6b10d151a4636786908ccb1b4c332466b8dba19aa13dc6dd04f51a3e36e868e8d331b9c34c46058d9a18122ffc6d50bfd123635e848c885b1abc21646998d5210b234bc6ad085919ae355842c87a31a641e846058d2e0f4213dc66b04f5002e302800a8bff17fc00546098c12002a305c60b0015307602d8c3a89bf0cec26f423585d208d2368c13d18390dee2e686d0829312cc0a442eb85d60dea2f1c5c90bc52fa623b8be897e7067c5f9460385ce180a5e9c2e717a5038609280e08b0b17342c245f18b9617c22fac5cb0be917de2e585f6831304fc0c44187827e061a0b2c13d02c9058e09e816282bf04f40af4161827a05820c2c13f03090c1e1738306861b0b9c186451f8b9e147a2f0c5c90bc1177e2e485de8bbb17242ee432585d2)) (q (ReplayFast.packedGroup 6 0x4033806d00d6005424a89cf134225a44e589571316270c26b801f069e327465689d30c36186412b851909da2e8c32a86c50dba309c4dd89db0d5a31d44eb484787262f0a24ac9cf031e0e1c25b8495108e193c000806d070e12dc24a818f108e193c0008065137e25a4427c3b5075a274c2af89c2908f272c0d0899c896f12dc49a464f807a193a414c9a1133a064c49a464f898e07740b044b7819201fc0004217896e085c3274827824a049c09f806d00351d1620883268e870ca403a470788f204c2382c1d113391bc6253819b0a011af603280bc8d0b13f45ca86dc8d07117c15785d48d030d241a889f48ce701b464a462788be17522ecc65d0ce512b622f8cf2892b26840cd89ca888b2fa417bcb6116dd092635e80ee848b0ff434241a58822307a0cec4c500720d84340414b8046007c4a941338c3601ca018c051062900a628c8c04800306744ab84951396271c09989b7005224d400f81a306a2000430d825717461934362803105ce0ba44dd89bf09aa2fc2018c031137612ac5fe8cbb17e21f744eb89a1099e13444ed84c30b0204fc63389d2806304940938bc70d06267400d84ad027e140c26b89a0805312544e589c7026626dc4ab819d052a0a0c0a58031027a04fc0ef899d134206dc01484ad033e135c38385030e0a1b0435f809f1746092417b89bf06ae26ea018c4951396271c09989b7033a052c0188125024e006c17382e9137626fc255811b022a25cc4c583fd173900c601c8037006a26ec4ce8973033e00c20a5c3450e86209a099c245092a272c0ce89c70296209c08b898b024a049c090811d126a25cc02680d50266006c17382e9137e0db41fe87448267255c49a801f13960a54141813d026604fc0ef899d134206e40ca83a70e0a1bc40d2424592ae12544e5819d138e052c413811713160a540928283087e049c176801b027a04cc09f81df133a2684014819500ae048408e8935037225cc00087050de203540d2c61b013218020a5c9c7092a272c0ce843f088a1c5c0d289a10296276c122898b082217641948339064a26fa2ecc3ff0bb2189c09089348c4f1c5c0928127034226745e38041137625cc65c8b9b0849176638b86270fb909164ed8125087e111408c8245021e24d4206835118b6063c0008c130fb9052e38b801d18d213cc49a8351029626ec2ec81171315209e1948345069626ec4e187df898a1a020d2c1a506a20d1449a8743807226ea0d2c1a509ae1c5c28086278d821b145d182570e86000449a41a5832a066c4ce80371269052e622818f034a00044ce861b174619345fe82f90296275c1ee820b098617022ecc04d06a21c5c00e8011087e0a2c0228043133a25cc0d080d518be186c12b86270c9a1b140a5821713ae1f744ed8581048e176435685bb0a3217da3eec4d30a051d0e01c8035137619e44b94717895612b44dd804513391c560ac81de8d070114021899d17e625ca340c3930611194e0cb8078849304fc4d0805b09c204f44ce81250caa2fe462e84dd062a262c4ed83f9021e092411b89b70322307224ac19d070f159c4ef419d852a0a0c0f28495139e255c1c3819d137511262748514833b00e449a89c7033a0ca419d83510ca5067601c8935008625cc4e38045133a074421f84450d02063c0d0819d032611244e589b7134231145e884e913b610444c5818b07fe213c076826710511a0665e8148889300e449a8045133a010c21b844505fe0fc43ee81a10326272c4d084e918550e1e4ab89cf092a00742248437088a0bbc2588387074a1a040e8899d006e010449a8973138e0fbc1a38cb907c61a0c4798621000201d40c78051009e01344df89a113162eb418b810d0315194e32989ca8d0310dc22482ef074a255c4e78387092a0a0c14a81e50d0201044b982ef086e111438a89c68d0310dc22482ef074a255c4e78387092a0074141829503ca1c5c023811d126a26741c384b1136e06740a487df0ca206f434082f706520cc4329c653137d1c5e4ce803512e61c5c1098121136d1c5e14182910e2d1c6e19480008e2f209c090822a8e2b0fbc1f188468de711b468c464b809a312a0c4c4e90311125624a864b05060a540f28449024a0a2c21b8127139e255c4e9899d0e2e07441d282e7003604fc0fa89a10e2a07ac05e89688c970a0c14a81e50892049421b8127139e255c24a899d03a21c5c1d183a505ce006c09f849d0de6268438d818f1a6e05244df864b09c2016c32a816f03d202f405b89688e3704fc4d08705032a158c4e54717933a074409281270e360e141c389c313760b9c00d813f092e2684184836106be24d40dc81930e0912564ab89cf05060a540f28449024a10dc093813d178e125400d83a51376063c1748387096200ac4df8d390e860bdc0468683126a188438b4d39865e0cc44e581b312691256092812702c204f424a801a8e3b0af416b471b824a049c38d871d003534de5de835706aa06e238bc05100ed1c5609281270e2e1c5400d46a988c60acc354460787f6181c26e4d35813e04aa699c17304d206ea698c0fb04d6048a29ac52b0a6a128a176c2ed05d2103a1c5c3c1089e027c0958691071534be26284c307d934b62e78d2b8a3a112a68dc3c70a7211941e982fb1a360fb42418be69a5311ac2e384530cd5349e1e983ee9a4b07240fc438b889e) (q (ReplayFast.packedGroup 6 0x37160fc81f309de062a5e2c46117890b7616e8dc3853e0b620b3c167049d332623c82cb16c218ec6644dc18456132c11745ed8dda17b26dfc4650a7217926abc63b137d07566ab81d49af703dc6bd448d8a2606ea0b6c2bf05b105ae0b6816b0919334e1648cd296eb2dd45b94dbd85b61bb20cfc19f15c536b631e8dac9b77130c25e856e8a57152c2954db7885e0fba6d2c443086a0fba673c4e31b491a5634a8ac719ce294234acdb70336068455d447588ea1a52304c1090c110886147822103c136e652c8ae703262b426dbca43032a29126b8c5a701fe35c26dac54719b936ce6d9863d0dc633f26d9c0e31b630abc5bb484f88e6213a6ccc2cb1b3135ae1578d6a9b5f08041274d9f812e367a6b6c2af08be35b26d6c6e30bad36ae320812e9b5324dc4dc81a31399369e28584a29b4b13942fc4da381fe36825d0c4730596083c0808ba09b43038c0914d9f85b61a026ccc1c303e62e4c05785471b321c1a6ceccef1a0617ca6cdc3290a0536663728cdc9a7b0b4469e4d9787ca174a6cac3e1165d364e16c866f0c76334a6c8c45b070a1752034cd0317560614034841299e311846784d8f8546174a6c6c5b50bf1362e0e182b30a76179411381e09b13169c4df460f8c1e19c2295c52b193d361e07d82309b0b169c2a385ec9b0705340f14d818aae2f5269ec5570aaa34f26bfc53d03c535f62398b6696ff2dfc5ee4d7b82a608c26bcc597180135266a4866e93970a844e54d7781ee08aa2f1c5390bc5334e23a8cd29aeb0fdc2094d7382160c642094d71974226fa664c9bf199204ba6b7c1431a7d35a615f8d688cc33374330870699c71b6c6714d6d8baa2e443404d6b8db62e1422f86810baa025c2908b6899ef10bc67b4d698db21b8c6b3c9690ced359608084731ac70b4c6b0cb63025d357e04b8bc89abb04941018b789ab3117c1578d590251356e0ac80f7046135665c88b7296b72d6c6abc65d0c713556409825f1179354e1e385069aa3166c1174d4f970e0b6264ec5131939353617d83a09a9708c44ed83f29a932d845f44c7598ea0a3c4db4c7598ea07920b4c16904be2b626a3c28f05020a546434d45851e0a041164d4381e2006a2c2c2050b0935062ea8c5f98be1b8a69fc203003534f61588b79171a08142514c1388c20bec60983ec83df2fa416381ee939f0ab422d85250baa1b8416d89ce995b16cc6564d3b83ea34040fc4d39807e0dc2643cb8d190e0a6a69bc2bd05721e8266dc2bb19b534d60328c449a0301940c542ed85da128a670c14d0371336e15c886299a30b445d84cc7840a0a6a661c1010259124e249848f0b7d32fe0ad81e2997b00fc186432786e20d9c030832680bf017c0c24cbb85f60e7265cc15903c5087e10f829a995b16b42514c9d82e6023c0dd4c9b85722e0a64ac5530a2615ca63ac0970d0131ce239813098d30af40984c678aaa327a62fc61705b130fe0a6827f045530ee0e3851e97ff144c5ff4c27820211cc0974c1388820e720aac1550379300617d83f297ff023c5fec14d03792fd60e181e097e715342a884a28daf171c36b449586a21252378c4d70de10e2e155838a8ca7013c329467d868a19f2203c467080d2f5e2688ad68fbb12a43ee4bd1859e34025afc47916bd2ee60cc8cba975b0ac467043a786a20e9a33dc04f0cf52a760178a9c8c0b0b9430243d185ca0f425b7c2ab139d26fe23c89be841f0b141074681855e1a0254ac05b197d0aa622b82a893eb0d1c61f49df805e31ca201c0590805276e0228a9493af06cc66149d386c630ea192c06d06491b4602286d0939f117469a49cb88ba0b5c5c38d34938f2f0c62481de937f0b2c2f449b7855e117c5c286db02522ee45b949a1856603ec2cb822e931705cc60a420f88e2083a4b9c29f05a525a623c8b610c7604bc11f85e892cf11ac23f495f88ce114c23f495d92be257422548f3851209f40f042498122009c124484f815e04c2413cbd70bd1101e20c84068fbf0b34663427f851e09fc0a681e08e2f07d40fc809319b51b361588cd104591a0622f812a8ca30a2413e861f8a7a079230dc2d10aa617ca25bc0250956187a24ac4ab18fe30fa1cbc3630d990e1e12b86c50a0904d609281270269077617d837082df2ffc0b7414b80c602f200ec4b7139e0e1c4e7814b003a0ca46248680803b00744e54135827a00f400d401d8296007401f803b092a26ec4b980c112d2012c60089c6803b052c00e81350e2e0ba441384950fbe273c30d8ba3072d04d638b82e9104e00740a58495024e02b40e681dd026a194412b87df80ee013c02580c112cd07764e78127015a07744ce401d829600744e74717829612544e78127137e014426a801d00ee186c12b8ba30c9a1b143ef8397015a1c5c280439786fa0e5c1cd89c317ea26ea3efc495139e07340ee813513390076093801c89b70734056401d803a009401189bb133a0e6c0ee80ac8297000426d80651342136c0a587df0002018c24a89bf131609144e344db8296136c4df47df803e255a26dc969109e273a0a5c8f3000201b44db8067001a12544e7855f09b6052c4d044db86a61f7a0a5c9d30296000402484db0cb2095c03b86818d02272a26dc4db02de07ac4b449b78002019c0368049092a273c479855f12a6274c4dd89a112d2272c4ab83491935254e1a9884691e7) (ReplayFast.packedGroup 6 0x3a9e1e5853d0ae93a9615e846d17c534f62e58d3c9d4719c433a8d95970a1b6c3368cd58d722dca5a9cd951d4629b2205c40b19a92d3e7528b4f16a60cdc5ac4b4f86760d345a74ea594ee29cc1998a6c981330245a78b3b067e2d4a751cb3b068e2d4a6cacd9514ee0cc45a24d95865a0cec5324c0998122d141958b5898130c3c1998d9495cf064457344e189c230226cacb41065a2d3a59acd4f16b92cce5998d9516693a865c28db09d3f29241968a4a9d3b110421983ec904f11ac4134e9b88c20fb274ccdb1188604ba74bc20104ce328274ac5390bf61772747c2d10be53416273831e993f0afc682452f8a5e327a744c2a7025137f67448349067a2bda6bcc0fb1af132761348c9c907b0a8441e4cc38586330a6e6c2691bf935ee1358d7a98cf072c6334861852a0074290828303c91c5e6e68716858b0b144304daf85423a3a675c46b19d611fa5b8cdaf1caa2c7e530834114e908b61168b7104552a8e5518b1f15c13a4e155812a907b0aac41e4e91802600340564e8f98c604aa1ecc0f107b13a36526819315bd1f46235846d08ce1f42745c6b5090118fe31f8480997b13d4251439b873632f2744cafd06622c2a743c2a117c539c65308e7114e929465288a49065e292a742c44108660fc2413c827090133ae67586b29d07013c35b4e8188d60afc5f14e73827a39ca10fc695043e273449b8e7f8336268a73ec2bf0dad39ee5e183f2901311442278808907b0abc41e420387ae080a1bdc20506f539e61a48b3c9ab714ec6ef4221856205646ad8221045539de04b8e75854204aa6d7cdaf16860cc45a84e7382820782738c32f14d136be19e83491671180e65483a0897303fc20943d987b212e2264c10d1b5d0c165e183050c0613241184e6f897e0c2a46fc451089a237a736c5a911c939ae5b18dc29cd31f2420c87cc84430ac41104927924e106448f4e67856634842f24e65958a2b840c98a4e9cc70fbc1f8859906113986150871c9caf04f472b4c7782a6011a5f7c41d17dd02a6054801a8407080c63b4e5f898e330225cc2030971397615e82d89a7f089469f437b8b220dea72dc8d516de20ea72cc8ab184e239272bc13f036939565a58b57067a29ba119c2b10465350e2628304997b131465e4035806a350a722c7b11c8a1dca729c2cf0b5a082268bc0f7008d18fe31f812e96cb11b468b812e84470af45b2421f8446087a249c493174d2b8e7298ad915c6068c5224e539ca629440cc8a469ca7066c0cb8af09c87390c4724ad389822b4a728c06300ca36ba727c451089e1f0a69fcbc3044e0fca46bc451089e235a14dcb8d1a7e0a6a58fc1eb163d317e24d848f0b350176031805d02452c761518c5f1b1d2a2658e8a891c9b07445624e4b88da0af4724c4810c7e04c2723c8dd083e232a722c25f0f450bde17b81308f0b0aec3518dc30f09390e20c88dc9a3311b415e8d189aa308bc2c08dc11aa1198631d8b6103860b343304e419be2310c6134e3f96de2e1e5c38dc298430afc15e87d682bf276c0af8c210741387e2318be70bc1086607682191be1189e1578b850db61a0431380971c3d38f60bd81ba9c77132c2ce4e3982421a5271bc47b0bed17062e085f49c6b09844734e3388f6341a718c26b02a6021c0da4e2f828e1fd2716c21315a137f60828dfc9c57045c6184e2983362b9a6fbc2cd1bed07f60ff81fc9c4f07ac5734e2585461752711ca4f14a20ce4525458389e2160a710c2c3059623026b8c1c1054a09ea619c49b1865262e1668173059611e44c58d7104a1375e5b18dd69b4f2ddc320427982a2078a10ec50f1b4d07f6153821d1be1059e13c81fd02ce07b260ccc1907e1387e29081e29c3b16d46184e1b8cca19c2704c8e71c1222f2104c20904a1086e0ff821a9c3305cc1668b9296db0afc5b64de59bca22f270bc1210371385637785ea9c272d8431d86609c230a8416c4b918b4e104a154cdf117220aa20b6cb8502d91bbe15786ee9c1f053c04381bc8ddf1ba43778e0d96ee19da705c13d027e06da10ec0ed0439382612e889e9c0f073c3344e05878e144c2bc4d8d859e3632701c4e70945077628981dc9beb161c6fa4e01859611e4383812f015e03fc6ffc7df051e262a0b6c67102d92dde1578b769bfb081c4c54973857625ca6fdc17f03e537e6103829a807b00f426081629bef2d8431d8cc9051e19826fac145043535361e38d4c9be7373c2208bec9a0313a46804df1854e11646f7c0ed02511b7e22f80ed0dbd37b63388dd68ccb0abc22f8b850db61992330c2cb0cc1309e1618c26971f123c2ce46658d022e3c2ea4637808a2a6210cc6370cca08625bbcb850db62ddc10a8b7296eb12f42ce463585462dd4169421d8c6a08726d6c45f055e36b43404deb83ca078401e8c929bd300f401d822a9bcf22f44958de58b5224826abcd570cdd074e14f81d29bc708bc020822c9aef054c6bb4969858a25a43194de188f20b2c0974ddf8566165c23185e48e0f0b2c3834ddd88c20e9422083f482c3058401b822a9bb70c5c1b74dd9875e17aa6ebc2b905a537564ed83a09ba7151c05781f6893f127c24c85be9ba30f4c6e7c2fb175d2db65b685ea9b9b050409f81f49b9711ec2fc4161845637040b04dc982ee07da620c5cf1881371e1de857284830b1423c89bf048204ba663c5cd198d)))) (q (q (ReplayFast.packedGroup 6 0x18600b8061196626f44ba8017006a034c4e480611966105c26a8a92882f27e44bf83e3022a265c1fe8a8f090e2e72003c3fb000e181a030c9c901a600d403089f914623adc25a83fd173a046c4bf411f896a00d408f897f153a19fc5df8119132e0ff4212406193b22724221843507da0c3c21e806109f603fc1fe840f082e272401a84d509fe145e0cc89b889ff269c1f08a8e89f7018475584fb022a26240cc898e89f713544e4803509f6046408f8c8112dd13ee08c8990882f172449289170b120f841f2889d044a25e2030ceab082e01844ee441789aa272401a8017176a105c62e898c882f135401a8c38874b19542e785cd0b961c2440084a309e613ac4d389fb0a922a5217cc7ff0ff216243f5425184a2065c3f7404180823292176c9eb03462512030c443086a0fb421e830f0b4e10344de89c900c227620d7c0170b9a17246598da50b35034e2b689e081970a5c14280ca80c30f841fd8916806b0ca401a80d300c22f0c0d7415d802e111c21a839f0c9e0e72030c15d05f20bb4653806085db057400b82f90c9e034c01a8447086a0e742b682ec85f3005c223843505f2276c1cf856907490be614b82850c3d05760ae80d3006a250c504833b082d0576069803502ba0cf42e1415d932a24f2065c0cb03c9034e06780618652005c01a8297050a01844ed8cd71785018603080d3140e0cac50a40d3867e0cb4502406193e227cc19989f6806b0ca401a80d3006e01841748297088e04f417c80cb018a025400d815d07b2307a0aec017052e0a140ae8163098e079217cc23d138a0d2c4e44035806a08f60d389cc806b00d4194834f06a208f417c819b09f62edc4d344fb827a1334252c1a513450be64fb8eaf09da288c75784cf09fe2f0c1be801713b6073436086cb0a2e27144a98a20847b00d4174830f0b9e111c14c843d086a04f425284fb094e06942c189ab13ee005c14682930c6e1f74113825113ce289c11e87f281a700d449d84cd002e0ca44ed81a712860a5c14282f9127e254c02ac6b103c900d601a8345139100d60d383290e62250c0308c7b002e069c398894300c200dc174813d034a058c4d78035142e0cfc50f4035826e082c16f8297088e0314065896d12c2025402a801b006a034c4bf824907c6287a0d3c13d09822f3a00bc1a7002e0ca45db8656876b15945094017802e27041da8c65034e06a40c7813d034a132c4e68659804a276428289c918161b021dac9bd002e069c09e83b48caf005c4e04403804a31f21dac4cd138206962e785cd05d232f20bdc565129d005e0d28937034e06a44e6818f067a14140d386571d5e13cc0bd81770b9e173426682e7180a0cf426a86bf17f200c41fc89dd13aa100c1da898d002e25aa32bc9ad1379069e4d181a5034e24da17cc34b1281069e373867b0caa1afc32b818f034e196419e89bd05f21aba32cc6e70cae19ec32a86bf0cb2095c0d3818f0eb61abe35789d88caf19ec32a86bf0cb2095c32b8ba30dce135c0d3818f0da22e543ad88bb941a22ea368c6d1172b2e544de89c913ea27625cac5cd0b92332a368c3bd0da21d6c3ee46d18eb6135c5ca86d106a627025cacd9b108d1b462668297050a10d42218ca90d620fc40f286d0941b12a44ec48bb996a271233dc6e70cf60d444e447dd894e12a451b8a1b12a6283217cc02505f119ee0c786e70cf61db626b804f117626f217cc4ab0b9a172411384cb0b460f7417c8b951d5119ee37381a7031e173c22385cd053210f421a85c9027a0b9c266867b0eda160c4ee87dd13b2332e1138e3a8edb19ec4e086af13b20e1c3ad46af8d5e27223adc4cd0b9a172411385a307d625d41d389c88cf73abc35f8bf90cf6275427684eb1382277426f89c88cf719ec4b586c504ae013c03b801f01822562373c1a703622732368c2250da1069e0d281a7037516ee2e685cb0b7216ec1fc82370dcd069e28581a68e67342c46541a7827a13045e781a70b9e17342518ccb13ba172c399876d087a110c2d4840d0eb51cce149828d04a21cca665c5cd0b9616e408685ba8dcf1b9c2704c65834a24da5e7c5cf0b9a0ba470149b5803e00844a849b189ce06ea4d6c18f096d22ee5e786c504ae22ea4d5c9ab134e26a44a989b0932b0ce44a048bb86923192398c347143d170e1a88a06882f287c19e8940834f06940dd850b034d0bb65098a030662253a0d3c13d05260a3412781a5037613040d385cf0b9a3abc25182e905260a34127818f082e24e44d2898f13ce279417689e2882f10f422182e9082e170c4c489a9135a26d41fd823f0e61170e17481af0b86266c4ca807b1325170e11d873285db009412241af835e2504503833113ed06be0d7893b067627c20d7c32d068e24f20d3c5cf0b9a10f42e584e505da170a0d2ceb506523aec0d28ccb1d7a27020d2c1151d763ad40d781a7034a10f4221841705260a341278ebd140e27944d48993141e08ec1ff88ba834b045475a8329087a110c0d24ebd8672272275dc1b313993ad60d98eb513993ade08a89969d6b3ad40d781a71d6d3ae64f2805b13493ade4d18655137205c408a898c9d6b06cc0c786bf0a0a2732759c4ed13a93ac627585589d5f173c2e6813d05ce13342514ead895e0f841c082f29d5712ac25489fc9d53135c281416f89ae05ba2f6c47905922fa42a486470bd9) (ReplayFast.packedGroup 6 0x260435b804113d505be01784cd006a005c00f89b5008206ba05fc16f126e005c01789db0a420a5c14281e5043e270400b802f13b6148414b828503ca02fc0f8421f802e00bc4ed835701562f0a10ac43d051a172c1498443022a093c20785bc80f7066403d416f8a4205ba0d7c96112aa2594741895a82df0ef40178eaf02de069c276857282df00bc757816f002e00bc4ed8297050a079404b8071077a3abc31b80350b92172c1b7857309de154401887e50ffe200422f82af025636f4669416f89c605764ea811987562702069c04117b101b602083f0806301c414b8299051a087c6d4402f874a00c40d3802f00e205bc1de8371176d00c64de816f006200d401783a5034e27342018ba30d820fd2018c9d100da05bc00b864f006226f2036c02f00e20e940d3816f077a0dc40b783bd02ba00d400b87f7074a069c017813d139a27440cd84c7094900be017806d034e2702036c3a500da273449b80d313a20ba42e785cd027a131c75984a281a726f4268816f006a005c25584fd0d822e8c36e81af0cf2046420b8cb301a506be00b8447087a10d422184b4823300d4268816f095613f43608ba313be0f84179811b023101b6174816f006a173c2e6813d044a01b40d789f9145e13b425184cb1462287c756867f0c52045408d8121132e25fc4f4821518a906be4de813d035e069426589d9027a06bc0d284cb088610d41f6816f07020ef40ae890507ce0f8408d897c835f05bc17480350b9e173409e89d509da128c26589a309ae27644e481af1d5901b611282e902de0ef40ae8035002e173c2e6813d1286251c49d84ed0702128c265894900da2b5c3608ba31d5a2502036c94309ae134c499894b00da31146d483710fed06be5d181ae844b05bc2a385211b8d06be3608ad682df05bc1d2417b93ca0a3414984e509d2283c12889a882df069c4e689c5044a05bc4fd8565140505be11289c502de033c0bd894682df08944e2816f005e0ed4505416f844a27140d784a7002e1094243816f147212544d984d705f112561fb82471476134c17cc495144505be2e785cb09da15640f482f91cfe00d44d1804f02dd10961748225138a00d42e785cd027a109426784a3099613e40388da90cb1109627c80711b5206bc2538035172e0ba42e785cd027a27544e484ed13ea128c26589d8844b27140d784a709f200d426880cf074a10944de8937137236a401284b10a022e8c36282571392125433c865313b2005c09e84cb19660892258c4d1094e00d46424425874a033c2124487802e17342e48486884b00d449b82f91346066c3b643f58de2268a1d2c02f13810be600b843d088613d41fb806d1956091c3a24225834a25c20d7c9d10ad62782017c22500c200bc2b089e0805f273403081af005e07c61d6896a805f005c0f88959134600bc0cd80bf126d06be4de8035139a1354255868480c30eac4ea403187062562017c9bd0062057400b81af005e0e04403402f805e130403080e3006200d400b813d05f236942e685c90b350be607185cf0b9a10d422183f514360e941f3870b0849089601889c4805f06bc2588061005e00c401a89cd09aa14045ef86c107c62e8c63e8a14835f01840188035035e286417c8a1709aa2f7c1f18a14835f06bc11244b59442193c4ae422580c2038c6d28031061e00d400b822509f20d9c3fc83e307ce2892112c06101c63694018815d006a005c112841707ce1fe438589d1002e173c2e6813d0c9e131c4b084258a12128a112c0170706200c1f38a37044a156c518411f8b9628b461a8b2480c3005c21a844300c232cc1f6811e882f005c51b864f12c50e963fc83e11429047e08f80610062005c6598a1b142a0f8440742f98ace287208fc11f07020e0c00b826392b2193c4e84225875628e208fc017006205744034061806205741878035002e25ec08c87f71b4a0184401897d06d20f845ed89848233005c1c0838301a72604327895080c325f44bb8031061e00d400b82850b920a4c09e8da500c2132c2608dc1130a0d9c17c4061861e10f42218061081a261c1fd881080c3018418785cf0b9a10f422180d3081e2ed44b8811909c225fc34586c51771046627285ba81a71c343fd84a309ca0d9a030c3f912f617342e583ab130613ac2dc4031835e047c26a80611392034c1878035002e173421a85c90b96110c09e83ed1d56105c4fe85030d7e1b0c5fc866718ba264408c83e512f2044c1b6893b05f2137c018820b044a27fc1fc89e3074a098c24786d2823327f4221843507da00d400b828505261fe41b6811312f2046421289e2882f047c03089c9096e135401a841707c20f8c4a4898502262fc44cc86bf17f2317220bc443086a0fb40308017101d047e03089c901a60c3c01a8017087a10d422189f9082e0fb451883e10ff20db408f84b50226103c4cb83fd101512d64f48a31050a0a4c4bf8425845e08543f6441781a627e403089c9061e00d400b8cb31b4a25fc1f187f9082e0db2030c9c901a600d400b85cd0b92018421289f91286014425a84cb196636944bf85a307c6089c091860713d228cc0cb8bb5135d12d6069842513f201844e4830f06da00d421a844307da28c41f088f8835f132c0d74425937a034c03080170b9a17246d48425090f132c65982271b4a168a212c9c900c213544ec8495126d)) (q (ReplayFast.packedGroup 6 0x2fca07cc05b01f1132602d8d22898f016c68d44b780b614d225ac05b1a4112c602d8cf8895b016c60644ab80b63012254c05b17cd129602d8bdc8947016c251401b80b6006a0d8c1b115a5066e5e0800d192d00de01b819a843b016c72b821c892b014419d8ab0890f30444f04447800e267a16acbfb05a9110e6b88670887b001c4d1899f032624da21acd4f0255109602d82cd038608045bd8d5d024e21846f4801b1ca237ea20bc28f050208aa20ac04513b62da454c40a980b60294054413580b6131c014400180b604d400044039be21df2036c4530805016e036805b0e91100e1508be087f7334c3728be887eb099c64843ed84b637da1f3c3b30d310bb61e182ec876b0afc70843ab857e11ac17cc45105f108565b0863b090a085467d43a78546169202ac4ab00a902fe15080be874b0b3c2fb439588f6337a0cfcaa51c4e2c9a0cac6cf032a06440cf43939c261a721c5c1d116290e1e7468ac2832b2b640ca8af0865f29941978a6c86a70af46e1432f865e29e21a0c0af0657025c0684285800e0a5c14281e0862f0af470842f985462f82179c25d053a375c61342ed88a60a8475242e98aa6344a128c2d104a10b9e05783bd1c950a6632182d6851b0f04240427f856a14ec2ef4263856a33620f7c1c1016e07ba128c55303f108f629d8bf4844b0a8c67a421f84fe2eb210ac0ff172107c6292838a8367098413741a581fe12120cdc1b302c505be5868ac103a22a1202dc19b034a0ccc0b7805b05ce2be202dc19b034a0ce40b782e715fa15b402d41a582de0ba41738af682df066c196833f02de016c0cd8345065a0ba42b68b0a80b7016c06782e905ce30220cdc05b05d20b9c58480cf16260cac57d405b85ce0ba40cd8dfd034a016a0d7cafb06622c220d2c56d16a5066e02d81af0ada066c0d241af85ce0ba45a9419b85d20b9c0cd81a7865a0ce4531411f818e07da02dc05b023d069617482e71ce1066e52e834514d5047e17482e7023e2984534832b14dd047e17482e7023e0ba41738b3d06622d2a0bdc46d058618fa0b7c2e9160d016e02d82e905ce057452e833314bd057619f832d14cd047e1a183371671016e1a3805a8233099c26440d3827204ec13d406d879a01b2065c46908fd02fe15f82d680ef0abc5c286db1b221a02036c2e705d2022c1b44061812e35b202dc2e905ce0d3419d8b36806700cc69c40558dba0d0463f40418ad2078a01ac3d31b6e337a018cdfd14a100be2cb8e96802f2f0c05589da800f00c44e2802f00aa0d4c02a8077017e01b402d8017005e18dc0208227196600c4757803500c2082c14285c90b960a4c1ee82fb000e204c40d8819101211ac24089b70d69001e0d18199126224f4499800709e6252a05fc02f00aa0d7c4e64055805e133400b89db052e0a14423805480db016c00b802f0c6e01041138eaf006a01dc49c806d13d2069c27284e906be05ec4f78eb919520f743034077802e00bc4ed819d019501b600b802f0c6e010411384cd006a04f449c806d13ca06941a989a503361ff2036c017008232cc0178637044e25dc49c802100b6133417380350b9e1734028806d13de137c303868d0d160f7431086c519620e9c03c8393134a0bb46028bd713d901b600b8041196600bc31b822712ee016c757803509e626941d3819b070d016e00b802f13b6016c00b8041196625f40178637044e279c75784cf006a2f0c1b0835f06a6250450f8a070042068c028807904ae1b1428084a7144215ac515405b852e0a141ca839303c9010600b802f099a10d4221805b00820fc4036405b805e016c036cca900c30f1c658405b802e00bc31b828505263282018c05b005e3abc03084f309e208540184061805e3abc00b8035087a110c036806110221ff418b840c80c301b4017806100b600c47578035087a110c03b84f5081a022c47d407b855e12b203bc517134501b64e483f900f601da02dc05b006200bc2668017086a110c5ed806c80f700c40178357183d01de018807707fa0fec08a899a80ef283c1ff81151325016e01784cd00b6173c17385cd180a275401784cd0062105408c405b805e1334018841502ba272401784cd0062105475784eb00c2005c01a805b017e25d4020807680b700bc2668031082a3abc2758061002e18dc105803500f6016a05fc02f099a00c420a8061006a0f944ec807b97b601de4e089b9134601ec4ee405b93b212a44e089a313ba016c2bd84dd0d0e162a030c031005e01841b189cc80c308f405f802f1d5e005c31b89db006a2f0c6548061138203ec1ee820b050a10f41498443045e2734272840d0a7a047c4c08007144101860178ca9178600c400b84cd08862f6c069403180c207c403089c1027a00bc26681a5134600bc75780170c6e24dc09e84cd034a13e4018843d05ce10d42e784470532160c0d78227017e0ef42678035009e05bc03b82570d8a22ea0d7c93700c200bc75781af09ea27020d7c061035e07c611e89c0835f01844e0802f099a0b9c01a85cf088e0a6421e8435027a160c4dc89a3009e1adc4ee4061861e0ef40178eaf099a0b9c2e785cd00c213a4602836f002e00bc4ed83bd0a0e2f0a030c02f1d5e06bc4e684e300c106be49b84f9005e02fc00b8637006a0144018838700ee007c131416f89f200bc2668035002e00840b7864f164a) (q (ReplayFast.packedGroup 6 0x13742c38c131d3a14840308bec8b73161c2ea85211825120e241813c8b170a8c38e45358116048a280c1510a1e06f216ac2bf0b8e070414f82d489ff0b340b981f50da60a3c12d898a86930d245a3833116a90d261a4833d167513ee17182e50cd513ae1668d0889bb11846ac8b7301c61b846cf8c28899f23ec20f8916899b227c48c8589125113260c88ade898f1204235846d0fb5073e13a81cf086912de14f8e80826b0b445c94011802204d2092c011024912d6008875a8077004401d44b18022183a254c0110a011296008858a89470044275442580221092054c011015112860088bce893b004427f4497802213ea23ec01109b909ce0088272887b004426742c18022133207cc01101f10ade00884c8842f004426341b7802212da0a1c0110969050600884b0827f0044356413d802212a202bc011094900b600884a28037004400d401980ae30f200ac0450fe50046008873b002a00b400c82b30ece1bf415e8534805b04fc016813d002206540c7849d092e199c045851480331cec3ff802c802b1cec09e80110286050415080150456038c59a8760802b1cec09f802d027a00440ca818f093a125c28a808b0ffe199a008c011093a00b40c78015092e1454133825b01161cec3b086fd05421abc35b4015805a04fc09e870a80231cec08e825b036e09bc3388b85005a04f409f81210d2a063c1368567105200442fe87fb0ec20adc2298e7703c5004612d81b704de19c45c281210582045c09e813f005a063c34a856d070e09b42b387210bf61a3400880150ec211f43948def0ea5005624e813f0942050c23183f10bca0f4c13e85b8802306dc016818f027a04fc09086950e42127424b851504da15b42b38829087a004400a84a10032176c2d08b8d059a193c05682168c9f19ec2208dce8c7f15240f741418c7e0aec15e81410de90b06016813f027a399210bc0bd01a106de33f802d894204f438886a3036e0b0408b811d04d6193c5ba8b29155a2b4455c8b2107ca00b410b464f8e221c8436042c18e221b0409f813d036a046c37881b70c9e1ca20dbc7110cb21c4436081b7056a17f40a082690582096c380873a8d471c4409f813d1c2e382a0dbc13d0e221b04739813f036e04842b381b8836f1c4409f813d0ace06da327c13d15ea38b455642c18c9e0b0231fc63f0e820b2c37c443f9a921a8a145c28b087e17da401c2611395200604f8b5b16dd1ffe13087288ff7172c1678b8c8ccf04fc09e86668ff333bc68185f08a3315dc28c85788fef035402985fe842f035410b44bb897a12ec2ee47f3844e324a092c125096221823f7c2bf08d638522e7c6370741173616685cd1762173c0e181f3095614dc1424135859a070c0f9817f0b920ad409a84b1024a37e209ac2b50b920b340e18861179604d23f6c2a10fd7114c2d247dd88f61f723f2c3af19b90e2e1c58a868cf7118433d47dd821a38723b6c007153514a62fd85288b870b442e1402f856600ba14bc4bd183505ae1448296806f130401b4137826e05aa139c5c916fd059e13981668ecb0fe45f7422181ee088226fc26b1aed0a5e14b84de8eb711ec2c585f48e9317ec2f14299853211fa3a2c207020a3052398c2b50a862daa390c2b50e411c4e0558d7e8cef096c33b4701854204f416b86710c4e1d94389870101121ada397c0c103bd194e15086528da71b4c38e472388ba36ba390c53b1ce51a7615080ed1669050609f81410d3908f615a823c8e330a8459a467f827e04f46dc81210cfd1c5e08e83ee8e1b11b45b3470b9c720652160c72f05821c8a384c55f03ed1c16228857a8e070a8422e81288def10645b2469d85a21a72378c143027a0ac411545b98b720962373c2af0dcb097c16b46df883a257a36ec2a1057a11b475182d88ab711642ad4535827a117c15082d9163a161c338853504611b4e3378b610c761b0a368c25d0546326c2e946cf88a2363a365c2a10d6d1b0e3838dd319b91b0639d865904b609a413581210d1a1abc37e86b70ec11afe2328e948d6f11b422982d71b5e19bc33a809716c219b40988481015e0ef406846af857a0ae437b469d8aa607d2346c29d053e1c62345c45116391a1e3378dc28d0b355c05f467f827e04f45688ae715e919ee1e38cba8cf32a0451e819314fd199e55e8a4703262b6232cc0891cad195e12e826e8ca709743138dec8c9f0ae415d87208c8719c405f463f857a0afc381462983fe1b7a30fcbbd0825088e111826e8a5314a430f85f7085e10ec5d282810a3d187e13e8289174a10ce219851e8c1f13745e6460d8b62024a0fec25d03f9181e043814f0369170e2a985f88b77165c30641a78e0a0072014c1f9005207ca0aecdfd16e205740d38a5c8b470804133822e88af171422b866a8b370aec71f452f839614ba2c5c5b10b56128a2c1c45312cd15ee1518d40826b070c5d881f3171604d40ef455b8542183c05f453581c63a8228bc0ff0a0f2d84242409388f617c202dcb850db636c45be85d28077024c01d805a8a0708c44ed8ddc89d713ac5d2851909490c8603383208a03146427684a284930a8c72e40dd9b620924340405b80b6037227fc05b1ccd13f602d8d6e8537016c14d44fb80b6387a277c05b1a79138602d8c8689bf016c6a344dd80b632b2269c05b0e2d00a602d8028899f016c67f44cd80b6) (ReplayFast.packedGroup 6 0x2edc25c493f8a6e32fa49ec1e3019a15e2206c0c7154506360c6840c8c0b14242bb458582861612005c605001524ee4418be90fb524e6234828c85c7113c171428b85860a2a146c44f05191bee29b86fa8e530af43944649856a1922499c1c30fbd24c615e8d62842b11ac10a4917855e3a8a373c2b90dcd10961588424918f0ad429d85e491770aec15e878e8f270aec15f82bd0f250a662288298913b02dc37944318bf614a4218429985460a62218c2b3108e050c21885df0a660adc25285849123114c150829890c30f041e188c6908f0acc0a185e0907f2dbc41f470585761c123a0c2c70e811c16292870490530ac425448238576370a408c2b30b2a177a405c1411701202615388228fff20f409544a98db612a20d0c1a115a112a667284a8841316bc10447fb9786271c0f043ef88c20c041f74187830e33bc27485708fef14f470247f38a1e00b23d5c111022a011c31747a5974a177c2318d1e8f2b18bc091475b83021d6a3b5c7110f811da616186c08ecf0a3c07084ac8a87150c5c48cb303c51d8e23d8d8c8ec31394628475d83ca15cc0e38eb08eb716dc12a4759829a105c5c0453188c614c42f2851f0279094e14781c704a616bc016418d831a103a037c31900dd1d560a881b88ea712440b14433838e10ca3a8c64116c22e1436d86b319a91d360a68d4517011d2e5d58c0f082514662bb85190ab11d1e1a8834514bd1cfe157873e8e8302dc360473f8dd2365437645bb88c616ea17ec2fd1a2d1cf623d8d0c8e7703ec6e8473788d22f82295c1c70a551cd61588c3e89e313c4272836e8e570f4c206806b18611ca615f82b90f491c86232849c8e2311a41b983c1076d16d623d85b48e171eac6f8879488231044206810b18d51c064708df111211bfe65481e28dfb2ddc35a46fb8a1e15ca2eec6b50d76185c2ee46f98c822d8433785dc8c53097431446f584d62ffa378c5130af217bc2b946c188da3922357c56517d51a8e0a686148b132234476858911b91a5e15f86b31ace1aea33fc431191d0d261e08e4a858b0afc16482c4865f0d2419744f786023a6a18ecbb7185a2e4a0bec31d02fa13da0fdc10d07e90206135814d010207ea317c10b0c5d192629d8b8a83bf070c0ef462f820e006a305c31906d1180623e861a886b0a8421a45ff820617de317800a8a631504298802c8bbb0a8c5bb871c8b7310f42b8459396ee02fa28dc2a702550e26178838889f7025c67b40878a1e021c69944b585fa0e82254cb8518e9001600287f681bb001406e4137800a04da005c0050015128e002860a891700142ff4367800a1802193c36709e20c9a244c53d1a9910b61de84dc877316e42e943b58c76362218bc46b07820dcc5f480b70a920ee2172c2bf053e364a171c3c10a9239f2170cd4905b10926338824885bf0af47358be884830b2c2e38b610c760904334428583860b345bd8d99198e0a140c0843c85071174165872312d239d213bc289199109ce2fd826284e311840548303185101d631986b30db21a046c88480800b1bfc3b18453000a09c2004c08901a100163b1846d08a60b941718075000a1714157842d0d2e13ec31e86e10d6a2dcc35c80090e6d01d603a85c5000b00143b44075800a0b8c172876308a611b434b86e104e601d42c38b730ed109ce3b1846d08a60b8c172842d0c7a0014071851b1d1203ec3954075800a01d415082af0e7d01d61f982e305ca1d8c229846d0d2e1b8400280750a421a0c139875105f62f643a583d3083a1d72139c76308a611b427d86b5051901d63b1845308da0b8c172842d0c7a04ac04b8e8509f61ad424083bd0d2e1b840028bc900ea1a0c146875080eb1d8c229846d05c60b94216863d025613ec35a8481070a1cd4004c2e305ca1d8c229846d085a185c72e400584ee00141e9846300120ed423d80751a5e0a0c2f0858d05be024c306827285bf128c254840c850711ec13e82830bee34b425a407588f60f4c23185c90bba2e942c9827d050612d469585f6800b0014004c5fb076900163b18453000a28a435140058ec611b4229800505c60b942168617062e1cf2002c2e114220b7c50087630012001424584890eaa107c03a8746876b0ed43b5407581160d544a68075146909de3b186c10d5e1d8c236845305ca0b8c33f864901c604a43198b850d3219c413b82d90e7919fe150873c8c931d8c3608759083a1d1c236845305ca0b8c3248097025618cc5c28b610d3219c433f46498ec61b043ac841d0e8e11b432486bb0de119263b186c10eb210743a3846d08a60b9417186490c2e1bc435986990cff09dc09780ff0a6a096c33f46f18ec6114c24083bd1be60f043a646c18ec6114c138c6a304e211b413b8be10e790ed63b182e505c634a433883b50ec611ac22982e505c634a435a84810c821ba433d86fa8c9f118c09e85dc8a370b94171864e85170a846b242738b9617dc145827d04e6112c28d8ba48a53152c29445b58b6a170a043c0871b9a020400d46ad879237ca03ac6ad00e91abe3ac84190ea91ab612b8c368ccf12042f5c6670bd51aae2a7860c8d470b94171846d19190fae2a18b8907d62a7a346c5531c3119fe16b873c8cf73374333c3af0e0d19661bb802c8c9f36c422f8aa68c2303e400d830307dd101630884048c1f2e0c35545db8402099c5e844dd85f6))))) (q (q (q (ReplayFast.packedGroup 6 0x18ca10ec02d043a38f224ec56f0be212722e0c105028107f60fe87968b1b118c2c688c682f305e40a0456f91b637c4445455588c6260221bc1e303ca132c14485c084c7239c07682b5086e098a22cc2a11005098e49580ed0bf6098c2178d0d05bb1f4c2f8890a848302dc43540ed90ae239c16e87d307f203b449985391bbe15bc48c8555055611643af824110fd116607682b3126636fc2c785950a720f2c160852f0ae61c8428584e91aaa1b4a120c2ab0382208c337824108b115be2aa80ed126614e46ef8267021a187c2b783fb10f115be076893304ce043430f823707f215541fd856e8c3f0acc6df858f0b2a14e4160875b0a5e1c822b7c2bf05561c942adc2d908b31164155866f0ce22d845c287071bc239d40948053013a026407342dd8aaa0afc3e9855b1bca0b744df455b81da099c2aa82bf07f621fc6fb86868aab03b41598933086f1d2449543b580ae13cc0fb42d587f623aa152c437100903b642b80ed113d059604580830da903b647381651c120a9407686ab079613fc16a88bd0fa624ac14580bf0aaa0ed44904555817e19bc31d8b6108f21a1436189310b4e37940bb817501fe085c30f42d581da059435583cb09fe22f443f82d5125513fe29c85fb0a521d24327827d0a9e17cc272856e83df118c48d416581da11bc152846303de239c3e9887f125611e42aa890b0a720f2c0b285d912621b4c07f817f03d217fa25dc0b91a4905961e5808904d205cc6e68d33036a17fc287800d02c907be076846f03dd081e320820d1ae107a610380f319d103b644f88e7097607a47048919125603b42ad44bb897617ec0f488bd0fa6246443f873d1c82248225dc1e911ce382449e41e983d2227a104c2cd011209a40b98d3309fe082428782c083d307a425d88e7054a308449587d3123221fc076847908b23a243198b850f1a19c42ec82d2897712ec43f493391ce1aae355890a83d307a40f7c92b0c7e1f4a0f4c1e90bf614a449983cb0d7e25442a381ef0fa525466dd84b0929733dc1d0813f0be924f64b9866f0ce22d845c28df117d21f1a499c90b03fa239a48dc539079617fa237c5fb0a5225d4237478d85962d8431d87071bc202bc07f8d131b0a1e322ffc0a90bfd22161e48c12908f331455e439f86060e7a408c3c905f63472405c5871af517fe1d083a306060de400d40e781ce17fa2ecc80b113d14fe29f872083a7070441185d903a51e36166894a84b3313c12c45f18d5607f443f878d0a7617ec294826304fe10bc44f81430a9e26342f8478d87f624aa2d0cbfd038e163c10e41fd8d5616843c6827f0b0e098c23188bd03fa24623c6c20b0b423824355878d0fa504ce331827b037e04ca3c6c5fb19b60a7415a853b0e461e3404b866f0ce2078c0f28b850cc605140df8df11022090445e48119182246c10d84630b0e231a2d0c6ab10221f4c131846304fe0af444288470b42246c21b8816910b098c231820b04fe32bc29d893c8b43082c04482690a0216842c08c23125520463e98811108f0fec43f48118bf624aa401cd490f1900a6143828f040a00a2355c85713221f4a2abc2831109015e294861b1a1a10bc02b455590ae12ec61087d316de200c319881316c209a4700446f8a5217ec327813d0a6611bc15b44ef92e22fa2218c5fb0d5610c2269c5290bf6211c61185b31021127644a8df112050b8615082bd05c110d622e8434876b19bc1da8950886f0a844c2408187b2020213bc30f06dd0786147827682b70ad40e181e117160b442e58d5d02b6134c2ab855509de10dc24e460782e6373449982690c0d265605c801a92db01fc00d480b9c6a204a303c0bb0172181c00d4133856a25b2040c1c3010103de1b3813281e303c407b801a81030204405499384d237fa4c8c2bd1c7d263e03f81228d9b09ac366478d8e3a0b5c15d878c88df11f464440ed913e03b448c4139827204ec334445588de343a1c4c45506e60efc1c4498d89ca15c24c5ce1b0b150a1615882848dcb0aec372405b855e016a4c4c52100f5261e0a68b810e9a36cc20b432186420c7a1f6cb6f0c660afc1f689ca930b37c41308c6288870aec12e81ff088625ca16ac25d03fe0b5225dc5fb0975260e22e8e7493030ad42f28ddf1bd525fe59f8b57068e29c2190c32112fb13b44bdcbb703ed25e61b884e706d1037606a80dc92ef096c2c548478bf614a44238975891e25d2408c5ad08fa0adc40849758a9e12c24b8cb6312e512ee29485531a1a18042178533097615c249ecc23127a11f24b7cc431cb525b60f08df50bc924f626584bd127920be613882e92d7172c1688d5d03860ac41288ced017204940a0871505351d061e08740929f07244a74969851e0a0411749658b922dec21284371b15258e73688aa92c315dc2b9853b0bf925764368cd311dd256e10787a292b315243c741cf857e1a1c1518d690482073c341495582a606f213ac1410c91075614f8e3f04ea07524a9c2a10d2d15462a88dc892a318ec5b08de10d8603fc6ba494f859a301a302c3cd0aa218124a6c0b90176006a4a5c17317ca1f7a4a4c66100e919762fd873c8c7311ec25285c280230044060864880eb0abc227807483ab2dbc04f81d483af0ab429285c516de027c31986391b5a19a432e81d6928f15241e186d6928b03fc6d5494388d225065cf828c8973) (ReplayFast.packedGroup 6 0x89c04580d10296048a051c06911c901be48f841f120101a606b81590a6201a405185fd00de0ac41e5853d19ae0efc75340a38a62056406b806908f60f6403782b10a7a335c055852b014624fc25683cb094a042c6b98c3104a501be229806f07a6118407d873b07e2161c05b8be91c9619045b083c30db619bc6c78823108501be5f482a108da19045b08b850db619bc359882310b61b3c35c885080d30acc29c80f51b7e16541ec827719ae02ac08481e3014612b41e581c503b204cc2a180691952089c317807f00ba01ba13bc43103db0fec5f48b610cde208c42e40d782b214c406b81c187f623ba06bc1590a6210c406b845308c20f4c4768be900b6190206bc43101ae0ac429e8cd7015614ac05183cb127e094c25283d91ae612b206bc8df08da02dc5f486410c8a2d845c286db0cbe1acc2ed883d025204ac4768b730d72229c41a86db16e61a0c25785c5004e0b1c0e0809904f6148c0f6857d01ad056629887cd04ee0f4c3d8815901f61cec5ec858708a60aec15084690d162f8c1e187ba84ef0f640ac87b10796138c158853d19ae1c4c055893f04a62a7c0e281c7178e35cc252827689c711a43ec8785122e1f22114c55909c615e20acc7b1056636fc29c8ddf08620f2c3ed85a919ae1c4c12981c504520564113808b0f2916a617287828b430f042348e868adf1b643708b6105b604bc6d18db08aaf114c163889c8a931e0c2cd87c08a6b25045b74531802a217a226c9171b85069606e8130802b11343c7886d057a0a8c0ed8531103e0ac42a4887b01f6005443e841d10e6022c35b825b095214d432081a4802b1134298881f0a9221ec151872708da11442ab8873002a21dc03a83c516c2392c24086bb0c7a0374242401587a60f6407d82b10796335c389853d08c22ebc5ec81c502b205342ff80150c5e263a2abc0fb05460af4236873b011621dc35b807504b62d840d285348a930ac40ed82bd08da114420c841f0e7e245c43e88730b161bd412d87e909521b9c32086b510ca04c424085db0fca220a298c44d05460af4393846d08a21a1c4e78b6110ee121409883cb0dba21ec06e84dd170a101c439450387861202263c3cb19e109265c2824881bb014c06e8128889b140c3c78881089a21f420c887b08ea00bc4418ba110c9113643684310f2616ec236887b1106113420f8873011614c44328267021a048c0718b5d0c662e145b0863b0d6a04c466e83af098d14c6150887b089a220c3c98697098e14243378e611b86097c40f81090fd114262368b610c7617aa281c78f0fda21b2073c2ab1d260264094802701cd132e15e806c88ab11a444843a7876611520edc451074d07660ed81d9074112d624d8b8e893b390c17f845888eb17ec354445991ca107446544358db62e1415786811b62175404b80e30a42140a129c0ab0a7a180c38940f58566094a06fc20301ea037c5ec4217842e2202203c3c31d150efe2bc81c709c615621ddc3c909b90b7605484b4854b0a8422984350af60e145f14277856214f41e58cd7038e098e131855909c617f42bc42638bfa3a9a129c5971b7d090615d806c826f214420f884081af035c09b421f8b52083c34d8406843b0f2c055853d0b9e1c4a10dc5b30b5a06dc087421988be1714343807b1c0e36ba0fec4610c2107861e5815e82cf03fc0b341838a42357a087c3a117920c0432c40ed82f203b2007c00f001a043a0bcc1790e8e25fa0bcc33f06960d34531416394e2395419c8a6681db2c7c537404380860c2205fc11d18321c5a051c0a71971011607682b50a76028c5c4871319ae0f2c0e38a9f008a356c0a18ca90a12354c276808b06dd011607680a30e2614ec1e58a9f008a02ac15a8cd7038a2e2426581450b0e2e2c13181630112034405786bd017a018c0a78e0911ce02fc150866f0ce22d8433187070f2e086c3d0414f85120a3c134824e8147239c3e980ed0146053c3248097047a356c658817907b209d40be890b123223f41c48691130505f603f83cd0c1505e613180ed0146053c4b281091aaa3794342414f85ba239a099c28904ce04341ec811904a6060c25641098a761a8c044826b0b42087a051c0ed0146192404b80111c12042423188e70fa6098c15f8179029e098c15f80ed0a76171c14e81ff0266190a0bcc7231161042607680a3002238243248097047a051447387d304c604240a7c5571129042614e8919117a07fc10c40a38fa60424076853b014615540e38463118e04f413184790596053c43588d306e602dc2a48cd308ea1bac1de83bf0c2623241dd808b0a1209da0a7c0a30bb217c422c8874821305e44738263057e028c2f88895054a240a051c14f019a05e4076814f014e028c084853b04c60ad410e86410c8e2e14376849d08c61634463856f19ba169c6f285470c5e30c42b9843b0826139c09e81c70a61053e0a781798f5e07f43df414f81da14ec15a81e5038a071c0f1814f02a20424131821d0c82191c5c286ed093a1634016850b0ade33742d38de50a8e18bc0be83d301f21d9a084c0ed03c2042413187d3043a19043238b850dda12746c48178843b098c383821d0481042608485c082f309a412a81e902f115be13189bf0dda191c10e85ed10d508762f88be910e90786076853b056a0794076808904d214040e3821d0b1a098c3e9849d03c2)) (q (ReplayFast.packedGroup 6 0x18b438f836681a70a8434b885c80df01bc22980a30f62034c73483d90cba02a43e087db16de11ac4a040a9856614e429184651b7e0f2c227858f01760b04054852f0ae60e8c0a184e70ec1034e073810b01a5060615982670b92166c2d1858f040237046418609059a04343ad858481a71f6c06985828217039c15582b30b9214e42918dbf0b1e0b04297814304121f4423f810b0d6a080413386090b3616546418181170a1d147498bc7012e0b761e583a084130acc6df85230b1e0b04297814301ce0aac23484af021711fc35d86170bc1039e159874908d211fc069c6b5170a2dbc3e0406f80de0bf415e82ab08a6028c15980d3123e039c45b820104ce0b346648cb681cf0bf403780a30566114c06980e7123d034e2a985fb1d1e015c27984e505cd01be17e82bd0556028c03780d30832107c073810b0eae156a085c2ab056617240858267021a08242cd85ad0245042e1ec846d115e0b7429a88b281cf179c1558237036e19bc2f040d38b8e0af4155845308da11fc68c8ceb16ca1acc35a869700a62e1406983a701cd01be15e82b3021610641fa892700de0f6416e8e3f12250fd62fd865d00ae1814267424f84020b342d183f50912093a1dac5530bf60ed474742fd85fa028c25c8e471c860f6423682dd11aa250472d42dd879a14e422780a501760b7400d44b98596114c236847f0de61ad40578b85089e396a17ec0a305fa23ba257c5b703f50bf6229846d05661d2432e8e4308fe1ad45c28b6f11a906de23684530d2e120409bc2bd0a110466166811882170aac3f540a382161e0c08588510416114c08581b7026e20ec07582bd08da1cfc051837502621ad424087e510b904de0db810b08a6082c41d80eb10760af4157855305a211b409b808b079a1adc12d856f0baa14842e085730bb611ec67382fc88fb20bc41b43ab8ade1a0a1bac2af170a1b6c6cb812881d70af415785c508da11fc68c8b650d6a2e1436d80d3025204ac06e85d30baa03ac04884af07be001422b86c906ea0dcc29341b790b6042e0db810b097211f42d283ab0fb516960db87b088fb12e40db810b08a61ec43e48553139e0aac3e08469079611fc48b86b5170a1b6c74985d5012e14846338cf7074215cc16c85c3097e0ae423e87a2897306dc3ec44ad88d60afc03641b7821606dc22982ab08da11fc35a8b850b4a3a4c04b8b6f095a17f459044ad88da11fc35a86db0baa14843598b61089b154c46a83cb18ce33dc2b983a10b8612fc23e84a51cb106de229810b11da0aac2d2410b82161f6408587c9139e107c0db87b10fb611ac15f844c836f39a43e087b90796022c2ed847b0b8616ac27881b705fb11ec2e1873d0aa612b209dc9bf1bc21b0c2d384b8821704ec2f288ed123a0af41558419083e24bc49288ff01161adc0858911013e0fb414188c28217096c04583d9014a17ac091810d021618bc46180a904be0bf440c45eb81c603c45ae8319042a18ca2f2c13b08da114c2f285fd11ba0af43438b610c7604c405785eb00de073c45b82671bed17ae1e6808b01a2025c6b685210aea36d448f45e5939e04ec236873f0146245c1a988ef1c8e390c46a89bf0e0e0f3404583d90b4e02bc6b980a901a104ee155813b0aa60b4447684bb123a0af420c841f124a23fc1ec85db079a022c46186b704b6097c40c851306de0dc40de8319178d04ee22985eb139e171410582ab08da179415e868716c204bc09880af04a206fc334813b170e03722f2c553119e391c2f28e428bd7273c2f585ed88da245c1a945eb8aa6391c72188d50bcb0f2c2ed847b0e7a170c2d585b1036e12b664a85730a1a12b22f0c72905b104660b981188b9f03c411545c18b8221522d6c20104ce16b22e0c41910a110d636d8cfd086916b62cd81608b53161c6a545a1854224c2173c1f705ce15da0c5c3f7031613a41b7417787ee05dc0c5459b840218240788595824e253a2c2c00109c115f620e841911f10bf60a982fc841f236410788a48a8720fc46c453f8bc215ac2f244fd8d6a2e1472d43db8aa6118423d8bd50b5616c40db8c67094a16641808ba8814b072405c8379014a02520bbc4f3082502160dd81bd02ea000404281bb003613f414d8177188205ac1ed8584895b0b442f785ab0959148e24784910a7d0e762308e9b1d3a0e741ea81b689c72eec62c4337866e2d42256c16b1a75068659181a114b112a652c8e2916450216042895489130604629444f87960acc29c8dbf0b2a163c160852f03ee15cc27481428863070c1588714877f153c28a42a58156122213dc6b5170a2dbc3c14227883e1f220d2c08312d9035e150846d0576208c3438671122e2d845c281a5090901a606b853100d209ec0ac82bb054a1f3c38282270efd0a9615d844f0542166c3bf8d5b1cd21cda13dc0d70a6201a40ac87ac80d3035c034890882b3113c3a040d782b2035c1708530831b2eac0c640d780d2035c2dd88d702b2235413bc7410a61035e034853102b211b413b80d711b909de47688d508620c5c47742279272076615882a30d6a1aec33b84a882b301a429887b102b21f0415d8469054905660ac87c31c9e0aec2d04159886204ce3e082e30fb5035e5f480a3855e1d42034c06902b214c405180d7087e249206bc3cb01ea0acc6df87490a7207b466b80ab0212078c12981c50a86) (q (ReplayFast.packedGroup 6 0x14c40f8817b03a507c62f681191141074e01788a2830318ec6ec417b86a619bc33a8b610c7619b43334165857a1a72065c0cb02ca1df43de814516dd059606a8df1028b2e1435a80eb92721f02065c0cb01aa03ac3e48df1055210645c28671028a1e3c4118782828b051408c847b0f9d03ae06a829d0796114c3ed80eb0efa0afc74082d9078619c43db8b8501df022c1958e9281d70afc34e40d5805e1e62065c3cb08a6035407580ef01950356229802f0eee035414f846908fe090435a8531170a1b6c7498119012e1e6c06885d501122a3472641459a1a17ec3ec40ef8d6a03bc5c284028233094414083b481df1ad435d8b850c2e37c432b81b310461e7c3b782e90f1503ae22987db12ce1ad406bcb851be21f2206ac02f095a1e7204ac46108960de40fe4085916620cc0f888c280df097410c40538202087a017c02f010a01bc105805300d2119c00a8453012a1f6415689cf0f821ec415d80e717c100be229806f0b2e021410580fb00a601a400a802f083a0fcc3dc82fb0a921ec2017c09500de082c017808500a601a4233801508fe1acc35d863b0c2e256c41184750f6502563c1808588a6082c0298069010a025400a82c700de0fe406a80ef0b8a0ab406b80ea81df0b7c47640d7904619bc09c80d681d711644e783bb11a90356105805300d2021420e8095002a0b1c03780fb07ba119c06a88410b0e30043a0884a81ab216c157810b16e502561058053002a0b1c03780690b2e377c0178521010a107404a80d51046074c337814516c2361c613825b115e272c6bc88b281ab00bc1fc8459115635e44b78c26812b082c029806900de00bc4198ba108ea2172037c20b00a601a41fc806f1cd2257c35d8617002a025441187b0812b082c029806908ce0054120877880df082c029801500d20fe4037808505be390a037c20b00a601a41fc85c100dd0216105805300df155c00a405380de014c229808501aa03ac13380a9012a1f643e689cf08ce1f0421a86b50dbe120421687b881d7035404280eb00de014c07787a30fb21f3415c89cf08ce1f04073806c81df0354042845300a601bc07d83d30fb2273c3e084611ba2016c23484070f710216075805300de00bc2dd87830f460ae404280f51c8a272c3e040eb80a61ec2073c41d0fb20eec3dc40d58f06014e06a820f0542082c03783dd01ce03ac10482bd07ba082c6e180530cde145c10140eb80de083c06a80e705420af407540d5841e01bc06a802f04ce02a40fd40d5841e0a8422982bd041601bc23683dd01aa03bc0fd885b04b639842d0866f0302040a077c20f05420af403780eb81f6165c6ef80f51a960fcc12d81650d6d035606a820f0542114c15e846d00de0f74105808510b603ac08585d50a420acc419885501fe05ec5d0841d077a217464a884081ab083c150820b00de0f741ec85bb051a039c104805388a60af42368dc30cde19c433a8b61170a19b4242813116ba39d45b78481015e014c06a8097013a02641de80ef01a21894041807f0916006c052874e81cf0af407382b2812b046404a428d841601bc2dd83d3041e0a8422982bd08da0f741468485026203fc15982e700de16ec42d42b3811234c2146c4530c822d8442d805b00ea1184425420f80de083c2298367012a11b441d82b7139e0a34037802f107a114c13380fb05650ade01788ec85671ad436d85a90ba5093e1888710841f0d9c105846d00de114c17e883b041e23b44e7828d10760aac229846d07ba1acc35a8b61170a04ac094809d0132093c16188aa841f114c07d84630566165c3548ddf01ea11d429f855d0ace16f41bd82b7041e120423f886101160dbc1b883f107ee0c6c24e83d7132a07da107c6b30d6a18ec5c28b6f041e234217ec453041611b403780fb07ba0f4c2dd883d10760e9c4e782fd0216174c2c38bd911a9042e36c86e116c20b6c08543a78b7623b21b3c06f015220ec236845306ce021447689cf074e0a36240847f077a0a3422c43a7939e0aac07d83dd04161acc35a8b61170a1b6c09581290ba6175404b809d0132161c290824f0586131c45240858152022413585c905661aa46ef8475134215742b385330b7a0a1c25d808486cf114c037826b011202a441d846d01f60f4c2dd812301fe23b44e782fd025e19045c2805b08c2396a17ec2cb058622b41ed88a483f7114c15082bd08da082c07d83dd1a96161c42d85d3030207ec36c42e78302037638f80dc851b137446a424f826204bc02980d501de1894245872d02021ce2104c18108a20af4236868703f7040c283418181f62e1431e86710dc63984367825b0b5103263378671170a040a04ac3d901f6080413382cd0c1204340fd875b1a96048c2d785990192020c061816b005a006c0fc851d0129042e097810396c21714098813901b9039e07f8e6b090902a6135820102e637343048e31003602e40e487de814706a40fa409185862e8408086f711c101be0378783012201bc05185c10cba01bc04885c107b211b40518181107620cc06980a9051a212a048c06f014611b4229847f0d662d84048865d09a6132c23e409188da114c23f86bb0c2e1ad45c286b316c20acc048883b090a2d7473080d301fe038c12d824f10650246236845308fe1ad45c286b316c20fe441d8d19090a2d7473a80d300a6035401380910206) (ReplayFast.packedGroup 6 0x1a2a059c20300df002c05c80bb01661e0c1e58553024e114c06a80d70ce22e146f887c903660ae403787d881af0f2c2a9812701aa11a432b818101ad06ce2308b851cea025c3d1821b020a170c00d843b073d035e32b845301ae1ad423f8e690fb216d4154879e81af04dc13740b38f0611a422980d5016619c433a8b850cda2d7473a848101c6025c06b80e18d5a03820c0c0f90f460414138801a820b04140f440b38366195c3ed80b30ee61e8c64e80e0826f2e145bb8df10f95049e29c85fb0ae90466045881081e7022469940ef8bba24e2073c633170a039c74540b388a612da04cc211043100ce13b88888017002c019808589fa24e446a400b810a002c0198099079613fc05980db8302232c229817b10d902ce019883b0132002c1e5855303ee03cc042846d0066036c08c80b281b700cc04ec02f1119002e09381370066345404c83dd041220ec15582cb0b8e114c07784810d82209c36b86b30d6a02d405883b316c204e45c28d291bc23a4c2bf840101b6027400540ef88a60ef407388610c6603ba104c54312862362093c13700661de409387a883e3116423f86b30c7625720f6c86f02f623320e9c2c9128d04de019809910760f2c68a802f111a02cc09b811903031374476413781a604661e188ca81cf2d8431d867a81bb0f0c46640b38556114c01784810d6a2e147498129012e0344059812104262bb2069c3cb01160bec4bc84610a72120c44240858f6200ce04c80e70066021406980dd02b214c409389390d76177430b88210cae11bc40e40dd85c221da069c03301ce034c2a481270ee9034e07380330a921e22042c03301ce034c042887705be0fec42640d3810a1e243bd82e50f89021649c86b5170a2dbc42e82e3103d020e43883fb11ed00ce0738099005e034c08c88090aa607dc1688d250106022c1e680d11d2202b401f80331a3a144c3ee818a8107046422983dd026e037404189390d6a17745c28b6f10b5020e1ee811908a6094409b80dd08da0a3c2a982d11a4a0604240847f077a020c3198b8516c219c4242871d0cae07b412d808517a224220c0c5dd12210376017889712720af4236802f0d661ad45b08b85090a04c45b780dd105904de3e0827b1271034e06980e7079a022c0688097028a0af409b829d08a61adc73a825b04ba18cc5c286b51272244c6fb88b2826f00bc0a2846d08a639d43198b850d6a120449c81371131051622981451ce9034e073818108a600bc0e981f101a6210420e8855109621741e289391cfa1acc2a3897b0429034e22982bd08da11fc4488b6501a6098407f883313261f8a0f8c2bd05da23d44e58d0b07da24020e9c02f1056225c451809f07da0a0c443418188a611a40c084810782074a0c0c6b5170a1e0c5b7818103a70f0c3da4181970a2dbc25b87c481cf026401783cb030213fc07381f1057a074c04582fb06e225e41ce850d0b3a0f546e780e307762d745c3885a83a707c41e584ff03a607fc104820f05be2102107c45302f5082615e8873083a21f440f88810fba01bc43241ff88a611b423f86b30bba2d845f4888083a7114c1e584ff005e14c40bd82df03a507c61e584ff03e20eec3ec41f188a603540f8846901c212020f8c6b50d76185c3c281ff04dd039e01780990796060427f8809014a154c0fb80e708da03cc22980830c662e145b086710d6a121438e847f090207b41e188fb0fba1cca0f6c02f083a1d944498d1303661ff2079c08b05f603cc62b836881cf0f2c05284ff08a6020c5c286b501ce11a424080e1077603cc3e740e781ce257a0c0c0990302082410781ed0796022c17d83710a260eec3f6888303e2085c43e41f18a6211b40f882610fd1083e10f83fb08a6083a10fc2ed10e5083e0bd82df108908260c082038fb61e0c172878e83ff2ddc3c841818796026405281ff057a020c5c286710406022c17d83bb03020da44bc8c57073a07dc2a6813d1b86216a101c45308da0f2c0528083170a1ad42408633078604dc48041ff814a0f2c23484530542020c5c2863d0d6a1b8c23f848101c20ee404582fb03020da44bc8c57073a07dc2a6813d01ce1f3a070c3c30f71020e2298b5d1cea038c04b800901a201fc0418115003607a41eb80e1050e0a3c6e2412792862dba079c08b07920bec1b485cb07a611ec6e88181063203cc04ac127012907c6150893107fe1a120e9c82d077620920c0c08b05f60f246e88369063203e2059cac301a202245464099813202cc46e417b858e02dc0b6c3c30d8102ce04c87b108a600bc059888d1be218cc5b080cb97d221b2059c46d111a37c41548633170a2d8431d86b5090223b408c867b11dd026606580990166059442840e98df22fa2059c02f105502660bd81650fda02cc074809910f607ec48283ed116d03a60f8891f023224744e78904816705940c081d2813307ec2e382a108a60af4236882302da19bc38c812b16c218ec09c80e901ca026424281310bd20ffc05985f7189506061e582a108a60604319866f025606cc04b8009101d06061508453057a11b45b0813103023a920fdc2a10cae06dc33741d382ca074c0f8c2df10f5074e22982bd08da247c2a9811903ee074c48e86870bba22dc5b084810ec604c41d78c57075a2c3a0e9c2bd123a01be15081ff00dd05ee017889b05be00bc22982bd08da)))) (q (q (ReplayFast.packedGroup 6 0x2dc3208b7705ed02d615a85fb0bc6056447a40578f7200ce02b800b006601740e1845304a202bc05a816d017b0b0c15e88aa816b002c0e18251015e11a4229868d0b6a00a428186b316c21a4c09882bd11ca093c46a405780ba00cc00587b108a611a41e184810d6a2e1473a80970d76185c3598693038625ac12886490f3202bc3ec82a90cae1e8c346810f00520c443b54037856a14ec2fd87a500ad00ce02e8453001600cc059801508ce107401b817b0f6203743ec403789a602f2019c453006621b40bd87b08067114c07a80b500ba03d4019845303fe107c094810902f60af4236845300162194440825d0bba194c3658481011200dc19f834b04da18dc59641098fba0422094c1ff083a114c0bd887c8067114c00582b50a7614a42fd80330f4a125c20f810982f621ea07ac05d01ea1e64005805d08a6042420e841f021e1f343ec87a30f921b44329865707a6161c3388b8500b63a2423080e31cf5043e3e687dd0f91042602e81090f1e0aec3d1825d08a9042645d87d905521f243ee87cd08ce1b7c37e829881eb002c15a853b0a5217ec3d28497044e00ca06ec2bb05f102f629d85290bf609fc0848143026e061c2a7840c8067002c22982b50a7617ec139827f0bc610bc2318437012e02f4236847f0d6a2e1473a851b006502f622983c308561ad45c28e750e1502d60bd8530813b11ac229839281030204722405d816a017404e89010016070c23587b9119623fc15080bd115e07ec0db889300ea0ac466b88f4817b002c3dc846b0c0e1984014807511e9027605a800b00ba070c32480110e62025c48087b9119622bc14188f48107039c73a405d816a240402e85fd016a002c041853d01560f2c06e813d06ee2f2202ec0b5120202d4433846b001614ec15a845301061c4c05583cb01ba2a7c67b873107d603d42c68637038a043c004850b017a1af40a58961013a0174395814f0a8e096c675817d05421162041c12901060c5c43941298f4e1e1c17187b4816b002c09481c3016a02ac1e580290e62022432880090bfa0c745a740b5801604a423484530a061acc35a8b850d1e060405a80e50316228c477892f057a07620c5c00b0386384c330827d0cca23b446182a1036d03963ec8d6b0f3102d635d86170d6a1acc23480b50fb623bc2ee892e816b114c5c28e8901ca146c0138df1054e18ec5b085c703160b2c3838cdd1bc226fc09c83b3016a02c434c84a3080215fc1e8418b8f62164c3ec418188a614ec32480970a3639d44468ddf11aa0e2446e413d879614f40c04129825214c4229813d02f61f6a09ec45303a504a600581290a7a02ac1e580dd17920ddc09e8262830308a4753413d8016082c094821d01560f2c004853d01ba2f241bc80bd00ce052c35e8377088211a40448cf7054e114c15a87311b7e0fac0a7813d0a16048c207896104b6151c0c0817d858a2db422c8cea825304a40be41818fb605ec441417d82fa11a41538453078a120435986b50d7618ec30b895d0f260b5c5bb87d9125e0c5c4404129801614ec094817d8f8221dc1fd89128253002c15a8469054e114c1e284810d661ad435d8b610c762e1430b812b0252025c0f281bf12ba1e4c16b820d0cd2171c49d415b856a14ec29485fb04e6177c2ba8579085e12f42a78513028600b46f58581051217d209bc2b50a7617ec2ef85790aea12f41df412782fa09d206dc2670849029e29d8554805314f438980db01562da200ec5cb05a2029c6ae815b129a14842a08029003a2de204ac09503f900be01789088233117c1ba40e1829a1b3206ec3cb04a5015e2fd805681b708740f040a7814e10c2034c3f900d1035e24c89748167082c03440158416005204ecb8b0eb902661c58ac2810b01940c5406f8fb6256c3e640539212241448980531165018e1fb8694805f1064482400b801601bc042400b823201bc234800b005e0f2c04c806301b60274017800b00de11a408c809900c620241be8453017202ec07c80b301ae037423f845908f60f4c2e183ef18362f6206ec4530d661ad45b08b850db61ffc2ea80970a42113206bc02f001601bc23481190132018c476409d801601bc2348119015e027406b81310c8e1bb44ae409d805e002c037846902320264031880908c20f2c22980af017202ec07c809d0e0e19045c287ff012e30bc181801b07ae016c476409d88c2114c47884dd01ba027424081050d6a338c2ff40638796114c057853901a613fc07081ef0176018c03381ed03e22e445af40e188a6041444682a7013a1c1c5af86410b4e258c5c28107025613ec618409d81ba1da44564099823201bc234800b013201bc04e80d591da0aa446e409d80de027204cc0af005e038404c80d7026219045c2870107f60352070c3cb024e0384477412788ca14e422982cb0e0e2d7c37986410c8e169c7238e4310762e143768e9319ba025c2a383a3074215cc1aa8c50823301bc3d840e18aa6049a06bc2cb058e21ba06ac5311be221a2059cdd1023102661e584ff026d01be150800b015e1c340378783028a027c3e0406f801601bc059878301aa114c017809908d2035c3388675170a19b45ae8e750902038c04b80e08133026409bc3cb0a7217ec29487490d7e09f468f80c11295026604c867101af208c3c7409985422e1409b8b5d1be21e2c3e582bb0132) (q (ReplayFast.packedGroup 6 0x22a20c3c00b1179060600588be82fb002c460417b80161f1a0bcc00b116905b600588da82cf002c43c4165801624620afc00b10a5056e005890682b3002c47141518016248a0a7c00b0f7d052e00587a0828f002c3d7414580161f4a0a1c00b11d1050600588d2827b002c4454137801620c2099c00b0f0104a60058848824f002c41c410f8016215a085c00b0e1d042600587e6820b002c3f040f580161dc2077c00b0fe103b600587f481d7002c40a40e98016205a073c00b10190396005880481c3002c40940dd801621d206ac00b10d5034e005887e8193002c3ea40bd80161f5a05ac00b121d02ce005892c814f002c495409d80162162040c4770101024629b8278810f16c46c04085858205ac0fc408384fa2a5a03cc2b104d6383c11084df0a16081421e4045801600444734015806e004603c800b0fa6002c4908083008a24a444f8473010a242c1e5801110fe002c44f8921010a242c0e682f3055222f448c802f09ba204c0af88fd0642051c00a401180160af449485c5088622f41678be9016e13bc320864504b600446b8865f02cd021600582bd0a4a2dbc0eb88010c6606fc43f825116c2213a041c00b125611c402285fd0fa600ce00582bf008a24a444f89cf0dde242c66e83cb0a8e00ca03cc00b1242002c03a807900de215c495800b0fa6002c49482bd010621fc2a98cd1015e1be46394083801603a44944081857a117c1508e61019224c203cc00b0bce01bc2fe80751252215c3e9800b124211c415f82f3117a1bbc66e85470066031c1fd887f059a2ec2019c45f0aea148403d868300a6022401940758016227a037c00b008901b623b8c6880d311ec16885c303ea072c252405d81da05e402e897f06862d0a02ec34f1cf1015e00588391c5e222a029c00b0bb100f600588fc805b30ec0164037801621ac16a87ae805f154c168817304d213ac72981f50b660724043816a8053002c473401d865201e200bc00b1bcd00561888ac080230b1c2e2812f040e3a62005c017079a002c00a808b006e154c09a80850c0e00a40058015038600dc12880af12d6005c1e68011003a114c03485b500ae392c68c83c1005d00de0088015002e002c2fe80370fee00a201bc017079a004400e846d00160054045803d017a01743658053006e0ac437a806d026202bc068809700de020412f880680db19045b086650d6624e44884037806e24e444b405d80220074236801511aa23b447780751272062c35a40538d96097445980ef118500f6008801d08da002c00a81c3002e022c16686070166015c01e8053112e228c4a488a080a7035415e82610d9500f640d806d100d00de446888712a6228a008c00b002a070c398801d002e022c22983cd0c9208f40088037014e025c65880bd007a1bd402e805300de020404888e481031b2c141825f103501be23684531156020c462403d86e2144c01e406d87820272034c00b002a0074059846d002e114c1e685b500ae1624721847f0d6a1b6c5b988ec80af0b340e1808b020a015c034405d87b2049a00ec00b002a01bc4b5800b002a00743ec806f0f62070c00b879905521f241dd87c11272017412882b900da1e8a037c00b002a1ec415087db057e007405a879901ca02cc374867100de020416b40b5803a1f643d887db057e005c02e82a90f920eec075401d803a1ec2059c2b10386099c21280070e5e1732053c1c3079a08f42c680a702a2144c1608960810b070c128855305a202142898c950df60dbc296863909c501b61e680570f9101a606881f302fe050202bc0bb0172022c07c8105129a0bfc68e83f306e2043469382970cfd0076005801503861cc43248097028900560368057003a0054163820b00d2005c229800b079a056c05980b702b21bcc46a82a51c8502ce00b808b00ae002c00a82c70d96096c0598453016e2fa40ac8d190c821064414891d054a2442036c01d002a015c0e08015041601a402b801708a6002c05b83fb1a3202d41528926803b015c00b8453001600740368531111a02dc5f481591a32190444b83cd02b60a944508119113501b600e806d00ae005c00583cd02b6034c47681590552235415288dc81a7005c1e6800b02b6015c00b800b01ba2fa40ac864112222e141528df1123901b64368057002e002c1e6815b11021774154893910f60a9443b401d80ae007429883fb114500760368057002e002c06988ef016a037400e892e81a701b41fd8056816b0564489406d80ae11b400b808b08a6002c441886d01ce059473a887b079a025c15280d110ee02bc1a44057802e114c0058057041602cc03484670f6222ec0368e871cd20f0405a40578f32015c3c787990f620aec00b800b079a056c3ec805d055224e43e480b5854a1f0202ec2a70d6a383435d40578f621e3c00b800b0fb604cc4ac801d0fde1f6201bc3cd02b500ce36c86e116c20b6c09883410a35007615a83cd01a636fc10e8caf1a3e144c2ac8960802f00cc00e88ff055e002c00b805d08d21ee40e1896b04a2232c44980af057a0bdc6d38130803b002c00b805d003a00da00bc05708da00cc02e8453001621cc46582c7054202d447f80f5112602cc0ed81d9083215f4240810b01f60ef47128b730a42161c070823307e63a145e18017179103d6019800b00ba02d447f88cb01bb0a84163846d17d2) (ReplayFast.packedGroup 6 0x1b1408a8050823700ac5218ac504ea085208ac02b1486008414c40518d4a095c0158a43158a085408a8abb03ae00741fc8c5700a22b0208ac02b14862b1410a804f0039030e12b86c504e901660158071148500ae08a802b06ae2b0402c8ac3075a030c548403b87c60a62015cabf005629fc01d8ac100b22b0c1d6805581822a4201dc11506ba2b1c562811b03de2aa2015cabf158a045401d802b00b22b0c1c1805507c604fa02ac05503a5044e0e28055973609e201dc05907f2079c5618115158a044c560835d06ae019c5638abf159607bc2688055155229fc01d8aaf064e31b2089cc8b1589016608a8ac506ca0d6c1b08ac715822afc0f78aa903562b1408a8365158e0d8455f835b158213540f78aa902262abc0eb805904ed06ae56283fd02262aba08acac5022a2b0412c8ac704a606760d58ac2822b31bc1068ac3158a139c27a8ac7157609cc08a8abf155e067456484a700ae0702106cac5020e083455f8397158d07060908abc82bf223c34a413f82362aa2038cac504ba2b141438071031e0a341fe8aaf176a2aec0cb824c80e32b1414d8293022201445628aa90042007430e8bbf00e204fc56683e5038901c6554802115860a1c1878071158a2abc091824515760eb40af8d35152104fe143807109e2098455f813f0c3219540e0849f07f20a32126c1171579070611b824d03810a4e1308abf06be0a4a14dcaaf07fa0a32149c071158e0a4c55e81bd0346038214cc11115510a4e562828d07fa045c557428d84c22afc0288071158a0a341af8293158d0a36568830f158a05741468689177e075a149c4d503ae09de63c8276851b09dc26c856115950a2e0378ba6850f2b141028ace850b0f844fa8b9b03890986187807105de0db40d583688383307455d41ad82ca03c40ed41ab8ada2b42021c215007a2b1c0218abe82f70af40a7416388ee09841e7810102c6101466141798bfa067a0b3c64116c220a4337897682bf06ac0d6815c826f2dbc04e4133887e0512093c127026e057c145813281cf05ec0b3817901ce070423981011ac21b92141c1f1005109fe0418bb081330264544825302dd09ee5708add04922b6a0ebc32903ad09e619482f483a70ca40e941c58652071213bc329062909d61948504807b0d1c01e4273868a00f2138c3430079098e1a6803c84c3106c01e425d867600f212cc3390079094e199803c849f0cc401e4249865a00f210fc313007908561a8803c841b0d2c01e41839776060a02bc4d700ad01a62a98068824b0c1c09241f386a20712046c08d0919073e683821e807312fc01c408788f6021a02dc45f00b506be22f81ce808712fc02141a7807a06bc5e981a6820f0cfc01e40cb8196051a04ac3d30e5630c4083809480bb01741b8803c8393307c10641a192d20a6a0ccc38d1789060e62b8c5903e5058e188803c82c300f41978bc3034105761b78163007904ae10a830a823f0dac0ae803c81e30bc401e40db88c2117c1578b850db6016c09586830882060a062c11d07e5015e0b881990d8d000602282cd01b6159425d8057000205fc0b980f10402099c0638565018a15b41e68321079607e420b80ed978600c6018803c818b03145d9816081b703b40228267059a12ec000817f01e2015c0638201059a07e414081cb1b82180406d40ed80ae154c022826701b701bc1e58143040600bc57a4057890e036c0224001890e0b3400081c31726181c06d81f30aca158c00880c5095203b2000c057023e000202bc0a900890006166800103e607d4062856309520382000c3cb0002099c022400183920a3c03786090e8a31c40d2801b0002014c070801115c6015c4234001851e18240e581c905020b340788de31b8200046a885910582092208fc565023d092627984e5172615142b8422f8aa202120c0c3fb01a5019e0338aaa828706040a141dd85460ab4093408f878e023c0ee422180de07a210ec1c3018e0334384808303e5086e4be8c6e82c7058c10e821b044229a2003c0eb020a273c072400184020b340038c83045e37046a880010b221382120c2cd04b108f62738d108467142c3f942298bfa002c2cf40b38b8e17140594227853e183a110c21d066a29d210fc3a50ff108760b1821b06960ccc535421b869e0d3419b416382c639541a8833b169908660fd80d5058e051a0d7c1af1d3e293a0d7c1af068e0cec57b41a79c46069c58483511615069e19d833d163504966a186fe8067069c4ab40078526001c115402f80de051409280530c0e00bc08785fd014e11dc0194125828a096c1008609043225ac0928285014d086612d82010c1202a4087806f03d2117c71f8dc3163a15ec0ed86710b0e14841e580a5170a03c43408231012e375210bc0ab130d06060a089cf024d027e22e89cf013e050c0c082b91b5d085625f84c50af1084e014818701a605a407041e19b620782108c1fb03fa0b5a107c2a319e5083618f83251361078638181e0841309246d84207815614f416e403986c600e4185409381260c7a005c00b0999081600584948407002c61041ff801638820fec00b1c1107ee0058d3683e3002c6aa41ef801619f20f6c00b117107a6005892883c3002c48641db8016242a0ecc00b0845075e005842683a7002c21041c5801610a20e0c00b122906de00588628367002c458418b8016))) (q (ReplayFast.packedGroup 6 0x1bd41868056810b00ec03a804512d60864110814508ee02a412d808481530abc014844501a5021610c88290c8219c4065858b050602245fe814d0ade159c30a8cfd1a89009603a803b008a25ac11083cb079a033406380cf03b6049401280a90ada261c0708031176e2b8a012c075079a0f2c09281db019e031c06682210076051423b82af08be17444b58219004a02a42b780850b0e317c24985d7063e148403e80830be502a60128219028a0abc03180d301ce02dc0788aa0810b0864157874d05062ccc07340258316051c0b68159004a035203ec563019e00c203ac22100ea0514014803b03f60f6401d818700fa043c4b580d302ce2fa203ec47708be0abc2e28e6b17d204c409780d3015e154c1688251097606fc0d289cf0d0e19a40ed823907960cac6d74075807601ce03a802902ca18a40c34071978608b201eca7b007a2d22035cae915d60924577406384d60042030c6711cb901666b085e080af01445a28b5904e229da028c0511682098c5324051820e00f4539404f81ea03a41fd8108809b1abc3b1404b849e296a01dc029007600a403785b5002225ac025804d009e00a42da801104ce25ac2a9804b05422bcc1378671021e2e145b7814f02b60ebc6be404f8b6a00a4008826712d60004025806f15da0136087802f057a05ec064852503a9012e014806f007e16d4008896b01520f2c024c10f008707a40118144807f00a401dc06f01a604cc0f440338a1e0552016c061130d00ae5828b11049e2962012c0b702c5008e22f829f039a0af472e857b0ce214845c287ff012e07441d084150005008613e8c4c803f10f4016401983be09f45d84013803e341400f8025002600645db8c99148a28fc2b1804e8033139c5de800d1cde2edc64c803d15b62a842b181f7009a2c02009c01f09ce2ef40248bb71946009464c8021007e00f40098019194e2acc5508adb00762c0a00cc3dd07f2078c015810f0006008c0e88ae5164a2adc0c9807318060062015c67915022a2c0158a7c8027007c0108025007e139c5de800d00262edc001840b009612fc65384a103c6010c019810e809700f401183dd07f22bfc4de89bb15b612cc025819303b21a84326814917ee136c541403f89ce2edc6518c99126a24dc529803f0816010c025805080ab05e40694051993228fc49b893509ce2ef40098bb700a21024231814503b607a405b852501a608740874051948a28fc175804f94aa07dc026c1eb01a5012e1e98e9b178a30ac2c083770465010e0cc819a807f29145208a3f14ae00ee121803e804b007c01282630076007201fc145030e02dc12080d28077139c2b08a55075e08d451f4025803e34140018021003e00941c581e3021d00961fc89c3004a12fc250803f07322e641858309070e2b7c1ee838f1946102455a8b170057076400c865b0d4d008600f84e70ad200946248020804b0094131810714910096526803d15f1008611a80d0803f007c2b4802104ba007c1248a49194e000c52981e304ba09245248ca7147a07440874021803e292c2b4803d15ee329c0f1816f021d007e00f8a4d04ba2c1a00fc25304c6292a00eca5904c62c62001c02b148600ec5578021157a010c0de8003046e08ec55d83f70235000e0158a4300422af40218ac703462b1410a803b155e0134001801d0c32187432a8bbf02e2075c55d83f907fa315c56040038056290c0108abd00862b1c562821500762abc0268003003e009453f8abf00960fe41fe8ac1009e07cc1ee839b1592129c02b8c571575013e10a81a30381012e31881d6808700ac521803b155e01345628043159e31b41028ac10096075c1aa86a7157e1884012874280972b140158a4300762abc0218acf040a2b040108abd047e2edc55d81b504aa065c07740438056290c5628043031e012c0158a4300422af402181971576063c2728ac5088e2674027835506b20fdc3398abf1586092c0128285159a12f42c0816b010a31841ee81130706030453f404f8056046c521404380860382025c25d007a2b0403e8abe808700840158a43158a06d40278aa900a2012c02140518a2200ac521803b155e0134562807115820d5455f8025050a0074566861d177e07141ee828a809f00ac010803b1b41012e0158a43158a111c4ce826304ba00f45618ac1157e0e441c68409064900860158a43158a008410a8ac704c60672010c11d155200ac521802100b22b04562804b06aa0d6455f8ac307c6044c1c08ac90ace2b42025c02b14860474554802100b22b0401d8aaf009a2b1c0258c6d009e030c00e404b8056290c08e8aa900420164560803b155e013456281d70d3e1a9c31586210c96012c00e404f831e057a025c237031e018a01dc02b1486046c562802b1486045455f803d00a22b1c1ac806b004a00ec09f8742807706ac0c7802b1486012c5488051158e013c55d806b0312045401d80b90f56315a01dc115157e00ec0158a43004a2b1401e87430096015201dcac50056290c08a8abf007a18745df803b038906ae562802b1486045455f806b007a014456383590355070635386210e3506ae38d813f8c3a2efc0eb83f91a3904560288ac70056290c56281150056290c0288ac706aa046e0388ac0822b09746518ac080a300ac5218ac509f201440c7869503462ed455e8acf18b6081456040518236) (q (ReplayFast.packedGroup 6 0x3974015866f0ce22d8409c8b8500da39d405780b1012e009c002800901a2188c02781210142097c03b8aec8007000400581210112017c00c8003032a330472f848f0922305a001c001005208844eb83230006022c09082a3006e004c01c80db00c1006608281090c7e03a2005c00b00de17f41418af5006a09b2005c00100de17f400e800b0a26006201ac035164100de001819513a600dc01e810715de0644570403d89922bb201bcae903222b6a01ac035050608841578015041600a416b8671023202040a24035802a01bc2fe8037006a00a4110814504d6022422f82af000211dc2b785d51b1e14842c385791af6144c028812b0566036c4a2403584d602240198221000200d4018403784d602240198221000201bc2fe837d139e043c01ac0790dea0c24028401d802e16f459540199bb61462009c06b032209ea005c01d1641000600083cb0442002c0a080dd087e053a005c9cf003100061e5800b002600041108031139e043a018c1290282053c03380b48033002c08740018002004c03783cb079a17f400c81ad079a0f2c5e98b048033006407980e0803301bc00983cb079a033c00c4001819e00046998013001601bc1e583cd000e00662fe80188003031c166800b00de0f2c1e685630ada12ec68981f7176e05fc07c80070082000425f810d0069004e1e5806f0016031c1e680cf04a2154c0fb8013028605d402182d1097603e45db817300620a54140828f024600dc008800f00e208ac3b6803e806f072c2a98e330c7218bc2b68157037900c6021806f022e050c1ca8062802700ec006c28300de043c04f81da80170f341e580cd001a078c5e180cf00262edc0058031079a13a42608514801b033c06383cd00262edc00583cb0abe15ac29b852d001a010c66884b1039e367421c842f04fa0a243fd8717006d004e067821d01a600a4009803b0019004e01e821d00160f2c1e6800d008a010c15082bb03e20b4c3378b6117d2052c0b48d3f0d2a004c732404584da084a01ec00b043a04241e580e506e601bc07585c508b6042c1e683bd018e03d45f48477016e19043228b850cd6184c6d88681076e009c06c809b043e03dc51f401f8aa604d200cc161176e12a200ac1ff0406051a006c00b00de0f2c06680c7019e005400f801900aa013c49f82b1079a2edc0068267040201c401e80418892058201ec3cd0ada00c2006c93f079a0614666800d061200c200cc0cd002a033c06383cb079a006201bc2830095006610e8bb70031007e00a80c700de007c10e805480330f3413f80190ad203b200fc3cd176e002c03780530bfa2bd408b826d048e104c0224015819e0334005855f0aca158c00a82b1127e2da40f28c33038e013c25584a8802b0f341e580cd0abe078c5e1800b00fa2edc63584ed043a00343a98558801700dc1e68015019a02442af8d83003e0f2c0f18bc3019e1594037807d176e08746198e3b001600f41144037879a005406680910abe360c00f83cb03c62f0c067856300de01f45db821d037630cc71d80c4803f007c021402b836e0fec0be401f8a96011423d83d3094a104200ac03700de0f3400f85fd019e00ac0668091018e033c037801f0bfa0f2c1e6812517860c2402080730032003408b8269009a1d2c00a40418a020f345e186b1008206f2025cb3100962cba026c0c7043a0132039c08904d603ec5fe85690e69007e0218037019a024400f826b01f61d6200fc04300de011423d8c4719be16c42d58c1b02223a1400f4037879a2edc03a80cf006e06ec64c81f7009b067c069403784b6033c03a83cd176e0f2c0ed804d056233840a682650ad234140f18bf5044223cc04b845b1c6e08646d78036809b01d41e68bb700de01cc30380d3009a035c042404d879a2edc18f8235009a05e2039c075079a0f2c03980d3013202a418f80931c6e16ac21e85b9036223ca054c60d008901ce1108bb700de070c5c981f7017202ec039827d046a03e43fd84b507e502661e68bb700de0216063817880eb033c1e68bb70ada33840dd81b907962f0c3aa856b00de033403a831f0936167403785fd018a010a03ac0830eaa06ec670806f0bfa010c23d83d30bf2129421980be80cf06bc0d94043808600941e683cb0242069c021806704ce01d401283cd06420322021c075004a0f341e5806704420c1401d8043010a00fc0188321015102160128075079a0f2c0218d05034d010e0678024807f02240e48030804b009403a80850076010c13e8281007e154c0fa81f9030615cc68085130352030404c810e8087021401f85530ae60b4425d822108be019c021803b028a11dc01281dd0b9600a40658b850db626dc6d885d3051e0a44071858719da07d40fc82310342054c68040cb83f6154c320867102623984057828304a207dc14781a902ea173a054c219028a0a0c05440438076010c064c2190442096c05481448087096c01d8067004a08842e8807504d6049c01481fb1c7e010c0ed40c38a26023462b815c810b00ec06182210a420212061c221028a11dc06185210506022401481fb0755030e12d8521044200ec042c02903f601ea033c075007600440c5814702da0564720813c80af019c11e8c58804b00ec1108075028a01144b582190152096c0428025007601d4022896b043208840a280a90506085c04480790a02) (ReplayFast.packedGroup 5 0x29000a000401d80a6800300040038003004a002c29e80ab0e2614ac1038cf706020034008814d001100362e584a50129002e110800700120004001802503f60a8c00681fd0422002c03d8671003e154c2908627035215ca006c0fb04d61cd4290802c80170884003800903b60004001802503f6117c151806f03fa00441088daf00f618d423d83d3031a19c41c2837f0a42161c5c2868f03c2038c1f98ccf0de238ac0464009828a001c141800103f6088403d852108be36bc04b8083000600941ee82a3088a020410580d30022070c2a980871a75001e003818f001200ec009800c8013004c00580050442000c101809d016a00bc1134007800a029c01d800b0aa60004012801300de005400380110112018c004800f0186005a007c00f05650026000802501f60224004815318ee105c06082508013000401280fb0112154c16884bb00de02b40048057129a047c1eb85130a16398c1f9842f184a170a00bc6d515aa15ca00ac1fb0016005400582d10aa6372c2d580870002009425d8013044201bc0038089002e006400d80690c7208bc0b5806501f23a144c4851e803700042878573098a017200cc06f18360a5c2618572802f0acc317880b0c69005616885531b9616ac000802507a607ec25d822104b605140f881fd011203ec159803301fe18bc11781531af602bc060804707d204b402d86408027002c11080010026009401d845f03f6006c00a8019003a07c400b81fc803b0f4c112820f0b0e148463384f70c71006600a80190021006e000800b00de063c024401981c2005e0008025011e022407d83db0642005c2c8815d0ace319c119401784d6000401280fb014a03f44b48ced01be006a00ac03b0aa60b4400080250e7a186c2bb801101c2018c27285bf01f616046c389690145004e00580050442000403780030bfa080c05e809d005e01bc57a82690045002e069814505be043a002c1450bce000c15f8005005e0602002c4790bce0884151806f0bfa0afc0008b6d0a8e26242ba4003800a05140018001044200a4151801505b2117c23b82a30cde19c45b08b850db62ddc036812f0d0236c45b98103015e025c1ef845701a20ea41d8808b04362c1a002c14508ee088401482a3002a01bc0598005001605f40f6893105ae327c5b684010cde117c1f3822280170a8c23b89310202054400b8c9e800b00a40a2801504420a8c16b866f16c201b40578671170a18ec23b893101fe000c000806f0d02025c00480d1011601fc09d81770042262c04e8137004600c2001c14508ee000411080290546005403780b30006073422f820900b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22077 : (runProg 6 (evenMask 217) (s22077,get4 s22077 0) p22077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h64 h72 h76 h80 h88 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s22077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5381,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1281 93),(R Z6567 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2205,Z3319⟩,⟨⟨(R u76 Z175 76),(R (R Z5584 u60 60) u124 124),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1486 93),(R (R Z6959 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2459 u16 16) u64 64),Z3639⟩,⟨⟨Z531,(R (R Z5787 u60 60) u124 124),Z531,Z531⟩,⟨Z1755,(R (R Z7648 u24 24) u88 88),Z1755,Z1755⟩,(R Z2651 u56 56),(R Z4246 u79 79)⟩,⟨⟨Z980,Z6216,Z980,Z980⟩,Z1936,(R u113 Z2921 113),(R (R Z5217 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5429,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1342,(R Z6636 u108 108),Z1342,Z1342⟩,(R Z2263 u60 60),Z3359⟩,⟨⟨(R Z270 u8 8),(R (R Z5650 u60 60) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z7108 u24 24) u88 88),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2519 113),Z3726⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1813 u103 103),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2734,Z4374⟩,⟨⟨Z1005,(R (R Z6402 u24 24) u88 88),Z1005,Z1005⟩,Z1973,(R Z2996 u124 124),(R (R Z5253 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5470 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1376,(R (R Z6767 u24 24) u88 88),Z1376,Z1376⟩,(R u109 Z2322 109),Z3462⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5701 u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1564 29),(R (R Z7503 u24 24) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2552 113),Z3794⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6004 u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,(R Z7747 u64 64),Z1830,Z1830⟩,Z2778,(R Z4550 u96 96)⟩,⟨⟨(R u29 Z1044 29),(R (R Z6460 u24 24) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u39 Z2032 39),(R Z3050 u124 124),(R (R (R Z5282 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5521 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1424,(R Z6841 u108 108),Z1424,Z1424⟩,(R u109 Z2360 109),Z3542⟩,⟨⟨Z455,(R Z5737 u96 96),Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7571 u24 24) u88 88) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2591 49),Z3878⟩,⟨⟨Z932,Z6080,Z932,Z932⟩,Z1857,(R u120 Z2871 120),(R (R (R Z4698 u60 60) u112 112) u124 124)⟩,⟨⟨(R Z1143 u88 88),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2150,Z3207,(R Z5322 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1293 93),Z6580,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2229,Z3325⟩,⟨⟨(R u76 (R u72 Z184 72) 76),(R Z5599 u96 96),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2493 49),Z3647⟩,⟨⟨(R u76 Z546 76),(R (R Z5804 u60 60) u124 124),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1761,(R (R (R Z7653 u24 24) u88 88) u108 108),Z1761,Z1761⟩,(R u120 Z2660 120),Z4276⟩,⟨⟨Z985,Z6244,Z985,Z985⟩,Z1946,Z2965,(R Z5226 u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5437,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1353,(R (R Z6651 u64 64) u108 108),Z1353,Z1353⟩,(R (R Z2268 u12 12) u60 60),Z3417⟩,⟨⟨(R u72 Z286 72),(R (R Z5658 u96 96) u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1507 29),(R (R Z7203 u24 24) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2524 49),Z3733⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R Z5866 u60 60) u112 112) u124 124),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1818,(R (R (R Z7686 u24 24) u64 64) u88 88),Z1818,Z1818⟩,(R u120 Z2762 120),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨Z1019,Z6416,Z1019,Z1019⟩,(R u39 Z1981 39),Z3018,(R (R Z5259 u79 79) u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5476 u112 112),Z88,Z88⟩,⟨Z1396,(R (R Z6819 u24 24) u88 88),Z1396,Z1396⟩,(R u109 Z2326 109),Z3467⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5712 u96 96) u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1568 29),(R (R Z7507 u24 24) u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2556 113),Z3810⟩,⟨⟨Z906,Z6020,Z906,Z906⟩,⟨Z1834,(R Z7767 u64 64),Z1834,Z1834⟩,(R u39 Z2807 39),(R (R Z4580 u60 60) u124 124)⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u72 Z2069 72),(R u109 (R u93 Z3141 93) 109),(R (R (R Z5295 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5535 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u76 Z1447 76),(R Z6849 u108 108),(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u45 (R u39 Z2384 39) 45),Z3589⟩,⟨⟨(R u14 Z476 14),(R (R Z5745 u96 96) u112 112),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7633 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2605 113),Z3882⟩,⟨⟨Z941,(R (R Z6122 u24 24) u88 88),Z941,Z941⟩,(R Z1866 u108 108),(R u120 Z2878 120),(R (R Z4723 u60 60) u124 124)⟩,⟨⟨Z1148,Z6512,Z1148,Z1148⟩,Z2179,(R Z3234 u64 64),(R (R Z5337 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5405 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1317,(R Z6599 u64 64),Z1317,Z1317⟩,(R Z2238 u108 108),Z3333⟩,⟨⟨(R u1 Z195 1),(R Z5607 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1494 93),(R (R Z7083 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2507 113),Z3675⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5814 u60 60) u124 124),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u39 Z1770 39),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2670,(R (R Z4302 u60 60) u124 124)⟩,⟨⟨Z991,Z6256,Z991,Z991⟩,Z1961,Z2982,(R Z5233 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5449 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1357,Z6664,Z1357,Z1357⟩,(R u109 Z2314 109),Z3430⟩,⟨⟨(R u39 Z315 39),(R Z5675 u112 112),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1531 93),Z7310,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2528 49),Z3756⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5964,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1822,(R Z7704 u64 64),Z1822,Z1822⟩,Z2769,Z4492⟩,⟨⟨Z1030,Z6432,Z1030,Z1030⟩,(R u39 Z1990 39),Z3042,(R (R (R (R Z5265 u60 60) u79 79) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5491 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1408,(R (R Z6823 u24 24) u88 88),Z1408,Z1408⟩,(R u45 Z2332 45),Z3495⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5719 u96 96),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1594 93),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2576 49),Z3843⟩,⟨⟨Z922,Z6036,Z922,Z922⟩,⟨Z1838,(R Z7776 u108 108),Z1838,Z1838⟩,(R u120 Z2820 120),Z4615⟩,⟨⟨Z1114,(R (R Z6476 u24 24) u88 88),Z1114,Z1114⟩,Z2107,Z3158,(R Z5302 u79 79)⟩⟩,⟨⟨⟨Z141,Z5542,Z141,Z141⟩,⟨(R u29 Z1472 29),Z6857,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 Z2394 45),Z3615⟩,⟨⟨(R u76 Z488 76),(R Z5752 u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1723,(R (R Z7637 u24 24) u88 88),Z1723,Z1723⟩,(R u113 Z2615 113),Z3911⟩,⟨⟨Z960,Z6184,Z960,Z960⟩,(R Z1870 u108 108),(R u120 (R Z2888 u88 88) 120),(R (R Z5203 u79 79) u112 112)⟩,⟨⟨Z1193,Z6536,Z1193,Z1193⟩,(R Z2185 u108 108),Z3258,(R Z5358 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5415 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1328,Z6612,Z1328,Z1328⟩,Z2243,Z3351⟩,⟨⟨(R u14 Z255 14),Z5624,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1498 93),(R Z7088 u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2511 113),Z3706⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1800,(R (R (R Z7666 u24 24) u64 64) u88 88),Z1800,Z1800⟩,(R u113 Z2708 113),Z4318⟩,⟨⟨Z998,Z6284,Z998,Z998⟩,Z1968,Z2992,(R (R (R Z5244 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5459 u96 96) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1363,Z6692,Z1363,Z1363⟩,(R u109 Z2318 109),Z3455⟩,⟨⟨(R u72 Z329 72),(R Z5693 u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1554 29),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2532 49),Z3763⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5988,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1826,(R Z7734 u108 108),Z1826,Z1826⟩,(R u120 Z2774 120),(R Z4529 u96 96)⟩,⟨⟨(R Z1038 u88 88),(R (R Z6452 u24 24) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u39 Z2001 39),(R Z3046 u124 124),(R (R (R Z5274 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5502 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1412,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1412,Z1412⟩,(R u45 (R u14 Z2336 14) 45),Z3505⟩,⟨⟨(R u1 Z415 1),(R Z5724 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7567 u24 24) u88 88),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2587 49),Z3873⟩,⟨⟨Z926,(R (R Z6056 u24 24) u88 88),Z926,Z926⟩,⟨Z1850,(R (R Z7802 u64 64) u108 108),Z1850,Z1850⟩,(R Z2839 u103 103),(R (R Z4683 u60 60) u124 124)⟩,⟨⟨Z1127,(R (R Z6484 u24 24) u88 88),Z1127,Z1127⟩,(R u109 Z2122 109),Z3195,(R (R (R Z5310 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5567 u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1477 29),(R Z6873 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2398 45),Z3620⟩,⟨⟨(R u76 Z500 76),(R (R Z5771 u60 60) u124 124),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1736,(R (R Z7644 u24 24) u88 88),Z1736,Z1736⟩,Z2628,(R (R Z4210 u79 79) u96 96)⟩,⟨⟨Z970,Z6196,Z970,Z970⟩,(R u109 Z1906 109),(R u120 (R Z2892 u88 88) 120),(R (R Z5211 u79 79) u96 96)⟩,⟨⟨(R Z1198 u88 88),Z6548,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2189,Z3263,Z5375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5383,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1286 93),(R Z6568 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2209,Z3320⟩,⟨⟨(R u76 (R u72 Z178 72) 76),(R (R Z5585 u60 60) u124 124),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u93 Z1487 93),(R (R Z6972 u24 24) u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2460 u16 16) u64 64),Z3641⟩,⟨⟨(R Z536 u12 12),(R Z5797 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1756,(R (R Z7650 u24 24) u88 88),Z1756,Z1756⟩,(R Z2652 u60 60),(R Z4250 u79 79)⟩,⟨⟨Z982,Z6220,Z982,Z982⟩,Z1937,(R u113 Z2933 113),(R (R (R Z5219 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5432 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1344,(R Z6640 u108 108),Z1344,Z1344⟩,(R (R Z2265 u12 12) u60 60),Z3372⟩,⟨⟨(R u72 Z276 72),(R (R Z5651 u60 60) u124 124),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1504 29),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2521 113),Z3729⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5856 u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1814 u103 103),(R (R (R Z7677 u24 24) u64 64) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2743,(R Z4378 u96 96)⟩,⟨⟨Z1009,(R (R Z6404 u24 24) u88 88),Z1009,Z1009⟩,Z1974,Z2997,(R (R (R Z5255 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5471,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1380,(R (R Z6794 u24 24) u88 88),Z1380,Z1380⟩,(R u109 Z2323 109),Z3463⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5705 u60 60) u124 124),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1565 29),(R (R Z7504 u24 24) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2553 113),Z3797⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6008,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,(R Z7748 u108 108),Z1831,Z1831⟩,Z2780,Z4556⟩,⟨⟨(R u93 Z1070 93),(R (R Z6462 u24 24) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u39 Z2035 39),Z3051,(R Z5283 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5527 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1437 u12 12) u60 60),Z6842,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R u109 Z2361 109),Z3564⟩,⟨⟨Z459,(R (R Z5738 u96 96) u112 112),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7572 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2602 113),Z3879⟩,⟨⟨Z933,Z6092,Z933,Z933⟩,Z1860,(R u120 Z2872 120),(R (R (R Z4699 u60 60) u112 112) u124 124)⟩,⟨⟨(R Z1144 u88 88),Z6496,(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2151,Z3208,(R (R Z5324 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5397,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,Z6588,Z1307,Z1307⟩,Z2232,Z3327⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R (R Z5603 u96 96) u112 112),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u93 Z1491 93),(R (R Z6980 u24 24) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2497 49),Z3649⟩,⟨⟨(R u76 Z547 76),(R (R (R Z5808 u60 60) u112 112) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1762,(R (R Z7654 u24 24) u88 88),Z1762,Z1762⟩,(R u120 Z2661 120),Z4288⟩,⟨⟨Z986,(R (R Z6246 u24 24) u88 88),Z986,Z986⟩,Z1948,(R Z2970 u60 60),(R Z5228 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5440 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1354,(R (R Z6652 u64 64) u108 108),Z1354,Z1354⟩,(R u45 Z2297 45),Z3422⟩,⟨⟨(R u72 Z289 72),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z7204,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u49 Z2525 49),Z3735⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R (R Z5867 u60 60) u112 112) u124 124),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1819,(R (R (R Z7687 u24 24) u64 64) u88 88),Z1819,Z1819⟩,(R u120 Z2763 120),Z4463⟩,⟨⟨Z1023,Z6420,Z1023,Z1023⟩,(R u39 Z1983 39),Z3037,(R (R Z5261 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5478 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1404,(R (R Z6820 u24 24) u88 88),Z1404,Z1404⟩,(R u109 Z2328 109),Z3488⟩,⟨⟨(R u72 Z392 72),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1569 29),(R (R Z7508 u24 24) u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2557 113),Z3811⟩,⟨⟨Z907,Z6024,Z907,Z907⟩,⟨Z1835,(R Z7769 u108 108),Z1835,Z1835⟩,(R u120 Z2815 120),Z4583⟩,⟨⟨(R u93 Z1083 93),(R (R Z6470 u24 24) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u120 (R u72 Z2072 72) 120),(R u109 (R u93 Z3147 93) 109),(R Z5296 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5537 u96 96) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z1453 76),Z6850,(R u76 Z1453 76),(R u76 Z1453 76)⟩,(R u45 Z2385 45),Z3591⟩,⟨⟨(R u14 Z477 14),(R (R Z5746 u96 96) u112 112),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7634 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2612 113),Z3884⟩,⟨⟨Z953,(R (R Z6124 u24 24) u88 88),Z953,Z953⟩,Z1867,(R u120 Z2880 120),(R (R Z4727 u60 60) u124 124)⟩,⟨⟨Z1167,Z6516,Z1167,Z1167⟩,Z2182,(R Z3235 u64 64),Z5342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5409 u60 60) u112 112) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1321,(R Z6600 u64 64),Z1321,Z1321⟩,(R Z2239 u108 108),Z3335⟩,⟨⟨(R u65 Z221 65),(R (R Z5614 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1495 93),Z7084,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2508 113),Z3680⟩,⟨⟨(R u76 Z593 76),(R (R Z5815 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u39 Z1772 39),(R (R (R Z7660 u24 24) u88 88) u108 108),(R u39 Z1772 39),(R u39 Z1772 39)⟩,(R u120 Z2673 120),Z4306⟩,⟨⟨Z992,Z6260,Z992,Z992⟩,Z1962,Z2989,(R Z5234 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5451 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1358,Z6668,Z1358,Z1358⟩,(R u109 Z2315 109),Z3451⟩,⟨⟨Z317,(R (R Z5677 u60 60) u124 124),Z317,Z317⟩,⟨(R u93 Z1533 93),(R (R Z7333 u24 24) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2529 49),Z3758⟩,⟨⟨Z830,Z5980,Z830,Z830⟩,⟨Z1823,(R (R Z7717 u64 64) u108 108),Z1823,Z1823⟩,(R u120 Z2771 120),(R (R Z4504 u60 60) u124 124)⟩,⟨⟨Z1031,Z6436,Z1031,Z1031⟩,(R u39 Z1993 39),Z3043,(R (R Z5267 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5494 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1409,(R (R Z6824 u24 24) u88 88),Z1409,Z1409⟩,(R u45 (R u14 Z2333 14) 45),Z3496⟩,⟨⟨Z406,(R (R Z5720 u96 96) u112 112),Z406,Z406⟩,⟨(R (R Z1627 u16 16) u24 24),Z7512,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2577 49),Z3861⟩,⟨⟨Z923,Z6046,Z923,Z923⟩,⟨Z1845,(R (R Z7781 u64 64) u108 108),Z1845,Z1845⟩,(R u120 Z2822 120),(R (R Z4662 u60 60) u124 124)⟩,⟨⟨(R Z1117 u24 24),(R (R Z6478 u24 24) u88 88),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2110 109),(R Z3181 u64 64),(R (R (R (R Z5304 u60 60) u79 79) u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z5548 u60 60) u124 124),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u29 Z1473 29),(R Z6862 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2395 45),Z3617⟩,⟨⟨(R u76 Z489 76),Z5754,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1733,(R (R Z7639 u24 24) u88 88),Z1733,Z1733⟩,(R u113 Z2616 113),(R Z4194 u79 79)⟩,⟨⟨Z967,(R (R Z6186 u24 24) u88 88),Z967,Z967⟩,(R u45 (R u39 Z1873 39) 45),(R u120 (R Z2889 u88 88) 120),(R (R (R Z5205 u60 60) u79 79) u124 124)⟩,⟨⟨(R Z1195 u88 88),Z6540,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2186 u108 108),Z3259,(R (R Z5360 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5416 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1329,Z6620,Z1329,Z1329⟩,Z2244,Z3352⟩,⟨⟨(R u14 Z256 14),(R (R Z5635 u60 60) u124 124),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1499 93),Z7089,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2512 113),Z3719⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5846 u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1801,(R (R (R Z7667 u24 24) u88 88) u108 108),Z1801,Z1801⟩,(R u113 Z2713 113),Z4334⟩,⟨⟨Z999,Z6288,Z999,Z999⟩,Z1969,(R Z2993 u124 124),(R Z5245 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1368,Z6696,Z1368,Z1368⟩,(R u109 Z2319 109),Z3456⟩,⟨⟨(R u72 Z332 72),(R (R Z5695 u60 60) u124 124),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1555 29),(R (R Z7489 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2549 113),Z3764⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5992,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1827,(R Z7740 u64 64),Z1827,Z1827⟩,(R u120 Z2775 120),(R (R (R Z4542 u60 60) u96 96) u124 124)⟩,⟨⟨(R Z1040 u88 88),(R (R Z6454 u24 24) u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u39 Z2003 39),(R Z3047 u124 124),(R Z5275 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5506 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1413,(R Z6838 u64 64),Z1413,Z1413⟩,(R u45 Z2337 45),Z3506⟩,⟨⟨(R u1 Z421 1),(R (R Z5733 u96 96) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7568 u24 24) u88 88),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2588 49),Z3874⟩,⟨⟨Z927,Z6060,Z927,Z927⟩,⟨Z1851,(R (R Z7831 u64 64) u108 108),Z1851,Z1851⟩,(R u120 Z2867 120),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨Z1128,(R (R Z6486 u24 24) u88 88),Z1128,Z1128⟩,(R u109 Z2128 109),Z3197,(R (R (R Z5311 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z5569 u60 60) u124 124),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6882 u64 64),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u109 Z2420 109),Z3632⟩,⟨⟨(R u76 Z501 76),(R (R Z5776 u60 60) u124 124),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1749,(R (R (R Z7645 u24 24) u88 88) u108 108),Z1749,Z1749⟩,Z2644,(R (R Z4211 u79 79) u96 96)⟩,⟨⟨Z971,Z6204,Z971,Z971⟩,(R Z1920 u103 103),(R u49 Z2895 49),(R Z5213 u79 79)⟩,⟨⟨(R Z1199 u88 88),Z6556,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2197,(R u120 Z3292 120),Z5376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5385 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1287 93),Z6572,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2211,Z3323⟩,⟨⟨(R u72 Z179 72),(R Z5593 u112 112),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1488 93),(R (R Z6973 u24 24) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2461 u16 16) u64 64),Z3642⟩,⟨⟨(R u76 Z541 76),(R (R Z5799 u60 60) u124 124),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1759,(R (R (R Z7651 u24 24) u64 64) u88 88),Z1759,Z1759⟩,(R (R Z2653 u56 56) u60 60),Z4254⟩,⟨⟨Z983,Z6224,Z983,Z983⟩,Z1940,Z2942,(R Z5220 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5433,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1347,(R Z6644 u108 108),Z1347,Z1347⟩,(R (R Z2266 u12 12) u60 60),Z3412⟩,⟨⟨(R u72 Z277 72),(R Z5654 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1505 29),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2522,Z3730⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5860 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1815,(R (R Z7680 u24 24) u88 88),Z1815,Z1815⟩,Z2754,(R Z4401 u112 112)⟩,⟨⟨Z1017,Z6408,Z1017,Z1017⟩,Z1975,(R Z2998 u124 124),(R Z5257 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5472,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1394,(R (R Z6806 u24 24) u88 88),Z1394,Z1394⟩,(R u109 Z2324 109),Z3464⟩,⟨⟨(R u72 Z386 72),(R (R Z5706 u60 60) u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1566 29),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2554 113),Z3799⟩,⟨⟨Z883,Z6012,Z883,Z883⟩,⟨Z1832,(R (R Z7753 u64 64) u108 108),Z1832,Z1832⟩,Z2785,Z4568⟩,⟨⟨(R u93 Z1076 93),(R (R Z6464 u24 24) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2041,(R u45 (R u29 Z3115 29) 45),(R Z5284 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5529 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1441,(R Z6847 u64 64),Z1441,Z1441⟩,(R u109 Z2363 109),Z3566⟩,⟨⟨(R u14 Z465 14),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7573 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2603 113),Z3880⟩,⟨⟨Z934,Z6096,Z934,Z934⟩,Z1863,(R u120 Z2874 120),(R Z4702 u112 112)⟩,⟨⟨(R Z1145 u88 88),Z6500,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2152,Z3209,Z5330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5398 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1310,Z6592,Z1310,Z1310⟩,(R Z2236 u108 108),Z3328⟩,⟨⟨(R u72 Z186 72),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1492 93),Z7039,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2505 49),Z3651⟩,⟨⟨(R u76 Z548 76),(R Z5809 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1763,(R (R Z7655 u24 24) u88 88),Z1763,Z1763⟩,(R u120 Z2666 120),Z4292⟩,⟨⟨Z988,(R (R Z6248 u24 24) u88 88),Z988,Z988⟩,Z1951,Z2978,(R (R Z5230 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5441,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1355,Z6656,Z1355,Z1355⟩,(R u45 (R Z2312 u13 13) 45),Z3424⟩,⟨⟨(R Z298 u78 78),(R Z5662 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1509 29),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2526 49),Z3739⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5868 u112 112),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1820,Z7691,Z1820,Z1820⟩,(R u120 Z2764 120),(R Z4469 u96 96)⟩,⟨⟨Z1024,(R Z6424 u108 108),Z1024,Z1024⟩,(R u39 Z1984 39),Z3038,(R (R Z5262 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5480,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1406,(R (R Z6821 u24 24) u88 88),Z1406,Z1406⟩,(R u45 Z2330 45),Z3489⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5716 u96 96),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1590 93),(R (R Z7509 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2558 113),Z3823⟩,⟨⟨Z920,(R Z6027 u64 64),Z920,Z920⟩,⟨Z1836,Z7770,Z1836,Z1836⟩,(R u120 Z2817 120),(R (R Z4611 u60 60) u124 124)⟩,⟨⟨Z1095,(R (R Z6472 u24 24) u88 88),Z1095,Z1095⟩,(R u120 (R u72 Z2075 72) 120),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5300 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z6855 u64 64),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u45 Z2386 45),Z3613⟩,⟨⟨(R u14 Z478 14),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7635 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2613 113),Z3885⟩,⟨⟨Z954,Z6148,Z954,Z954⟩,(R Z1868 u108 108),(R u120 Z2883 120),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨(R Z1169 u24 24),Z6520,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z2183 u108 108),Z3237,Z5345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5410 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1323,(R Z6604 u108 108),Z1323,Z1323⟩,(R Z2240 u108 108),Z3337⟩,⟨⟨Z244,(R Z5620 u112 112),Z244,Z244⟩,⟨(R u93 Z1496 93),Z7085,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2509 113),Z3684⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5838 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1789,(R (R Z7662 u24 24) u88 88),Z1789,Z1789⟩,(R Z2678 u124 124),Z4314⟩,⟨⟨Z993,(R Z6268 u108 108),Z993,Z993⟩,Z1963,Z2990,(R (R Z5236 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5457 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1359,(R Z6671 u64 64),Z1359,Z1359⟩,(R u109 Z2316 109),Z3452⟩,⟨⟨(R u39 Z318 39),(R Z5688 u112 112),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1535 93),(R (R Z7335 u24 24) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2530 49),Z3759⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5982 u24 24) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,(R Z7731 u64 64),Z1824,Z1824⟩,(R u120 Z2772 120),(R Z4519 u96 96)⟩,⟨⟨(R Z1036 u88 88),Z6444,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u39 Z1996 39),Z3044,(R Z5268 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5496 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1410,(R (R Z6825 u24 24) u88 88),Z1410,Z1410⟩,(R u45 Z2334 45),Z3498⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7515 u108 108),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2578 49),Z3866⟩,⟨⟨Z924,Z6052,Z924,Z924⟩,⟨Z1847,(R Z7786 u64 64),Z1847,Z1847⟩,Z2828,(R (R Z4663 u60 60) u124 124)⟩,⟨⟨(R Z1119 u24 24),(R (R Z6480 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2115 109),(R Z3182 u64 64),(R (R Z5305 u79 79) u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z5554 u112 112),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1474 29),(R Z6863 u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3618⟩,⟨⟨Z495,(R (R Z5758 u60 60) u124 124),Z495,Z495⟩,⟨Z1734,(R (R (R Z7642 u24 24) u64 64) u88 88),Z1734,Z1734⟩,(R u113 Z2617 113),(R Z4198 u79 79)⟩,⟨⟨Z968,(R (R Z6188 u24 24) u88 88),Z968,Z968⟩,(R u45 (R u39 Z1885 39) 45),(R u120 (R Z2890 u88 88) 120),(R Z5208 u79 79)⟩,⟨⟨(R Z1196 u88 88),(R Z6542 u108 108),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2187,Z3260,(R (R Z5368 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5419,Z35,Z35⟩,⟨Z1330,(R Z6628 u64 64),Z1330,Z1330⟩,Z2247,Z3355⟩,⟨⟨(R u14 Z264 14),(R (R Z5640 u60 60) u124 124),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 Z1501 29),Z7091,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2514 113),Z3722⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5850 u60 60) u124 124),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1811,(R (R (R Z7668 u24 24) u88 88) u108 108),Z1811,Z1811⟩,(R u113 Z2719 113),Z4336⟩,⟨⟨Z1003,(R (R Z6354 u24 24) u88 88),Z1003,Z1003⟩,Z1971,(R Z2994 u124 124),(R Z5246 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5462 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1369,(R (R Z6719 u24 24) u88 88),Z1369,Z1369⟩,(R u109 Z2320 109),Z3458⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z5699 u60 60) u112 112) u124 124),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1556 29),(R (R Z7501 u24 24) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2550 113),Z3773⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5996,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,(R Z7741 u108 108),Z1828,Z1828⟩,(R u120 Z2776 120),(R (R (R Z4543 u60 60) u96 96) u124 124)⟩,⟨⟨(R Z1041 u88 88),(R (R Z6456 u24 24) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2030,(R Z3048 u124 124),(R Z5278 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5507 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1414,Z6839,Z1414,Z1414⟩,(R u45 (R u14 Z2338 14) 45),Z3531⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7569 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2589 49),Z3875⟩,⟨⟨Z930,(R Z6074 u108 108),Z930,Z930⟩,Z1854,(R u120 Z2868 120),Z4687⟩,⟨⟨Z1140,(R (R Z6488 u24 24) u88 88),Z1140,Z1140⟩,Z2136,Z3205,Z5317⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z5574 u60 60) u124 124),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z6920 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2446,Z3633⟩,⟨⟨Z505,(R (R (R Z5780 u60 60) u112 112) u124 124),Z505,Z505⟩,⟨Z1751,(R (R Z7646 u24 24) u88 88),Z1751,Z1751⟩,(R (R Z2649 u56 56) u60 60),(R (R (R Z4242 u60 60) u79 79) u124 124)⟩,⟨⟨Z972,(R Z6208 u108 108),Z972,Z972⟩,Z1924,(R u49 Z2902 49),(R Z5215 u79 79)⟩,⟨⟨Z1254,Z6560,Z1254,Z1254⟩,Z2198,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z5379 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5387 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1292 93),(R Z6576 u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2212,Z3324⟩,⟨⟨(R u76 Z181 76),(R (R Z5595 u60 60) u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1489 93),(R (R Z6974 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2490 49),Z3644⟩,⟨⟨(R u76 Z542 76),(R Z5802 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1760,(R (R Z7652 u24 24) u88 88),Z1760,Z1760⟩,(R (R Z2654 u56 56) u60 60),Z4274⟩,⟨⟨Z984,Z6228,Z984,Z984⟩,Z1943,Z2946,(R Z5225 u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5434,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1348,(R Z6648 u108 108),Z1348,Z1348⟩,(R (R Z2267 u12 12) u60 60),Z3413⟩,⟨⟨(R u72 Z285 72),(R Z5656 u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z7174,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u49 Z2523 49),Z3732⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5861 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1817 u103 103),(R (R (R Z7684 u24 24) u64 64) u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2757 u56 56),(R (R Z4409 u60 60) u124 124)⟩,⟨⟨Z1018,Z6412,Z1018,Z1018⟩,Z1976,Z2999,(R (R Z5258 u79 79) u96 96)⟩⟩,⟨⟨⟨Z87,Z5474,Z87,Z87⟩,⟨Z1395,(R (R Z6818 u24 24) u88 88),Z1395,Z1395⟩,(R u109 Z2325 109),Z3465⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5708 u96 96),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1567 29),(R (R Z7506 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2555 113),Z3800⟩,⟨⟨Z894,Z6016,Z894,Z894⟩,⟨Z1833,(R Z7758 u64 64),Z1833,Z1833⟩,Z2787,(R (R Z4579 u60 60) u124 124)⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u120 Z2068 120),(R u45 (R u29 Z3121 29) 45),(R (R Z5293 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5532 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u76 Z1442 76),Z6848,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u45 Z2383 45),Z3585⟩,⟨⟨(R u14 Z466 14),(R (R (R (R Z5744 u60 60) u96 96) u112 112) u124 124),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2604 113),Z3881⟩,⟨⟨Z936,Z6118,Z936,Z936⟩,(R Z1865 u108 108),(R u120 Z2877 120),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R Z1147 u88 88),(R Z6508 u108 108),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2156,Z3211,(R Z5335 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5400 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1316,Z6596,Z1316,Z1316⟩,(R Z2237 u108 108),Z3331⟩,⟨⟨(R u76 Z187 76),(R Z5606 u96 96),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1493 93),Z7054,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2506 113),Z3672⟩,⟨⟨(R Z564 u79 79),(R Z5810 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1765,(R (R Z7656 u24 24) u88 88),Z1765,Z1765⟩,(R u120 Z2667 120),(R Z4293 u112 112)⟩,⟨⟨Z989,Z6252,Z989,Z989⟩,Z1957,Z2979,(R (R (R Z5232 u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5443 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1356,Z6660,Z1356,Z1356⟩,(R u109 Z2313 109),Z3427⟩,⟨⟨Z300,(R (R Z5669 u60 60) u124 124),Z300,Z300⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z7308 u24 24) u88 88),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u49 Z2527 49),Z3741⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5872 u60 60) u124 124),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1821,(R Z7696 u64 64),Z1821,Z1821⟩,Z2768,(R Z4470 u96 96)⟩,⟨⟨Z1029,Z6428,Z1029,Z1029⟩,(R u39 Z1987 39),Z3041,(R (R (R Z5263 u79 79) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,(R (R (R Z6822 u24 24) u88 88) u108 108),Z1407,Z1407⟩,(R u45 Z2331 45),Z3493⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5718 u96 96),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1592 93),(R (R Z7510 u24 24) u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2575,Z3830⟩,⟨⟨Z921,(R Z6028 u64 64),Z921,Z921⟩,⟨Z1837,(R Z7775 u64 64),Z1837,Z1837⟩,(R u120 Z2818 120),Z4613⟩,⟨⟨Z1105,(R (R Z6474 u24 24) u88 88),Z1105,Z1105⟩,(R u45 Z2084 45),(R u109 (R u93 Z3151 93) 109),(R Z5301 u79 79)⟩⟩,⟨⟨⟨Z139,(R Z5541 u96 96),Z139,Z139⟩,⟨(R u29 Z1468 29),(R Z6856 u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3614⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5751 u60 60) u96 96) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1712,(R (R (R Z7636 u24 24) u88 88) u108 108),Z1712,Z1712⟩,(R u113 Z2614 113),Z3886⟩,⟨⟨Z959,Z6172,Z959,Z959⟩,(R Z1869 u108 108),(R u120 Z2887 120),(R Z5201 u79 79)⟩,⟨⟨(R Z1172 u24 24),Z6528,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z2184 u108 108),Z3242,Z5353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5411 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1327,Z6608,Z1327,Z1327⟩,Z2241,Z3339⟩,⟨⟨Z247,(R (R Z5622 u60 60) u124 124),Z247,Z247⟩,⟨(R u93 Z1497 93),Z7086,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2510 113),Z3703⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5840 u60 60) u124 124),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1799,(R (R Z7665 u24 24) u88 88),Z1799,Z1799⟩,(R u49 Z2682 49),Z4316⟩,⟨⟨Z997,Z6272,Z997,Z997⟩,Z1966,Z2991,(R (R Z5242 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5458 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1360,Z6680,Z1360,Z1360⟩,(R u109 Z2317 109),Z3454⟩,⟨⟨(R u39 Z320 39),(R (R Z5690 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z7338 u24 24) u88 88),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u49 Z2531 49),Z3762⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5984 u24 24) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,Z7733,Z1825,Z1825⟩,(R u120 Z2773 120),(R Z4527 u96 96)⟩,⟨⟨(R Z1037 u88 88),(R (R Z6450 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u39 Z1999 39),Z3045,(R Z5270 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1411,(R (R Z6827 u24 24) u88 88),Z1411,Z1411⟩,(R u45 Z2335 45),Z3500⟩,⟨⟨(R u1 Z414 1),(R Z5723 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7516,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2579 49),Z3868⟩,⟨⟨Z925,(R (R Z6054 u24 24) u88 88),Z925,Z925⟩,⟨Z1848,(R Z7797 u108 108),Z1848,Z1848⟩,Z2831,(R (R Z4681 u60 60) u124 124)⟩,⟨⟨Z1120,(R (R Z6482 u24 24) u88 88),Z1120,Z1120⟩,(R u109 Z2116 109),Z3183,(R (R Z5306 u79 79) u112 112)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5556 u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1476 29),(R (R Z6868 u64 64) u108 108),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3619⟩,⟨⟨(R u76 Z499 76),Z5760,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1735,(R (R Z7643 u24 24) u88 88),Z1735,Z1735⟩,Z2626,(R Z4206 u79 79)⟩,⟨⟨Z969,Z6192,Z969,Z969⟩,(R u109 Z1905 109),(R u120 (R Z2891 u88 88) 120),(R Z5209 u79 79)⟩,⟨⟨(R Z1197 u88 88),(R Z6544 u108 108),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R Z2188 u108 108),Z3261,Z5373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5428 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1335,(R Z6632 u108 108),Z1335,Z1335⟩,Z2253,Z3357⟩,⟨⟨(R u14 Z267 14),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1502 29),Z7093,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2515 113),Z3725⟩,⟨⟨(R u76 Z605 76),(R (R Z5851 u60 60) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1812 u103 103),(R (R (R Z7669 u24 24) u88 88) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2731,(R (R Z4357 u60 60) u124 124)⟩,⟨⟨Z1004,(R (R Z6356 u24 24) u88 88),Z1004,Z1004⟩,Z1972,(R Z2995 u124 124),(R Z5251 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5463 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1370,(R (R Z6736 u24 24) u88 88),Z1370,Z1370⟩,(R u109 Z2321 109),Z3460⟩,⟨⟨(R u72 Z380 72),(R Z5700 u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1557 29),(R (R Z7502 u24 24) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2551 113),Z3793⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6000,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1829,Z7742,Z1829,Z1829⟩,Z2777,(R Z4547 u96 96)⟩,⟨⟨Z1042,(R (R Z6458 u24 24) u88 88),Z1042,Z1042⟩,(R u39 Z2031 39),(R Z3049 u124 124),(R (R Z5280 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5518 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1418,Z6840,Z1418,Z1418⟩,(R u45 (R u14 Z2339 14) 45),Z3540⟩,⟨⟨(R u65 Z447 65),(R Z5736 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7570 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2590 49),Z3876⟩,⟨⟨Z931,(R Z6076 u108 108),Z931,Z931⟩,Z1856,(R u120 Z2869 120),(R (R (R Z4697 u60 60) u112 112) u124 124)⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z6490 u24 24) u64 64) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2146,Z3206,Z5318⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R (R (R Z5578 u60 60) u112 112) u124 124),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u93 Z1485 93),(R (R Z6947 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2458 u16 16) u64 64),Z3637⟩,⟨⟨Z512,(R (R Z5786 u60 60) u124 124),Z512,Z512⟩,⟨Z1753,(R (R Z7647 u24 24) u88 88),Z1753,Z1753⟩,(R (R Z2650 u56 56) u60 60),(R (R (R Z4243 u60 60) u79 79) u124 124)⟩,⟨⟨Z979,Z6212,Z979,Z979⟩,Z1934,(R u49 Z2907 49),(R Z5216 u79 79)⟩,⟨⟨(R u29 Z1255 29),Z6564,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2199,Z3317,Z5380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22077 ok22077)
