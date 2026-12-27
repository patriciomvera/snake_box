import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s35614 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506477) (lf 8781442902787499622436) (lf 57349)) (node (lf 90671650296583557193433100) (lf 109956397858883) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 7822338317239982850094) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579047833768) (lf 1130533257969762312) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 73733) (lf 3342697) (lf 118760544075846) (lf 73733)) (node (lf 132503030849709) (lf 138546787385411) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 1144013269855109172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203907735783) (lf 1130511269750145062) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147925125) (lf 1135014319756378152) (lf 12147925125) (lf 12147925125)) (node (lf 8389140541) (lf 900812290893873192) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 1135017065582231616) (lf 8389402717) (lf 8389402717)) (node (lf 134706483601589) (lf 1130538761970434152) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30239724216359) (lf 1135006070465912884) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 1135001672419377196) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 1135019264605683788) (lf 15638241445) (lf 15638241445)) (node (lf 1024123) (lf 96766418878476) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3178821) (lf 96768163708966) (lf 1335435)) (node (lf 1062946280693907596) (lf 112156629106755) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131955422757064) (lf 1080959575597514798) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129722662989) (lf 1130485979371716622) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13624270987) (lf 3195253) (lf 130857453863016) (lf 13624270987)) (node (lf 7852171301) (lf 1144052854756982908) (lf 7852171301) (lf 7852171301)) (node (lf 9076798002144061571222) (lf 139646432968758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1657386792662171752) (lf 1130533260654116912) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5972877321) (lf 94568939520044) (lf 5972877321) (lf 5972877321)) (node (lf 565315) (lf 8855401018067335692328) (lf 565315) (lf 565315)) (node (lf 8523604047) (lf 139646433083456) (lf 8523604047) (lf 8523604047)) (node (lf 9298276040562678857908) (lf 936826796945555464) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1384489) (lf 10939531318) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 954857685445673004) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798663) (lf 1117024657037197390) (lf 7986798663) (lf 7986798663)) (node (lf 2089087) (lf 82472901722126) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 8560181059691454447664) (lf 11074084997)) (node (lf 131403519221931) (lf 136352529055822) (lf 131403519221931) (lf 131403519221931)) (node (lf 1744981) (lf 954862082686713908) (lf 1744981) (lf 1744981)) (node (lf 139104396091621) (lf 882786895388696596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301723147) (lf 3416479) (lf 5301723147) (lf 5301723147)) (node (lf 4362526773) (lf 9297942731852075089960) (lf 4362526773) (lf 4362526773)) (node (lf 66526963769417) (lf 117653516173366) (lf 66526963769417) (lf 66526963769417)) (node (lf 8892402629997261095088) (lf 13153894427) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1564815) (lf 95668451000366) (lf 1564815) (lf 1564815)) (node (lf 117111478853765) (lf 8855220876281263800364) (lf 117111478853765) (lf 117111478853765)) (node (lf 942147) (lf 1135039055815114816) (lf 942147) (lf 942147)) (node (lf 136905775538391) (lf 936845488643506184) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 57727649128457) (lf 109955995164736) (lf 57727649128457) (lf 57727649128457)) (node (lf 7181279307) (lf 7822230230848925761582) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642341) (lf 1080981565830070358) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326211) (lf 130851414065166) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 129754184122416) (lf 2617434119)) (node (lf 3288719405) (lf 1144030862041055299) (lf 3288719405) (lf 3288719405)) (node (lf 121510330671253) (lf 9371864822732938641460) (lf 121510330671253) (lf 121510330671253)) (node (lf 1957999) (lf 882787994900324374) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 107213658439720) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 991273) (lf 1116985074618122280) (lf 991273) (lf 991273)) (node (lf 680011) (lf 136347495694390) (lf 680011) (lf 680011)) (node (lf 68727329415253) (lf 138004548681836) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88255274414894044026257412) (lf 107214463746100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 918828887084285996) (lf 118210990497927) (lf 118210990497927)) (node (lf 1597603) (lf 954875276826361932) (lf 1597603) (lf 1597603)) (node (lf 8121147497) (lf 127552476479496) (lf 8121147497) (lf 8121147497))) (node (node (lf 1044931881915957384) (lf 6442999872) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12249124504285601153036) (lf 1144009971319881774) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136904835915945) (lf 138003205521435) (lf 136904835915945) (lf 136904835915945)) (node (lf 3358995) (lf 90170020102166) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 13959987236) (lf 548875)) (node (lf 90673421238059478307602444) (lf 963880284506996808) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 9371864819434403758126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742795) (lf 16845438984) (lf 7315742795) (lf 7315742795))) (node (node (lf 110512261111941) (lf 3260781) (lf 1062968273274765400) (lf 110512261111941)) (node (lf 131953275027628) (lf 139651063988320) (lf 131953275027628) (lf 131953275027628)) (node (lf 122610110881991) (lf 9298276004821570879540) (lf 122610110881991) (lf 122610110881991)) (node (lf 140203773452463) (lf 1130522264866586662) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087049461892) (lf 1144021519011135528) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 918826688195428392) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 963882476215304256) (lf 14832804045) (lf 14832804045)) (node (lf 136905641205973) (lf 16846258284) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88859811084653856798556166) (lf 4295409699) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532535098123534344) (lf 7896125292435443646508) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16443547845) (lf 9372062994310682837068) (lf 16443547845) (lf 16443547845)) (node (lf 2056435) (lf 13959790604) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 13960003622) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 1135019269370642508) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 900818886352879668) (lf 1728595) (lf 1728595)) (node (lf 68726792429645) (lf 1130512367651176462) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3020005381) (lf 3162487) (lf 135255768875116) (lf 3020005381)) (node (lf 134702322573461) (lf 6641602578033813061672) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 1080973869248479286) (lf 1777753) (lf 1777753)) (node (lf 132507192107241) (lf 16845766704) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 729109) (lf 1135001675037114412) (lf 729109) (lf 729109)) (node (lf 1614019) (lf 1144006672785342504) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 1117009263874179136) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 69827109511223) (lf 6124994647185017716744) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3288670247) (lf 131948912074806) (lf 3288670247) (lf 3288670247)) (node (lf 128107668971721) (lf 9298122878036193493036) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 1144052852273938510) (lf 16577798375) (lf 16577798375)) (node (lf 14093884496544365527102) (lf 8560036925811680657422) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 972891880533196848) (lf 13221601413)) (node (lf 96218744414351) (lf 139648916504654) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 1116991671687970868) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104396091565) (lf 972858889278283796) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105863866925062) (lf 3539325) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 532535) (lf 7379508369780556333096) (lf 532535) (lf 532535)) (node (lf 136903762043093) (lf 138546787237942) (lf 136903762043093) (lf 136903762043093)) (node (lf 1990771) (lf 972886377069330459) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 95668451147822) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 810742495222071340) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 1144052852273938496) (lf 1990885) (lf 1990885)) (node (lf 140204310421719) (lf 9002803816279254106120) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 128104447402149) (lf 112163272884288) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772262603) (lf 9297969756748374245422) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642313) (lf 9298276023513268551766) (lf 66528037642313) (lf 66528037642313)) (node (lf 3482023) (lf 8559964871516177481748) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 7969885260326791331908) (lf 10134560903)) (node (lf 4362477615) (lf 1080981565829988419) (lf 4362477615) (lf 4362477615)) (node (lf 9003002018649834406036) (lf 1080962874132250676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438324303) (lf 1130522263792844822) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 900812289282998307) (lf 12013723795) (lf 12013723795)) (node (lf 516139) (lf 918826688061112360) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 1135039055815114806) (lf 1810635) (lf 1810635)) (node (lf 68727329300565) (lf 1703963) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 99517145063557) (lf 107214463828020) (lf 99517145063557) (lf 99517145063557)) (node (lf 963880284776317062) (lf 1080958476085542956) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852597349) (lf 1144026463994495052) (lf 7852597349) (lf 7852597349)) (node (lf 8121032793) (lf 135249057988616) (lf 8121032793) (lf 8121032793))) (node (node (lf 11745468587) (lf 131954482479168) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 954858784151830574) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388457) (lf 1130484879457419272) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195173) (lf 9076590800270807924758) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 130852890460196) (lf 1204357)) (node (lf 95119232770189) (lf 1117002671837872200) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197523471) (lf 1144009971320078382) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 882782497342185484) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812293645844612) (lf 3285391) (lf 15973613678) (lf 900812293645844612)) (node (lf 3691405331) (lf 1135039060579942512) (lf 3691405331) (lf 3691405331)) (node (lf 135804250415255) (lf 112155286831158) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144046262788374702) (lf 1130537658029604902) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5838921751) (lf 107213926875180) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 954855485617061928) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 1135019264605519936) (lf 1810637) (lf 1810637)) (node (lf 139104664461493) (lf 1130538762775740532) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 127005338443943) (lf 109962102112310) (lf 127005338443943) (lf 127005338443943)) (node (lf 110514274869385) (lf 9371864818334892130348) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 1117009263874179150) (lf 1892455) (lf 1892455)) (node (lf 14020088513050675347516) (lf 129751768203276) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 130853024677926) (lf 4630585349)) (node (lf 61027123585063) (lf 116561319460942) (lf 61027123585063) (lf 61027123585063)) (node (lf 7718232147) (lf 98962489393204) (lf 7718232147) (lf 7718232147)) (node (lf 110016382146554406048989228) (lf 1130533258372415502) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758472331) (lf 3277175) (lf 13758472331) (lf 13758472331)) (node (lf 134152566751380) (lf 7822194198753371848744) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769431) (lf 112155421147190) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507192074417) (lf 972885277557686299) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 221195) (lf 810743601377476654) (lf 221195) (lf 221195)) (node (lf 1613893) (lf 9372062974519473537064) (lf 1613893) (lf 1613893)) (node (lf 193520556818520) (lf 1080981565829988416) (lf 193520556818520) (lf 193520556818520)) (node (lf 69826975162455) (lf 6493992579054663139336) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7046766631) (lf 136352529055798) (lf 7046766631) (lf 7046766631)) (node (lf 8560262142083443769540) (lf 1135001672419639340) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 1080980466318442580) (lf 16040911047) (lf 16040911047)) (node (lf 1148555360443678942) (lf 8707655914397899292686) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 13960085552) (lf 7231862348606289805445)) (node (lf 7010555477762724118670) (lf 116554675683395) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726248130400632852) (lf 9150485879449511854132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 130307497500845) (lf 1130534358286712852) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1006739465) (lf 3473791) (lf 1006739465) (lf 1006739465)) (node (lf 991287) (lf 9150395800859894513704) (lf 991287) (lf 991287)) (node (lf 136354006221012) (lf 1117009263874179126) (lf 136354006221012) (lf 136354006221012)) (node (lf 16443662547) (lf 1130533262130511942) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466531) (lf 1116988376039227438) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 7822230229749414133804) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1135017065582280776) (lf 1990887) (lf 1990887)) (node (lf 1144050661371822294) (lf 8560172030501967134728) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 97318121808009) (lf 13086867520) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 918829986595913774) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 9298276037806919712880) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195149) (lf 107762072190996) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 13960249412) (lf 11208351879)) (node (lf 4362477613) (lf 1117010368419266646) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 8855392017465150701620) (lf 1761367) (lf 1761367)) (node (lf 69826438291503) (lf 1130534358420930582) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 918841537642201128) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 92365419708456) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 1144052852273938486) (lf 2056415) (lf 2056415)) (node (lf 112434676557187077582258228) (lf 1130533263338471512) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 125906229502117) (lf 98961281540148) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 900814488306450476) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 9298113888429124780108) (lf 7315693637) (lf 7315693637)) (node (lf 136905641238745) (lf 6493992581253686394892) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15772016811) (lf 138549404860480) (lf 15772016811) (lf 15772016811)) (node (lf 121510062301381) (lf 1116988373153087534) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803273) (lf 882780298318929928) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326245) (lf 972891878788366358) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 7969786164642314584102) (lf 1204359)) (node (lf 130304007577741) (lf 112163272900684) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920488879339913230) (lf 963865984212058158) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129722712141) (lf 1130531059214909452) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1006739467) (lf 3482023) (lf 129756868477016) (lf 1006739467)) (node (lf 16308920467) (lf 1135043458626453624) (lf 16308920467) (lf 16308920467)) (node (lf 135804653068439) (lf 6442975286) (lf 135804653068439) (lf 135804653068439)) (node (lf 62129856946281) (lf 1130512369932877872) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675913) (lf 918841537910636588) (lf 1543675913) (lf 1543675913)) (node (lf 17114325167) (lf 8855392010868080934952) (lf 17114325167) (lf 17114325167)) (node (lf 6510338127) (lf 6443089984) (lf 6510338127) (lf 6510338127)) (node (lf 9298276040563618513076) (lf 936825697433911304) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1035923583082487970) (lf 112155286855734) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 119310502125705) (lf 1116987273641574444) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 1080981565829988430) (lf 7047274535) (lf 7047274535)) (node (lf 139105000128748) (lf 81373390077966) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 8560172052492199690288) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 13087014990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 1144013269854765108) (lf 14295916691) (lf 14295916691)) (node (lf 132507057873069) (lf 16845488142) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691307031) (lf 7379481348182792060968) (lf 3691307031) (lf 3691307031)) (node (lf 53332287332425) (lf 1080976068271767606) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507057660081) (lf 1130533261996294212) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14765162636) (lf 95668450885678) (lf 14765162636) (lf 14765162636)) (node (lf 97926681115941660810297348) (lf 7527055302971760164908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 131948912312384) (lf 827459) (lf 827459)) (node (lf 113039213253971786519461942) (lf 8560036922513145774088) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 2751766537) (lf 139648916504630) (lf 2751766537) (lf 2751766537)) (node (lf 8560262142083443769480) (lf 810743594062610478) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 9372026969911710318676) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 13959806990) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 9076770958549554233392) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 1117009268907638868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007239381) (lf 7896125296833490157620) (lf 134705007239381) (lf 134705007239381)) (node (lf 8855504637150434525356) (lf 9933119508) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 149534520999944) (lf 131954482479139) (lf 149534520999944) (lf 149534520999944)) (node (lf 434217) (lf 918826688061030440) (lf 434217) (lf 434217)) (node (lf 761939) (lf 1117010363385823286) (lf 761939) (lf 761939)) (node (lf 16309182643) (lf 16845946950) (lf 16309182643) (lf 16309182643))) (node (node (lf 88253503491431971867082756) (lf 1144021519413788718) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 9297969755648862617644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 9150548940839411433544) (lf 1925315) (lf 1925315)) (node (lf 2039929) (lf 972891877848842248) (lf 2039929) (lf 2039929))) (node (node (lf 792726454291169416) (lf 117653516083264) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928551661581) (lf 95663954509870) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 137998641618964) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375377) (lf 127553281785876) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 129755526299716) (lf 13356032135)) (node (lf 62126769446953) (lf 131954482479200) (lf 62126769446953) (lf 62126769446953)) (node (lf 65426781003847) (lf 9371909858729212428340) (lf 65426781003847) (lf 65426781003847)) (node (lf 110621361578709332567834670) (lf 1130494776941264932) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5704687637) (lf 92369916264488) (lf 5704687637) (lf 5704687637)) (node (lf 2056363) (lf 1144006672785080360) (lf 2056363) (lf 2056363)) (node (lf 1126021967398977738) (lf 963880277192015936) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 136905641320661) (lf 14496235547) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8412490009117514285188) (lf 1080962874132160564) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745223) (lf 963864884029161516) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 9298122895628379537484) (lf 6778560549) (lf 6778560549)) (node (lf 1121531563521933528) (lf 7231916387398939181068) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 26941055082509) (lf 139648916504640) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 900815589428756526) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579048063176) (lf 138002669043720) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309863) (lf 130851950936086) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 96768029491236) (lf 286725)) (node (lf 90673421238059478307651620) (lf 954873077803057219) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 7896125293534955274286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052578913616040) (lf 1130534357481406472) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 335881) (lf 3178861) (lf 130855172161606) (lf 335881)) (node (lf 132503030849705) (lf 138551552344160) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748167) (lf 9150666023434607001652) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192058031) (lf 1130512369261789222) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295408773) (lf 1144006672784883747) (lf 14295408773) (lf 14295408773)) (node (lf 4094074925) (lf 9150485872852442087464) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1144024264971190336) (lf 6241820749) (lf 6241820749)) (node (lf 139104933028069) (lf 16846225512) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 56628540203047) (lf 1135014320561684532) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 1144008871808335916) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 1144026463994642508) (lf 16443613413) (lf 16443613413)) (node (lf 1040507) (lf 7969876222341210996748) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3195205) (lf 107763280150566) (lf 1597579)) (node (lf 1062944631225090188) (lf 112163273048140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16107839692) (lf 9150666020136072118318) (lf 16107839692) (lf 16107839692)) (node (lf 68727060930637) (lf 1130494775464869902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 909820592747806859) (lf 3277173) (lf 134155988795496) (lf 909820592747806859)) (node (lf 7852171285) (lf 1144052852273938499) (lf 7852171285) (lf 7852171285)) (node (lf 9076770979996205891734) (lf 109956397858870) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1657386792662171696) (lf 1130534360165761072) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 729111) (lf 107213927219244) (lf 729111) (lf 729111)) (node (lf 581699) (lf 9150548923247225389096) (lf 581699) (lf 581699)) (node (lf 17114587351) (lf 963886874261880896) (lf 17114587351) (lf 17114587351)) (node (lf 2023543) (lf 8559928836122088685576) (lf 2023543) (lf 2023543))) (node (node (lf 26940786663461) (lf 13087014966) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 9371900847131911159852) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 1144046255204073550) (lf 7986798631) (lf 7986798631)) (node (lf 14093884496544902529118) (lf 6493992582353198022670) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 8707755012281399296048) (lf 13221568645)) (node (lf 97318524477583) (lf 138549404860494) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135158341) (lf 963869282075672628) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057823949) (lf 1130511268542185492) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3154239495) (lf 3441021) (lf 3154239495) (lf 3154239495)) (node (lf 450613) (lf 9371729708147047514152) (lf 450613) (lf 450613)) (node (lf 6510288969) (lf 6443089974) (lf 6510288969) (lf 6510288969)) (node (lf 1085498367919390896) (lf 13154345028) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1826959) (lf 107214061289518) (lf 1826959) (lf 1826959)) (node (lf 125908377247941) (lf 9150368781461153497132) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 1144046255204073536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204444672231) (lf 7969786148149640167432) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 7046766601) (lf 109964249595968) (lf 7046766601) (lf 7046766601)) (node (lf 5167996939) (lf 7896017207143898185774) (lf 5167996939) (lf 5167996939)) (node (lf 62129454227529) (lf 1144031961552781398) (lf 62129454227529) (lf 62129454227529)) (node (lf 3350935) (lf 134149948997646) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 130853695766576) (lf 4764917767)) (node (lf 62125695688749) (lf 1144030866671910996) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470204565) (lf 954862082686828596) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826572574799) (lf 1130511268676403222) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10134659219) (lf 92363272028195) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 1134999473396039720) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 138546787385398) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329415221) (lf 138004682899566) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99517413531813) (lf 98960341893155) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007083520135) (lf 94563234922540) (lf 127007083520135) (lf 127007083520135)) (node (lf 8929278100447367282850) (lf 963882476215320652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8121147481) (lf 129751499767816) (lf 8121147481) (lf 8121147481))) (node (node (lf 1044931881915941000) (lf 13087014976) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12249124504285601103884) (lf 900815587818078254) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 128108608430249) (lf 138005084799003) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391763) (lf 6494001593950499291158) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 118758262374436) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 1080973869248479267) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 963865983540903982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 666609712476880908) (lf 16040960235) (lf 16040960235))) (node (node (lf 92368171745412) (lf 3342701) (lf 14497218648) (lf 92368171745412)) (node (lf 131953275027624) (lf 1117024657037197347) (lf 131953275027624) (lf 131953275027624)) (node (lf 122610110881943) (lf 9372062981116543303732) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144046262788374758) (lf 1130531060959739942) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1237015) (lf 783720904101576748) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 7822338313941447966760) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 112156629106752) (lf 16980353237) (lf 16980353237)) (node (lf 136905641205941) (lf 1130537662861443182) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88859811120682653817520134) (lf 10939269174) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 918828888426643500) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 9372081008709192351820) (lf 16443547813) (lf 16443547813)) (node (lf 2056427) (lf 9002983962463372509196) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3162439) (lf 118758396592166) (lf 1089541)) (node (lf 61026184060967) (lf 1144026466477916236) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167571) (lf 918833285130797108) (lf 5839167571) (lf 5839167571)) (node (lf 68726792429613) (lf 138002669092878) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5167751181) (lf 3211639) (lf 135255903092846) (lf 5167751181)) (node (lf 134702322458773) (lf 774711498508697640) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 1117002666804314166) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192107217) (lf 891820483057057819) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 729097) (lf 1135014320024813612) (lf 729097) (lf 729097)) (node (lf 1630403) (lf 9150666016837537234984) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 1135023662652096576) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440148023) (lf 7305586267904576503816) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 26940786663433) (lf 131954482479158) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013001) (lf 9371909854331165917228) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257863) (lf 8855401042256591503444) (lf 15638257863) (lf 15638257863)) (node (lf 115457101795695841518534718) (lf 91268994875406) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 1062963873080770608) (lf 11074183301)) (node (lf 131403384971431) (lf 139651063988302) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 1135006070465888308) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057627309) (lf 1130522263658627092) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222795) (lf 3359103) (lf 11745222795) (lf 11745222795)) (node (lf 8120705079) (lf 810740297138339880) (lf 8120705079) (lf 8120705079)) (node (lf 136903762043081) (lf 139646433083446) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986913395) (lf 1130522267014070342) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351843) (lf 107214061436974) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 7379508371979579588652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 7822338331533634011208) (lf 1876163) (lf 1876163)) (node (lf 140204310323415) (lf 96766150443016) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 97318121824393) (lf 5235015715) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758980235) (lf 9371756733043346669614) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 9372062999808240975958) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 82473304375316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 8560181070686570725444) (lf 11208302727)) (node (lf 62126769446959) (lf 1080981571400237142) (lf 62126769446959) (lf 62126769446959)) (node (lf 9002984002601856041108) (lf 1116991671688085556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438324271) (lf 1044917583901581334) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161207443) (lf 900812289283219496) (lf 14161207443) (lf 14161207443)) (node (lf 516123) (lf 92364211748904) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 1144046255204073526) (lf 2056413) (lf 2056413)) (node (lf 68727329300533) (lf 1704059) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 125906229469349) (lf 900818886352986164) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035937878814244998) (lf 1116987273641377836) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258181) (lf 7896161338824648720460) (lf 7047258181) (lf 7047258181)) (node (lf 136905775554793) (lf 936826797213990924) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11611234443) (lf 136350381572160) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 963865983540789294) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899593) (lf 1130485978969063432) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227941) (lf 96767089967126) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 134151425392676) (lf 1335429)) (node (lf 130303739125925) (lf 1135017070347386952) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879339946054) (lf 8855392014166615818286) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943787) (lf 1130512367516958732) (lf 16040943787) (lf 16040943787))) (node (node (lf 109962438189190) (lf 3375473) (lf 16376266868) (lf 109962438189190)) (node (lf 7717937171) (lf 1144046257687216240) (lf 7717937171) (lf 7717937171)) (node (lf 118211661586583) (lf 5235015734) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144046262788341934) (lf 1130538757541249062) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14429642899) (lf 94568939257900) (lf 14429642899) (lf 14429642899)) (node (lf 8523341879) (lf 92365419823144) (lf 8523341879) (lf 8523341879)) (node (lf 2072797) (lf 1144026463994478656) (lf 2072797) (lf 2072797)) (node (lf 139104664330421) (lf 16846323828) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 127004935774343) (lf 109955995164726) (lf 127004935774343) (lf 127004935774343)) (node (lf 119311039013063) (lf 954857684640317484) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449944167) (lf 1135023662652096590) (lf 7449944167) (lf 7449944167)) (node (lf 14020088513050675216444) (lf 130851279847436) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 134151559610406) (lf 2483134469)) (node (lf 61026049777679) (lf 117653516173379) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839151123) (lf 1080962874132054068) (lf 5839151123) (lf 5839151123)) (node (lf 110016824868412175078228012) (lf 1130534357884059662) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112711552835723) (lf 3309943) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098977826827436180) (lf 6641611585233067819048) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288983) (lf 954875276826345526) (lf 6510288983) (lf 6510288983)) (node (lf 132507191877809) (lf 972885279906660420) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220749) (lf 95661135872035) (lf 1220749) (lf 1220749)) (node (lf 46734412161093) (lf 6641611587432091074604) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556802136) (lf 1117010363385823296) (lf 193520556802136) (lf 193520556802136)) (node (lf 69826975162423) (lf 90169080578056) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 57727112241161) (lf 138549404860470) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 9150666019036560490540) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 1144030862041153620) (lf 16040911015) (lf 16040911015)) (node (lf 1148555360443547838) (lf 96766553096206) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1105927) (lf 3490135) (lf 8560262124484747264048) (lf 1105927)) (node (lf 8781505959783715651750) (lf 1080980466318344259) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400518164) (lf 9298059832039456702516) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104127393965) (lf 1130537656821645332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3288457229) (lf 3506559) (lf 3288457229) (lf 3288457229)) (node (lf 4362510377) (lf 9371756729744811786280) (lf 4362510377) (lf 4362510377)) (node (lf 136354006221000) (lf 1135023662652096566) (lf 136354006221000) (lf 136354006221000)) (node (lf 16443662515) (lf 1130534361642156102) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 1135002774548742190) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 7896017206044386557996) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 1144024264971239496) (lf 1892547) (lf 1892547)) (node (lf 1117028513516142806) (lf 107761266884616) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 128104984289445) (lf 116553870237760) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551710789) (lf 95662746550318) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751456828358694338600) (lf 9372081028500401651824) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244301) (lf 108861583835156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 8560262135479863541828) (lf 13355835527)) (node (lf 62126769446957) (lf 1135024762163740739) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426915254343) (lf 9298113875234985246772) (lf 65426915254343) (lf 65426915254343)) (node (lf 61029808201775) (lf 1130537656955863062) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 3556941843) (lf 107213658636328) (lf 3556941843) (lf 3556941843)) (node (lf 2056383) (lf 1080956277062369320) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 918844280247222336) (lf 1728715) (lf 1728715)) (node (lf 112434528969722038816768052) (lf 1130534362850115672) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 125906229436549) (lf 963869282075697204) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 918828887084367916) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 9371900864724097204300) (lf 7315693605) (lf 7315693605)) (node (lf 1121531563521933528) (lf 90169349013516) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15771984011) (lf 138546787147840) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323589) (lf 1135002771931004974) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803241) (lf 1130511267736879112) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162407) (lf 13959872534) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 8560081975002093977638) (lf 1335431)) (node (lf 130303739076749) (lf 954875276826345539) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 8855401021365870575662) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792478797) (lf 1130534357749841932) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9597722763) (lf 3506545) (lf 130856380121176) (lf 9597722763)) (node (lf 1089970077883973778) (lf 1144050655733727352) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 135804116066455) (lf 131948912050230) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129856946225) (lf 138002669371440) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 188437) (lf 94568939372588) (lf 188437) (lf 188437)) (node (lf 2089151) (lf 9150539916047970631720) (lf 2089151) (lf 2089151)) (node (lf 8523620447) (lf 131948912164928) (lf 8523620447) (lf 8523620447)) (node (lf 9298276040563618382004) (lf 76974940848136) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8486285992611741450374) (lf 116553870237750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 1135001672419491884) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986864231) (lf 1117010363385823310) (lf 7986864231) (lf 7986864231)) (node (lf 139105000128732) (lf 6124994650483552600078) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 8707746005082144538672) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 131952334995534) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309215443) (lf 900818886352961588) (lf 16309215443) (lf 16309215443)) (node (lf 139104127639757) (lf 1130485979774369812) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758734477) (lf 3219847) (lf 13758734477) (lf 13758734477)) (node (lf 7986405415) (lf 7895990182247599030312) (lf 7986405415) (lf 7986405415)) (node (lf 66526963769429) (lf 1117004865827602486) (lf 66526963769429) (lf 66526963769429)) (node (lf 132506789224625) (lf 1130534361507938372) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237135) (lf 95662008434734) (lf 1237135) (lf 1237135)) (node (lf 97926681115943859833552900) (lf 783720898397323308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 136347495694400) (lf 942183) (lf 942183)) (node (lf 113038991888536552793096246) (lf 91268592222216) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7046766629) (lf 139646432993334) (lf 7046766629) (lf 7046766629)) (node (lf 8560262142083443753096) (lf 810743594733699118) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 9298276022413756923988) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 118756785979406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 118759067680816) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 1135023662652096579) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771141) (lf 8855355988668131672116) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298240007368015970476) (lf 16845537300) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 149536802717708) (lf 774711505823563816) (lf 149536802717708) (lf 149536802717708)) (node (lf 991285) (lf 963862685005824040) (lf 991285) (lf 991285)) (node (lf 761931) (lf 1135024762163740726) (lf 761931) (lf 761931)) (node (lf 9224480056519836713138) (lf 118761215164443) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274414894044227608610) (lf 98959670804515) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821732469624815622) (lf 9371756731943835041836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 9150666034429723279432) (lf 1925283) (lf 1925283)) (node (lf 66528440393833) (lf 13959757832) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1044931881915957412) (lf 117660831105088) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12249124504285601153092) (lf 1080959575597170734) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132506789404873) (lf 137998775836694) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408145) (lf 129752305074196) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 972891882009591878) (lf 7305658333200028598407)) (node (lf 7583834161) (lf 136347495694371) (lf 7583834161) (lf 7583834161)) (node (lf 65426780905495) (lf 1080962874132398132) (lf 65426780905495) (lf 65426780905495)) (node (lf 110620845065368920025317422) (lf 1130531060825522212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147925139) (lf 1080956277062172707) (lf 12147925139) (lf 12147925139)) (node (lf 137451705614506) (lf 900812289685913640) (lf 137451705614506) (lf 137451705614506)) (node (lf 1810525) (lf 109957605818432) (lf 1810525) (lf 1810525)) (node (lf 136905641320629) (lf 16846094424) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8412526037914533249156) (lf 1080971125033140276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166964745) (lf 94564442964012) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 9371909871923351961676) (lf 15906709733) (lf 15906709733)) (node (lf 136905708339416) (lf 936845488911941644) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 59926672416805) (lf 139646432993344) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 8855337970971087274030) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063144) (lf 972852292208517128) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326247) (lf 135249997512726) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 107763145932836) (lf 548869)) (node (lf 90673421184014633310388236) (lf 954873085252239432) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8117504253868195217548) (lf 918829987938271278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 1130537656016338952) (lf 1925227) (lf 1925227))) (node (node (lf 598025) (lf 3195245) (lf 134153707094086) (lf 598025)) (node (lf 132503030833321) (lf 139648916504672) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415315) (lf 9298239976024551850036) (lf 135804250415315) (lf 135804250415315)) (node (lf 140203907735727) (lf 138002669289510) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295670933) (lf 1144006675268616232) (lf 14295670933) (lf 14295670933)) (node (lf 8389107765) (lf 9298059825442386935848) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 112155421147200) (lf 8389369941) (lf 8389369941)) (node (lf 139104933028053) (lf 1130534364192292972) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88858040197222780681601030) (lf 1144013272338382900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745161) (lf 7527172396562072010796) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 9372026965513663807564) (lf 15906676933) (lf 15906676933)) (node (lf 2072827) (lf 108861046964236) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3260741) (lf 108862791794726) (lf 1335443)) (node (lf 1062946280693858444) (lf 1080976073842098252) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16107839688) (lf 9298276001523035996206) (lf 16107839688) (lf 16107839688)) (node (lf 68727060930605) (lf 1130500273023090702) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3309941) (lf 135255500439656) (lf 1155085)) (node (lf 99517816152213) (lf 1144052856904466556) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 963880277192015926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1657386792662138928) (lf 1130537658700693552) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 172041) (lf 1080958479508570156) (lf 172041) (lf 172041)) (node (lf 614467) (lf 1080956277062631464) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 116554675683392) (lf 1827031) (lf 1827031)) (node (lf 69827109511283) (lf 78074452492296) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 2751782949) (lf 131948911968291) (lf 2751782949) (lf 2751782949)) (node (lf 119310502109321) (lf 8855401020266358947884) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 1135043453861691470) (lf 6912794663) (lf 6912794663)) (node (lf 14093884496544902529086) (lf 90169483231246) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 9002902917461288992816) (lf 10000375941)) (node (lf 131403519221927) (lf 138546787237955) (lf 131403519221927) (lf 131403519221927)) (node (lf 46734814781461) (lf 98962489475124) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057823917) (lf 1130512368053829652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301723143) (lf 3473789) (lf 5301723143) (lf 5301723143)) (node (lf 8120623157) (lf 810740295527727144) (lf 8120623157) (lf 8120623157)) (node (lf 8120967257) (lf 131948912164918) (lf 8120967257) (lf 8120967257)) (node (lf 1085498367650955440) (lf 16845930564) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 122058542596238) (lf 954870335063883822) (lf 122058542596238) (lf 122058542596238)) (node (lf 117111747289221) (lf 9371729710346070769708) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 1135043453861691456) (lf 1892581) (lf 1892581)) (node (lf 140204444672215) (lf 8560081958509419560968) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 97318121824421) (lf 112161125400640) (lf 97318121824421) (lf 97318121824421)) (node (lf 7181295691) (lf 8855247898978539700270) (lf 7181295691) (lf 7181295691)) (node (lf 66527500738633) (lf 9150666042126304673878) (lf 66527500738633) (lf 66527500738633)) (node (lf 3416479) (lf 135249460641806) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 134152230699056) (lf 4765048839)) (node (lf 35737416622121) (lf 117654187327555) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406084) (lf 963869282075787316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826572574767) (lf 1130512368188047382) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 92369916002344) (lf 12013707411) (lf 12013707411)) (node (lf 499755) (lf 1144006672784998440) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 139646433230902) (lf 1827037) (lf 1827037)) (node (lf 68727597867093) (lf 138005085552756) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95119098552453) (lf 98966985769012) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023044231) (lf 963864884029079596) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 1117004865827618892) (lf 1876069) (lf 1876069)) (node (lf 66528306077785) (lf 130851011411976) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1400875) (lf 131952334995520) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 918829986595995694) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803301) (lf 1130480481410842632) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424537) (lf 7305658333195195957270) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 127554355527716) (lf 1106053)) (node (lf 97318390292621) (lf 1080973874818842696) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 95663954706478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 1130484879725854732) (lf 15906726091) (lf 15906726091))) (node (node (lf 109960357789828) (lf 3162479) (lf 15570960488) (lf 109960357789828)) (node (lf 131953275011240) (lf 1117024662070427760) (lf 131953275011240) (lf 131953275011240)) (node (lf 135804250415303) (lf 9372080995515052818484) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372026984762366017710) (lf 1130533259983028262) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3691175955) (lf 94561624227875) (lf 3691175955) (lf 3691175955)) (node (lf 4362592303) (lf 918826689403387944) (lf 4362592303) (lf 4362592303)) (node (lf 1810645) (lf 1080976068271767616) (lf 1810645) (lf 1810645)) (node (lf 136905641074869) (lf 1130538762373087342) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88859811120685952352403462) (lf 4496818230) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 9150503889449974857772) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 963886874261880910) (lf 15369543845) (lf 15369543845)) (node (lf 2072701) (lf 118756651761676) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3211591) (lf 127554489745446) (lf 872488965)) (node (lf 61026184060943) (lf 1144026468625399884) (lf 61026184060943) (lf 61026184060943)) (node (lf 7718215763) (lf 98961281433652) (lf 7718215763) (lf 7718215763)) (node (lf 68726792233005) (lf 1130522263255973902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887797121270128132100) (lf 3228023) (lf 135256305746036) (lf 9887797121270128132100)) (node (lf 99517749035156) (lf 774711499179786280) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973401685) (lf 1135017065582231606) (lf 5973401685) (lf 5973401685)) (node (lf 132507192107185) (lf 1130512371275055172) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261056275651919880) (lf 1144008874291871788) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1663171) (lf 9372026945722454507560) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 1144030862041055296) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 69826975260759) (lf 9076473698983914684424) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 57727649128487) (lf 136350381572150) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 1080958476085887020) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 9150548947436481200212) (lf 15638257831) (lf 15638257831)) (node (lf 140204310388959) (lf 936845489046159374) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 1071971072335527984) (lf 13221666949)) (node (lf 131403384971407) (lf 963886874261880899) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400632900) (lf 1144013269854847028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127590605) (lf 1130531059751780372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222791) (lf 3383707) (lf 11745222791) (lf 11745222791)) (node (lf 450601) (lf 7822230227550390878248) (lf 450601) (lf 450601)) (node (lf 136903762026697) (lf 116554675683382) (lf 136903762026697) (lf 136903762026697)) (node (lf 7986896979) (lf 1044943972181000219) (lf 7986896979) (lf 7986896979))) (node (node (lf 1368227) (lf 1080959579020197934) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 7527082324569524437036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 963880277192065096) (lf 1876131) (lf 1876131)) (node (lf 9372063017957968363734) (lf 7305793433487435923464) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 128104984289447) (lf 10939383872) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772246155) (lf 95661807026222) (lf 15772246155) (lf 15772246155)) (node (lf 108807751488355205487820872) (lf 1117024657037197408) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3383707) (lf 91269397528596) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 108864805060676) (lf 13355786375)) (node (lf 7583703087) (lf 1117010363385823267) (lf 7583703087) (lf 7583703087)) (node (lf 9003002017000365523092) (lf 1135006070466002996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 61030076637231) (lf 1130531059885998102) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14161436819) (lf 900827139132686376) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558540946620442) (lf 954855485616947240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1135043453861691446) (lf 1827027) (lf 1827027)) (node (lf 68727329169461) (lf 2056400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125905424130181) (lf 918833285130903604) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466154191170060422) (lf 1135001672419295276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 954875277631717452) (lf 7047258149) (lf 7047258149)) (node (lf 136905775554777) (lf 7969660049559096819724) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15772000427) (lf 136347495456832) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 95663954591790) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899561) (lf 1130494775062216712) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260709) (lf 107762206408726) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 7231916401692590342182) (lf 1597573)) (node (lf 97318390243469) (lf 1144024269602144328) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322848423038629232654) (lf 9298113871936450363438) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9224444023324234301610) (lf 972854491231772684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109962438189188) (lf 3408241) (lf 16510484598) (lf 109962438189188)) (node (lf 12148170899) (lf 1144046259834699888) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164759) (lf 116553870213174) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144045712696983726) (lf 16845684774) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429642887) (lf 94562496806956) (lf 14429642887) (lf 14429642887)) (node (lf 8523341871) (lf 7896161319033439420456) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 116553870327872) (lf 1826911) (lf 1826911)) (node (lf 134705544077493) (lf 16846340214) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 127005338427527) (lf 109964249595958) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035271) (lf 963864884029276204) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 1144030862041055310) (lf 7986815079) (lf 7986815079)) (node (lf 14020088513050138345532) (lf 134149814779916) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 7305793455477668479024) (lf 4630618117)) (node (lf 91276186993368266130636814) (lf 117660831105102) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430150867) (lf 1116991671687888948) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091627) (lf 1130537656418992142) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11610988677) (lf 3342711) (lf 11610988677) (lf 11610988677)) (node (lf 134152566636692) (lf 783718697763455016) (lf 134152566636692) (lf 134152566636692)) (node (lf 5973401673) (lf 963882476215304246) (lf 5973401673) (lf 5973401673)) (node (lf 132507057856721) (lf 1130522266879852612) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1810581) (lf 95668450803758) (lf 1810581) (lf 1810581)) (node (lf 97926090784102505085681668) (lf 783720896786710572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 1135024762163740736) (lf 843877) (lf 843877)) (node (lf 69826975031351) (lf 6494001586253917896712) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3288670245) (lf 138546787147830) (lf 3288670245) (lf 3288670245)) (node (lf 8560226109437932765320) (lf 9298276000423524368428) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781959) (lf 9150666041026793046100) (lf 16577781959) (lf 16577781959)) (node (lf 1148555359906676926) (lf 107761669537806) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 8707836077074692112432) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 1080980471888609364) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704738771155) (lf 918833285265195060) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298240007368016167116) (lf 1130538756333289492) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3288457225) (lf 3539327) (lf 3288457225) (lf 3288457225)) (node (lf 532533) (lf 92363272142888) (lf 532533) (lf 532533)) (node (lf 136354006204616) (lf 1144030862041055286) (lf 136354006204616) (lf 136354006204616)) (node (lf 16577880275) (lf 1130537660177088582) (lf 16577880275) (lf 16577880275))) (node (node (lf 29140078370853) (lf 1135014320159031342) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687948871) (lf 8855247897879028072492) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892515) (lf 9150539933640156676168) (lf 1892515) (lf 1892515)) (node (lf 1144050661371723990) (lf 936857583271591944) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 128104447385737) (lf 116561319460928) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 954858784151748654) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487591464) (lf 9372081032898448162936) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293453) (lf 13959856148) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 9002983993249698086980) (lf 11208417415)) (node (lf 7583703085) (lf 1144031964036055126) (lf 7583703085) (lf 7583703085)) (node (lf 48934106488855) (lf 9371900851529957670964) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438094895) (lf 1130538756467507222) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5704425491) (lf 954855485616971816) (lf 5704425491) (lf 5704425491)) (node (lf 1466539) (lf 1116985074618204200) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 109956397858880) (lf 2056403) (lf 2056403)) (node (lf 112434676557187076642734132) (lf 1130537661385048152) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 6641602578041397330052) (lf 98966986031156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 94563235004460) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 963882476886474828) (lf 7852564549) (lf 7852564549)) (node (lf 136905708437736) (lf 6494001588452941152268) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8633859947400709554314) (lf 138551552344128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 1144009971319963694) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789159081) (lf 891787497707888648) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211559) (lf 118757322850326) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 8707655927592038826022) (lf 1597575)) (node (lf 792728653582860428) (lf 954875284275494988) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178579145) (lf 9298122879135705120814) (lf 132505178579145) (lf 132505178579145)) (node (lf 68726792478765) (lf 16845471756) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624254603) (lf 3539313) (lf 134154915053656) (lf 13624254603)) (node (lf 1482805) (lf 1144050653250650179) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 136347495432246) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129856913457) (lf 1130522265537675312) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5972877333) (lf 954857684640227372) (lf 5972877333) (lf 5972877333)) (node (lf 1441187619047702576) (lf 9298113868637915480104) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376054863) (lf 136347495546944) (lf 6376054863) (lf 6376054863)) (node (lf 9150688575524852891828) (lf 6124958618387998687240) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1035920284480454790) (lf 117653516083254) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 119311039013061) (lf 1144008871808450604) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927751) (lf 1135024762163740750) (lf 7449927751) (lf 7449927751)) (node (lf 139105000063196) (lf 6493929531958414721038) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 107763951239216) (lf 9463472261)) (node (lf 97318524510375) (lf 131954482479182) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 918833285130879028) (lf 14430134419) (lf 14430134419)) (node (lf 139104127639725) (lf 1130494775867523092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7986405399) (lf 783718700582027304) (lf 7986405399) (lf 7986405399)) (node (lf 6510288981) (lf 1135019264605519926) (lf 6510288981) (lf 6510288981)) (node (lf 1085498367919587536) (lf 1130537660042870852) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1564823) (lf 107214061174830) (lf 1564823) (lf 1564823)) (node (lf 117111747322053) (lf 7895990184446622285868) (lf 117111747322053) (lf 117111747322053)) (node (lf 843843) (lf 138546787385408) (lf 843843) (lf 843843)) (node (lf 113039213253971785714155574) (lf 7231916385199915925512) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 3288670217) (lf 139651063988278) (lf 3288670217) (lf 3288670217)) (node (lf 1663051) (lf 7527082325669036064814) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 9372062998708729348180) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 127552879132686) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 9076843016143592292400) (lf 2617368583)) (node (lf 1450033) (lf 1135023667417153620) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 9150503893848021368884) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298226494919463764140) (lf 1130494776001740822) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 149536802717704) (lf 783718705078321192) (lf 149536802717704) (lf 149536802717704)) (node (lf 532521) (lf 92365419626536) (lf 532521) (lf 532521)) (node (lf 778323) (lf 1144031961552699446) (lf 778323) (lf 778323)) (node (lf 2007157) (lf 138003206504536) (lf 2007157) (lf 2007157))) (node (node (lf 88255274378863047984037892) (lf 98966985687092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 94562295398444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 9372026963314640552008) (lf 1990851) (lf 1990851)) (node (lf 66528440393817) (lf 8560262102494514708488) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8560081976655523119240) (lf 6442975267) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249052438445024641036) (lf 1116988373153005614) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 132506789404841) (lf 137999849668635) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457297) (lf 134150351650836) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3228009) (lf 13960265798) (lf 1122313)) (node (lf 91882494649641645491191848) (lf 136347495694403) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 103367511432038939215151174) (lf 1116991671688233012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203907735787) (lf 16845668388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295408787) (lf 1080971124227833896) (lf 14295408787) (lf 14295408787)) (node (lf 4362575925) (lf 7822320299542938452008) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 1080973869248479296) (lf 6510321749) (lf 6510321749)) (node (lf 139104664576213) (lf 1130533264412213352) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8412526040113556504708) (lf 1116991674574110772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 1080958476085624876) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1080976068271931468) (lf 16443580645) (lf 16443580645)) (node (lf 136905574121688) (lf 8707655913298387664908) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 59926672416781) (lf 139651063988288) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 9298059828740921819182) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855486620552901755048) (lf 1130522262853320712) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391789) (lf 91270471270436) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548871) (lf 3408175) (lf 108862657576996) (lf 548871)) (node (lf 90673421238059478307651596) (lf 963880277192015939) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 9150503890549486485550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 1130538755527983112) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261111943) (lf 3244397) (lf 1044953874765250648) (lf 110512261111943)) (node (lf 97318457409704) (lf 139646433230915) (lf 97318457409704) (lf 97318457409704)) (node (lf 119311441748119) (lf 9372026952319524274228) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203773485231) (lf 972868784883023899) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283269) (lf 1144006672785104936) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107757) (lf 9371846801737359360040) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 954875276826345536) (lf 8389369933) (lf 8389369933)) (node (lf 139104933028021) (lf 1130537662727225452) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88859811120685952419553314) (lf 1144021519816441908) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12101460469257547055112) (lf 918828887218683948) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676901) (lf 9298276018015710412876) (lf 15906676901) (lf 15906676901)) (node (lf 2089211) (lf 972891878117277708) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3293509) (lf 972891879862108198) (lf 1597587)) (node (lf 1433647) (lf 1117004870861127756) (lf 1433647) (lf 1433647)) (node (lf 131955422757064) (lf 98960341909556) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129722466349) (lf 1130511268139532302) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3020005387) (lf 3342709) (lf 134156257230956) (lf 3020005387)) (node (lf 134702322573477) (lf 6420241649148895789096) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 109957605818422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1657386792527921200) (lf 1130538758212337712) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 5972860937) (lf 1080971124496269356) (lf 5972860937) (lf 5972860937)) (node (lf 680003) (lf 1116985074618466344) (lf 680003) (lf 680003)) (node (lf 2089183) (lf 1080980466318344256) (lf 2089183) (lf 2089183)) (node (lf 69827109511255) (lf 81372987424776) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 22542605918217) (lf 131952334995510) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 9150548925446248644652) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1144050653250650190) (lf 16040927463) (lf 16040927463)) (node (lf 14093884496544902398014) (lf 6494001589552452780046) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074117765) (lf 3490127) (lf 108863462883376) (lf 11074117765)) (node (lf 131403519221903) (lf 138551552344142) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327403610181) (lf 1080962874132135988) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104396091597) (lf 138002669142036) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5301985295) (lf 3506557) (lf 5301985295) (lf 5301985295)) (node (lf 4362526761) (lf 810740296198815784) (lf 4362526761) (lf 4362526761)) (node (lf 119311441764553) (lf 136347495546934) (lf 119311441764553) (lf 119311441764553)) (node (lf 1085497268139327664) (lf 138002669551686) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 303139) (lf 963865983540813870) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 810742494550982700) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 1144050653250650176) (lf 1925349) (lf 1925349)) (node (lf 136905775440087) (lf 8707655911099364409352) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 92919941079177) (lf 112155286855744) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214667) (lf 9150395804158429397038) (lf 5302214667) (lf 5302214667)) (node (lf 57731139051561) (lf 9372026971011221946454) (lf 57731139051561) (lf 57731139051561)) (node (lf 3449251) (lf 6051207677487115059220) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 135251742343216) (lf 9597689991)) (node (lf 3288719401) (lf 1080981565829988387) (lf 3288719401) (lf 3288719401)) (node (lf 8117540287063797563540) (lf 98962489589812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856700463) (lf 138002669158422) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161191059) (lf 107213658521640) (lf 14161191059) (lf 14161191059)) (node (lf 499739) (lf 900812289283194920) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 1117024657037197366) (lf 1810643) (lf 1810643)) (node (lf 68727597867061) (lf 138005219770486) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125905692598437) (lf 98960543318068) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789314) (lf 94564442882092) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315726437) (lf 1135019264605536332) (lf 7315726437) (lf 7315726437)) (node (lf 8121131113) (lf 134149546344456) (lf 8121131113) (lf 8121131113))) (node (node (lf 3154485291) (lf 131948912074816) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323595) (lf 95662746632238) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388489) (lf 1130481580922486792) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178789) (lf 91269531746326) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 129753378816036) (lf 1138821)) (node (lf 130304007577771) (lf 1117002669690388552) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028197556295) (lf 1135002771931119662) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 1130485979237498892) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812293645844612) (lf 3244399) (lf 15839395948) (lf 900812293645844612)) (node (lf 3557187603) (lf 1135039058432458864) (lf 3557187603) (lf 3557187603)) (node (lf 119311441649815) (lf 109955995140150) (lf 119311441649815) (lf 119311441649815)) (node (lf 1080995317913796782) (lf 1130534359494672422) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5838659603) (lf 94568939175980) (lf 5838659603) (lf 5838659603)) (node (lf 8523358271) (lf 9371864816135868874792) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 1117004865827602496) (lf 16980353229) (lf 16980353229)) (node (lf 139104664461525) (lf 16846274670) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 96218610196615) (lf 13086752822) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147973) (lf 9298077842039919706156) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 1080980466318344270) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 14020088513050675347548) (lf 127552744914956) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 129753513033766) (lf 2483101701)) (node (lf 61026049810471) (lf 116553870327875) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704933395) (lf 963869282075590708) (lf 5704933395) (lf 5704933395)) (node (lf 110016824881924623630630956) (lf 1130531059349127182) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11610988683) (lf 3252619) (lf 11610988683) (lf 11610988683)) (node (lf 134152566751396) (lf 7379472340983537303592) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332287348809) (lf 1144024264971190326) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507192074449) (lf 138002669535300) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 221203) (lf 1144021519279570988) (lf 221203) (lf 221203)) (node (lf 1728707) (lf 9298275998224501112872) (lf 1728707) (lf 1728707)) (node (lf 193520556818524) (lf 117654187327552) (lf 193520556818524) (lf 193520556818524)) (node (lf 69826975260727) (lf 82472499068936) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 2751782921) (lf 136347495456822) (lf 2751782921) (lf 2751782921)) (node (lf 128107668906121) (lf 1116987273641721900) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577847527) (lf 9371909876321398472788) (lf 16577847527) (lf 16577847527)) (node (lf 140204310388927) (lf 8560081961807954444302) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 1098992670099800112) (lf 13221798021)) (node (lf 131403384938639) (lf 963886881576763476) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 8855337974269622157364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104127590573) (lf 1130533258775068692) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95667109314694) (lf 3408255) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120623145) (lf 7896017203845363302440) (lf 8120623145) (lf 8120623145)) (node (lf 119311374647496) (lf 1080980466318344246) (lf 119311374647496) (lf 119311374647496)) (node (lf 16577896691) (lf 1130531063107223622) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 1080971124630487086) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 810742496161595436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 1080973869248528456) (lf 1925351) (lf 1925351)) (node (lf 1144050661371822310) (lf 936856483759947784) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 128104447402121) (lf 5235040320) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053954476615417994) (lf 900815587817996334) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 108807751488355205487820840) (lf 1144046255204073568) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178765) (lf 96766955749396) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 972891881875374148) (lf 10134610055)) (node (lf 3288703017) (lf 1117010363385823299) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834291348) (lf 1144013269854961716) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438291535) (lf 1130533258909286422) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 945853788350218387) (lf 918826693899681832) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564851) (lf 963862685005905960) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 1144050653250650166) (lf 1827019) (lf 1827019)) (node (lf 112434676557187077582389300) (lf 1130531064315183192) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99517413499013) (lf 98966985883700) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 1144008871808253996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 9150539935839179931724) (lf 7852630117) (lf 7852630117)) (node (lf 136905775456473) (lf 82472767504396) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745452171) (lf 136352529055808) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 1080959575597252654) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108474212521) (lf 1130500272620437512) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309861) (lf 108861718052886) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 936845490656772134) (lf 1138823)) (node (lf 130304007577765) (lf 112155421147203) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920488879339945998) (lf 9371900848231422787630) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1941613) (lf 1130522263121756172) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3457393) (lf 127557845188696) (lf 1138699)) (node (lf 16308936883) (lf 1135043453861691459) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 117653516058678) (lf 135804653068487) (lf 135804653068487)) (node (lf 1974385) (lf 1130511270421233712) (lf 1974385) (lf 1974385))) (node (node (lf 117657878806662) (lf 107213926957100) (lf 117657878806662) (lf 117657878806662)) (node (lf 1564847) (lf 954855486422417448) (lf 1564847) (lf 1564847)) (node (lf 6510338135) (lf 117653516173376) (lf 6510338135) (lf 6510338135)) (node (lf 9298276040563618513108) (lf 6493884492663606050824) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 783718705347707014) (lf 112161125400630) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912455614601) (lf 94564443078700) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 117654187327566) (lf 7047274567) (lf 7047274567)) (node (lf 114852565098911132447113276) (lf 936830095883141134) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 936856486444302384) (lf 2483200005)) (node (lf 91277957880799342247591950) (lf 10939531342) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309199059) (lf 1135006070465806388) (lf 16309199059) (lf 16309199059)) (node (lf 132507057873101) (lf 1130538755930636302) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758472325) (lf 3449251) (lf 13758472325) (lf 13758472325)) (node (lf 3691405351) (lf 783718698434543656) (lf 3691405351) (lf 3691405351)) (node (lf 8120901719) (lf 112156629106742) (lf 8120901719) (lf 8120901719)) (node (lf 132507057856689) (lf 1130531062973005892) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1810573) (lf 95661806960675) (lf 1810573) (lf 1810573)) (node (lf 97926681079912863791333380) (lf 783720897457799212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 1144031961552699456) (lf 942181) (lf 942181)) (node (lf 113039213253971786519593014) (lf 7305658325498614562824) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 57727649128485) (lf 138551552344118) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 9372062976718496792620) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 9298239993616737894484) (lf 16577781927) (lf 16577781927)) (node (lf 9408965512754617893054) (lf 972891878251495438) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 9002983982254581809200) (lf 1543577607)) (node (lf 8781505959783715651726) (lf 1117009263874179139) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 7822338320538517733428) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298240007368016167084) (lf 9932333076) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3288440841) (lf 13086752803) (lf 3288440841) (lf 3288440841)) (node (lf 8120705077) (lf 900812289283113000) (lf 8120705077) (lf 8120705077)) (node (lf 778333) (lf 1080981565829988406) (lf 778333) (lf 778333)) (node (lf 16577880243) (lf 1130538759688732742) (lf 16577880243) (lf 16577880243))) (node (node (lf 24741763391493) (lf 1144009973803499566) (lf 24741763391493) (lf 24741763391493)) (node (lf 98530627489893313900199942) (lf 9150395803058917769260) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 8855401035659521736776) (lf 1990891) (lf 1990891)) (node (lf 1144050111280365782) (lf 108860778528776) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 128104984289417) (lf 117653516058659) (lf 128104984289417) (lf 128104984289417)) (node (lf 59929625468997) (lf 963865983540707374) (lf 59929625468997) (lf 59929625468997)) (node (lf 108807751488355205353373736) (lf 137998104748044) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211535) (lf 118757188632596) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 118760409858116) (lf 13355901063)) (node (lf 4362477609) (lf 131952334995552) (lf 4362477609) (lf 4362477609)) (node (lf 65426915254295) (lf 963869282746941492) (lf 65426915254295) (lf 65426915254295)) (node (lf 110621361578709332567834702) (lf 16845553686) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5704425477) (lf 963862685005930536) (lf 5704425477) (lf 5704425477)) (node (lf 2056371) (lf 1134999473396121640) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 954873077803057216) (lf 2056395) (lf 2056395)) (node (lf 139104933028083) (lf 1130538760896692312) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8412526040113757855906) (lf 98962489499700) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 954857684640202796) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 9150548943038434689100) (lf 7852564517) (lf 7852564517)) (node (lf 136905708437720) (lf 91268860657676) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1417261) (lf 139646432968739) (lf 1417261) (lf 1417261)) (node (lf 130306960662733) (lf 900815588220796974) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835670185) (lf 1130512367248523272) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260711) (lf 127553416003606) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 9076590809066900946982) (lf 1204363)) (node (lf 1062946280693907620) (lf 963882476215304259) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027423944) (lf 9371909855430677545006) (lf 14027423944) (lf 14027423944)) (node (lf 59930564993069) (lf 1130484879860072462) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11476787339) (lf 3178869) (lf 135254426697816) (lf 11476787339)) (node (lf 3557072917) (lf 1144050657881211000) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 138546787123254) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 62129722695729) (lf 1130531061630828592) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 188425) (lf 963864884029186092) (lf 188425) (lf 188425)) (node (lf 1597507) (lf 963862685677174824) (lf 1597507) (lf 1597507)) (node (lf 8523604055) (lf 138546787237952) (lf 8523604055) (lf 8523604055)) (node (lf 9298262528114529304756) (lf 6493893499862860808200) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1035923583015338118) (lf 117660831105078) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 7896161321232462676012) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 1144031961552699470) (lf 7449927719) (lf 7449927719)) (node (lf 1139548161054703836) (lf 7305586271203111387150) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 936857585955946544) (lf 10000343173)) (node (lf 97318524510351) (lf 136350381572174) (lf 97318524510351) (lf 97318524510351)) (node (lf 8929188018558074372242) (lf 98961281515572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130307900154029) (lf 1130500273425743892) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 9150368779262130241576) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 1144026463994478646) (lf 8120901717) (lf 8120901717)) (node (lf 1085498367919587504) (lf 1130538759554515012) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1826967) (lf 900827139535339566) (lf 1826967) (lf 1826967)) (node (lf 125907840344261) (lf 783720899605282860) (lf 125907840344261) (lf 125907840344261)) (node (lf 876611) (lf 139646433230912) (lf 876611) (lf 876611)) (node (lf 140204444672243) (lf 7305703361494888349704) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7046832169) (lf 109962102112320) (lf 7046832169) (lf 7046832169)) (node (lf 5302231115) (lf 810743595673223214) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 9372081013107238862932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3318163) (lf 129751902421006) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 127555160834096) (lf 4764852231)) (node (lf 35737416622125) (lf 1144030864524427348) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771093) (lf 9298077846437966217268) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298240007367613317292) (lf 1130500273559961622) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 149536802701320) (lf 92369915920424) (lf 149536802701320) (lf 149536802701320)) (node (lf 991297) (lf 1080956277062287400) (lf 991297) (lf 991297)) (node (lf 778315) (lf 131948912312374) (lf 778315) (lf 778315)) (node (lf 68727597867123) (lf 138004280246376) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88255274414891845003001860) (lf 98960543236148) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 900814488306368556) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 9372081006510169096264) (lf 1990819) (lf 1990819)) (node (lf 8121147509) (lf 118756383326216) (lf 8121147509) (lf 8121147509))) (node (node (lf 1044928033423917192) (lf 10939531328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124496039062568972) (lf 1135002771930923054) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835915977) (lf 138000520839195) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522833) (lf 135249863294996) (lf 3522833) (lf 3522833)))) (node (node (node (lf 73735) (lf 3309929) (lf 8560262136579375169606) (lf 73735)) (node (lf 97318524526761) (lf 138549404860512) (lf 97318524526761) (lf 97318524526761)) (node (lf 103366625961301253300994070) (lf 1135006070466150452) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192090799) (lf 1130500274633703462) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283283) (lf 1134999476013858856) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575917) (lf 7896107275837910876200) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1117002666804314176) (lf 6510321741) (lf 6510321741)) (node (lf 139104664576181) (lf 1130534363923857512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1368103) (lf 1116991671687995444) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 1116987273641459756) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 1117004865827766348) (lf 15638241477) (lf 15638241477)) (node (lf 2056315) (lf 9002803818478277361676) (lf 2056315) (lf 2056315))) (node (node (lf 59926403915789) (lf 918844288233209928) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 9371846805035894243374) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150634525732254580904) (lf 1130531058946473992) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457325) (lf 7969786163542802956324) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p35614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x232906c2b90315481619480492409209e41788270e75482e8f391e1233705248cd52098c0e18c2903c323057e472c8f691e1a3c220ba902c4010695480e11380cea4031cfc2b151ff80b6479a8fec1cd0d6e17ea8b4c813116921be45d886f0a8522ce8b48658904f2174459419d829a06723dfc7bf104d22a639d889f117222a28fdc09b019d47e60a480592337168c8cd51f7864200c419c51f58c161a3a8f9c6a90b4e1a3a8f8c471022d47ae19491eaa3ab475432a473d83e20bea39cc73d0a761ce28f7c031230547ae02691eaa3db05242d2818aa3d70e8c1a651e9905e47840c451e786461684239835a910322043fd51e5801a00742c4845b0699083610682faa3c7208c41651e190ba1fe28efc4ef080547762b385d2891716bc3ab85570d29121e245848709f1476e2e9835923b345d443c51d7845606228eac5570e2d460e1908575088e0ce2252c32b0722460a251c4a309da129288ac0792229474e21a84a0a3a31b3c2c48562a39f112419c51cd8b12116c8c2481d865220728dfc2bf237d220640988810b9d472e2d0847b06b547260348090a38f16d4036836ca2cf051c8b351c58e2e0a5c32f51bf829246fa8e1c149057606c40c591890ba947063d98694a37f1664030818a86cf0cac1b3436b80e60daa8dec169020e0ad287dc07921f546ee8dc8c4b060e2d228dcc30105fa0bfc5ac471b85a61c6a390c14b008e05d238dc2e105ba312232fc7210a921c6a32dc65f0a8e196a8dbc7810a0e02ac8aa862d040e46d646287ff91321ffa401c81f100546ce2cb85d2a363079c11c51af8b1a05f28d6c45709f11f3613a87cca3571b3c38c51a98d9e162438c50cb84721e0c865415d828e00cc0ff815ca34f038c0844755820a0ac23a8c7510aa21d520cfc14d0b6e067a8d2c0cf03d6026c11151a38c46423a8d0c78705f5467e21b86daa0bb20b4450c8bb1141416682c905ca33b053c0f58028a3370aec0c551998036158a8cbc5a506b30c8c1ac5195864601941ad51938fda228e44888a2a32305342d98562a31f03ac243843ea31b17448c5c18923131a4c43c5187889a230c426c8b7109943063c090c0a30b0ca41d2918380860d328c0c5630f121b5427c517f8b4e17ea8bec2d105be323a8bdc14721ea058245fc8bf0f8b1f14430852ca2f314043c7433786420cda8bbc7e722eb22e4415517385762b5a8b8c14702b91e463c08790a2df01a4046516d83b6078c0c7808c8da31e2436847d38fa61faa8b5d0b90d1d45a610782fa8da31b4427c5167853e15b401b815ea2cb15ac1bf85d2a2c71c4c3cd5161877e13fc1ee515f8a4e0c6c3da43e387c614b28aec509067a10128adc5f1083a1b1a89cc30d2271456638786fd0ac5455e3c187270f454556183862d0f29454e18085010a2e454629783e3863a219c434881a87bf0f7c26d83e2a29f1e1428587050f3d4536283862321811e76287879c812b1e143cd879d0d9e160c2b14093812a00340494349809a0d228a5c611079d0dbe03b836ea2931e1c39f87b309da1b6a8a3c52f0f52451685d885e8fcb22dc3f2436f8656126c2da836ea0bb414c3b1905ca0b31da43b09058a2870c643db51418d3a164c2ea51238656448a88ec0070002447289fc509081144f63868778a2770134084513986020c7289bc8b910f144d607181168f6f1e1c3db436986560da2899c43509f1229689785d2911b22e444647bf8f7e2292898ce3309f144be3f4887aa25b1634027834aa257217441347e991761fa2894c6cf0ea50da6247839306d1449e1ca91258b564462891c48f07260db2890c0e505f5447e07187f180960aac08447c38f861fc288ec56b0ba643bc19c511b86560da288cc32b06d544561959114a1930a9c2c586d30e3d1e3e3c0878e908b432442251178f0e067c2d985b70f6d44562dc836aa22716dc0ce5111829a067a887c1e904fe095a420c841119a217a886c10301fa00a2885c50908cd4426195836ea20f43dc2975105865616e41b75103829a16e40cf47d3915e1f4a878c56b21e144064668840910f22bc44350ff8d9e1c5a87ec7850f39208e45d8822a1f716e40ce484f919a213a3e4c7c9108943e643087fd91821ff287bd0bf10c1214e43488528f8f1f1c42850f5904e21743f750f38bee0eea878c5710d4d43be41188bb10f543b6187831517c543ae37383050f2543a630586569127224c35150e783d2094a301c5450e9d180630085450c0543962a885570d15438e2a285470d1543862d7874e91971a94449c8cb119a224a44bc7c9112d437e3c185210cc61e8a86ec14f02a20bea86dc1e9044142d63c1866321691fce3f988b9104143661e584f8a1af1e14329879e8b97172c35250d582c60872869c32d065e13e2868c3e909f1433e2158480a17307a417d4895a17e205a3e6c781060e18943518893112a1f343e28841117e1e5426b90b8a19b088c436c22102c60a2a40ec58906991a4e45c87f28d231a442a786928f971f2c40e480d8f9620323ddc7bb10da150a865d0c50f51432644c88d0a18f08e4862c8d1101322644044805919a2012861c43508d143063518795112a42fe46088bea17b1f6485dc8cd119542e626d8416a16f150c43c88b910d942d618785210f5242ce18e90b19196233440a50af8a3214ba299c3c9080514c629984d70a61) (ReplayFast.packedGroup 6 0x4b4603082b9247549be247926ea59f213427152cd8b1605ea897c03b06ea057c89791b2a55f4abc43d52cb8a8a4462964c04101214b1e2c08178a58b20a43e1815ea587112419c52c18082495a95fc04101194af62c6817aa577072c04952b98756024a95bc0430742023a95ac58d02f14ace10a8178a56301b489252af8fd2057a956c04101154aae0fb828c95b70ae456d52a9848e033a206c59903660622203c40709d21032953d203254b007c08b52038b4a0194349920303114a8e32586c0849f093c2d99110a397093c8e5447580c611d2894c5b722514a860359214a53f14b43f08860a53b04cc15a41f183e2158a94dc87b0b994a66231834ea3b7165c2b591daa52f06a443952958352482a8e8c5af23a14a4e3868464a5231194084528f844e07dc143528da1ca1d5a858d0b10f514a2e2d89108a41b0184906528990f6174a943c56b0ed2062a942c0ff01dd4a0e2b487670ba54a062ba8338a4ff11741a6527d8452062293dc1d70125485e15c9216a4f30a540775277839e49d6035808ea3c7478c1ad5273839601ac8e745d78ad643aa2eac273216914d62eb85350ba949c643c85cc903b118c40e526f80da446a8b1c76122c549b62938144a4d30f2c051524b8ee211b2923d2310ad600e443d8823067148fe02e82290b320622918c56b0ba1489e3ad85cea42f465c903d1e123d920c64189196a3fb15a43b385d6a3d317b43b787710db6158a3ebc7d10fad4746872874c906320c43fd8188a39f09148e5c5b30335470e2d5836c9167160c45951b7a1a648fa8c6c5b70e9d462e2d7924aa2c716648e1514d8f0245328abc599231945562b39230a22f16648c550eb8b32491a466c59d23d122be1d188ae91830c1c8db48bb829a445a45cc32924d122de03a913488df0aec23748b18d36489a44cc57b23f9224619491d090ef019490348758646472a439c065242d21a63c0915490cf1e148b147978a3e455a0adc7810f2d051e0a3815a82c3051c0b04159828e05620afc14702bd0cd6190833486770c8419d418d829206320c2c14903090d6e191835a831305240c441878292061a3d2c7830f491eae3c187aa8f4f1e0c3d347a38f061e8a42ec78121d51e4e3c0879286af0c8c1ab435d86460d723cac7810f291ea63c187a8903f0dfc8e747df903e1f7a423c86910cd20f64348846902721a441e47c190261f02407c813101d1ef642e87bc905f217441747d590ba1f5241dc899107520d644c88348fbb22643ee4833916e20ca3f0c8c10fc11ee646087b89073230441c47e3919a1f8a070c8cd01c121c644888b08fa322ec3e8400b9172002a2a1c8770a85216e43a854290b321cc2a1485790e2150a271c85909c5215642d84e28fc7215427147e190ae138a070c7e101c11ee63f180e080171ee400547bd8f7a002a3e0c7c1001549ae2ab8656a43b017c90e51ff80d248428f6c06523d946be1bd91fe86d70cac1b5519f829646ba2b9c789233d05762b9815ca31f0cbc8c7519780ca465a8a5c32d22951e763c2879ca2cf06ec8b3434986520d221b4c07706d1448e03b91228db71e2436d41f5829e07d23d8c7870f611ece3c387b28f6b1e1c3da419b829a066a0ccc14d03310f3e19683ce82fb052c0be417b829605ea0bbc14b02ed05e60a58178832f05340cb434f86520d3a30ac78b0c291e6e3c2879a8f331e143cc436d86560db214dc151053510fe197843e82eb052c0ba479f8f0a1e7a1a5c32906950d1e1948346a22701d4889522d8b6a48b28afc78722bd440e03c9102a25b0ca489650d78a1e435a934c3f50695499e0148553033549960e5808ea4931a5c345524586fe49220c5c599029249140c5526380d605340e58243033549861c89118a4bf1a642e6525d80da44628e7c039239d46360d6918ca4b716c488c51c787320cac24691c6a4a7182c32a513780d6494a415c597105644dc8d952058b0a481292cc28b21720a3292bc06901151fee40987faa46306fc918520d83624832415c323105647c41ad5255807e45ba929c1cb0115462e0d68149228208ac8c55251801e033a8c6c14904561a748c6524fa3121742926c1170022022a8a1c5232285492e19486cf23a21a1c3ab52498072459487791ce90a3138c4288480a48f06c43b0919b248b46242e95113829a444a894c76d2251490e15e847b19494906430884b9182212a8e7c3210ad6473a23ac32308e948fe36884f901d610fa91ec0e709f146b623091ac86730c8419c523b8292062a906c1490b3248328f4c149243a08cc8f4523980ea067a23ac47506b5475e0a491d690a3214445b8858a46f01cc88452358ad6164c34e85d08f8b1f1442552338c1a13e2882c079220948c634f85d0a45f1fec2a1881310ed48b6195807709360db2915c50908d111be0d780590b461d7c23751478a36451a442c8bb110948a62ba844b0de522be0218090911f22bc447522783fa15c41ec9208a44b0dc40465223807e0242408c57f10214886365875f114f1fec3798813114d47ae021808c902311748f542ed919a2044176521f84820bea90ec59d08220d6290dc5570d1d48662258acca42f0ae48f65169807e023287dc14d21f511be8cd86cb0e7645a43fd446b88d6139c237520b80ca482a1a6c3290699485601f808aa42713cc277849ca42300f4045520f807a)) (q (ReplayFast.packedGroup 6 0x4b829eac1cd27a94c0e0329302a69314149a4542b870247ba42ac03910a94d76183935ca2531244894527f809a49fa91fc1ad247d22662d6889890eb018c43a43fd8b0e0ff29fec2a927f94a662c49298a56b013c95a54298a261e6a8cfc04f233d509e27f852ea67b146c99e5393820604e2987c51f261d0d1e1a385112725509628d852ca84704143868468a843507c2b18789052e42e2994c2952651507e0c8868321cd5076342915ea837385c27c5419896614c2a0bc52d282b45143d354138956433a97fc52725fd504626c84d7061e1c9c42987a6a81f1c1c3cc540d85ea058c10f532984a6095c04d9328a62b4c54157540b82c64c54998540986024c4aa03c2f1050a192c1105405809a46b49a054038ca61e72900c7432401500618d852722be1ecc3409200a4db0ab407d919ca4cb0c6c93651e380d649921fec047043605f21f5c3eb07fa13e225fc583278d12de2cb80310ad650048d984bf096e478c19c5401806221ec43c882322ea0ce49ffc4ad279119e63038678a7fb0394979440d80b210329fdc39727b14a660269298a4bf159c92f5287874e4ac28f0c03b0af20ce27d4c1b1250d3c8e03491349e3b11d48f092d083573c740d581c103663e9a0d5cfaf03563ea278ecf1d1e3e06b47914fa39f463e9c0d38f1e957f2afc1348af4a7f316c434551d58b0647529fbc00d2231493e9278188a7eb1a2c3a29320a7e70ae40c553f187e619529f6c57927d920c60328830a7db00ec9f648cd80ca23329f7c03b0af245c28ccc01d23314fb619b90f522e14f161cf93c49063169441852d38af24b4a9f5c56b066d4fa61c593c4a7cb0e2c9f253e7a20e1e529f2c3f322594f8602393e0a7c7013c9b652298f7e48a29eac6b70b5a4f529f0c587043605e29efc6b70af619629eec5af0d1d4db610b936ca7b70ddc1ac53d9807a023a96bc07925ad4f5e0d482b915694f562bd85fca7a71d1424e53c18b0a010c1d093c0a7a30e4497e51f38c1647ca9e7c6f70f354f363af8bdca703012c9c053cb8b4e1a2a8abc06522ad4f2602d835aa78f182c8c853c58b0a4f029e1c585073a4f061f9834aa77f0aec4ae53bd8f86150a9ddc3d907060cda9dcc05923ad219e28588668c6f18dc3218562a76f0cbc195849ea76b16142c18464a767144c3cd90fd0dee4e929d8c78b0c2213e2083c1070e1a11aa9d7c113022a00a29cac41d0c8e143c21a84c7067a4e54232853322b14eb625184a7086a13529d5c435098e119a9c0c2ab27014ea60f78256a74f13fc9ac53a58c8218d42b153a38dfe1c442b153a18a364c349cfd1450a594e76137808301bd432e0f380c721954e6e28b851b1a6d432e13083150cea432a986c31326194e6629880db272f1f7c43553958bb60d7c1d853938b1220741a69391816e04e2104c4f309de1282102c20905ca08129c7c425080d4e3628687050f354e2e2548450a71310ac2568450a70f452c27c53858a2643f29bec2ff04be4df29c1c5bd0ef14e062c5817ca6ff0c6412cc7450a461eca12ac25905e20952434c4ff117e21a29bec1e7040d4de63429378a6f700a42ad83ce98534dec62882cb18514dee16b82c119554de618c87b4a18f19d486387aaa6ef16dc0cc53758a0221729b9c1e704c223029b8c071032d4dbe27b82faa6a34d44461536d8b0e05e29b5c7570ef5203611c880d082d4da62838794a6cf1b5c98041778b0e05da9b2c6650f494d8e4028238a6c313f425d8528a6bf162c2c3879ea61b146c986535d8c5a141c0ad535b8a0e21a29acc3bf07c14d5e383879aa6ab0c3c9a9c6630a42224a9a8c84d08a14d3e32286390ac54d3618787a6a69719d47e053338a424cca9a4c3050dda1e4a429c85309014d1e1a8849ca68b19943d45343912a1e4a9a0c58506994cfe44a8794a67b198c449533ba60e0f6a99cc6850632094c0388256a66f21bc4165335a1761ea2999c6630f514cc60b182aea65f225c352532d886a127a995c3bf082d4ca60388028a64f199444953258c9243f2991d0bf22f1224e44987a8a51b16bc94653218b6a0d9a98fc521077e4c6298ec61704414c6e33a87a8a6331ea44228416a62f0acc98ac2f5043d4c4e28286e50f254c46426844c88ab115427c530f8e6a1e9a986c7290f4d4c2e87185a70bf92036406884890a7214c46953098b6a4972983c813118d4c162c581769fcb0f3c27c4f37918a20ec1f04f2b88be197a0bac04b02e93ca603b911a80af015c795806500c63ca2795c0571e6e0184795405780ae016402d8fe483f306d40fc40e781ce00a2981c5a503114c06072829a849f01c412752ff86361eca97ec07324b54a0635785fc90ab112c94047c98f92215297dc58d073a22e28e5c07123954be62cc876922c9486e2a8921aa5ef011c0bc44898b1a122297ac48f22114bce369829aa5e3012c2c582ab02f549fe1c6927ea5df1634027834ea29702748a552ed83ea0bea975c61303e94ba62ab85470e391226027834c8907122424184f8a5cf0e2c45c52e58afe0e7c45c481d809a207245cc04911710e3e2bf838ea3af167c8eb52df85424b7a971c07722494b862bc8336872b16ac1ca52df8aee057a96ec29f15914b6e35d839f0bf94b661e48614872b0e541b5438f871e0d2a96bc5b903354b5619b90ef0ba107e601981f922e14b4e01c829f02bd) (ReplayFast.packedGroup 6 0x4e4a39947f85ea0a9410e52e186e2196c87485650b0e0cfc2bd92e0a8e751fc17d5431855e0ac40b8813523ff434c2b143f9a88e0fe48af48bba47222ec0389264984309a413d8c2087f3511ca3590d907f136c612788bb00ea0512592ccb7058e2c3255ecabd058e2f6253bc6dd0e1a1e4c2828db087f30dc41fc85650bd61c2c53b948305125354a6b94610c4a0ffc830833f0b0e4b8253bd4a9060205c4a6a827b063a205c85f936907fe252e328944c87ff0b2465b43f987f243a4144948329b10fe61fc85f728e616f4330830129520ffc8ff831c90db330c1638b1287ff337c1638b2487f3149c18d92ff22920fe43be84cd25fe1d142d7831b2292149c3c391f50d1e07b430882fb052a10fc27c8135026e21b415a43f98e8a16bc3c390dd06021b74386876d07f229dc2b1827b1296434c89c84fb26850fe63c3860b03da184417d9431052a0a9c21f822309f20ffc1fc948ca1b343648af9446a9c30bd40f854db831e021c0ef54d385ea0abaa68c0cb0051462e066818f04b52e8636e870d17414366a23946b2316520c18c83710d1253441e894db25fe1eb4a6985650a92152c2a6833f29c21d4c6e694e30b0e15ec15a92e1051a091c12281df01121e1c0a2813521b1538e5d7828d02d617bca2654e1867e15342a585490aca1eb41e8868929060c643c383710b1615f4970828d048e09140ef80890ea6051428890d9a75e125486c54d38d0e1a24330918b29060c643c3865729a60a5c6e6921f175f41843128b6705962eba6e6cdcd0596337aa6fc2970db52e863c887930c4a14145d054dba88e536ca355229a4522152a6ec2af0562012c0bc49239242248c2b154dba9a20f44343918b29060dc4a6d86570aca160c19f85870af61df415a84cb25c20a34123824503be3c8c93252e1a00640f482f92e1007606ec96254db86324524a6886870d1219848c5948329a617ac385944d02d60a34a6cd06129aa1894a6bc2c916cd53561648cdea9a7520c18087870a4e29dc86e85631246434c31284fb218129de53b8a790ac55346330918b0cb6108ca41830129a245348478b8b8c4a2e2aa68d4831afa51845d65149852e1bec8a454cf88160e7420454cd820a143409c94bd84360ad28c5d18b22bd450e3a29142a863108ca4694bd069d4cbe14a8028a3ff4cbc40c518ba3160c643c391ff0ca250c28ffc51123fd50c60f48511017642e411182a5027147fe343868906321e1c29390d3298d462e3438319286209fc123918b0caa085c2c185850af60ad421181010a4e4bfc0a2836f24ae0ed28c5c661286209748ff81e92316532c0b8857d253a088aa65c6870d120c643c394c6a31750c4123827f0846462aa64c70b0ee9531e85c90dd052e158aa2bc5070a0a35b28ffc30128ad462e18c852725fe051418c878721720a5414b836f21ba1a1c34481e9298e152c0b88223026647fc05a80af056a0ed49d7918aa98f46642b18117065212441d854318d0e1a2433081e906321e1ca1886550b0605c415a8133043950c60f483012862087c0a5817121720a5c2b1945794f2453451148138a120cf4a2b8464900309840f383070a0e18b405594391002204c9ac8d18a98b144409c46d58a2243748698563052e1b5417d94b909f1530e0528138a983063c0668254a97f10a424054bda91a00340219109077152ee12994b104ad52e61e483cb03e907c686e81f105f52cfe1348271167d52de02392c6a96b020ca3754b39986031c5ec54a9861a52a2a58c071033952be1389460a95b058c0ee54ab8d5a457aa54c30b17b1529e01180cea94b0a5c17d54a38a9215143a947eb910e1faaa50c2fb21ba527e0f68562a93b4664067549b82e20892a4cd25724c9525e43c917524395256024834ea9271b542b1549187f6108aa47c181204152361dd83b100da4422a45c06b032d52260339264a90f0cf42015485813e07d2a41c27b04e22eb2a40c0bb044607b497f93dd22bd51562849454a8ff16bc0f6868ea8630974134827b28e650c4610547d8cc251ee29387b0a8f3041409c547782223702a3ac6890ac551ce13b827b164951c6134913898fb31f4622546f818e037263ec2df18f9468e21191a2a8db02ac9ac54398c5a50e2a35cc45059230c2a34c1ed25b1512e266944aa8cf518c351546581760882a31c66122bd5186180935b11822324174945f8f960c72a2ec28502c6503415652b3808e4acaa2dc0c7047151660b18285281a0acaa2bc4f30805515608280bb02714da63119368a8a71334082944aa8a305ac0f1544f850a502aa18c1632861513619f858ea8970cf4235544982d6158aa23cd3f05923392a22c2f50445510e1528222a8831b844374db3860236cc46487cb063a0c2c672543f8c4a4182a1ec225044607a41454db38dba1c346d98792a8770a0499882ef284150e60558206a86f04cc1564db38a0a36caa1ac16303c550ce1408171286307a410f542f81564e72a16c67f0d06158a8a3c783228d12de1ba84b69e3b169478e537b865a4dea897c579225d3ea61bf8fa8a3b70dd48ed43478b120d1a9a2c3152689508e2869422a83f0a04a0f54138a2e504a92fc59324bd4f6e02d93daa197148486552f983624be296dc57f25b54b0e01c92c2a4fb017493e40e1825e03823dcc12f0f714c3e189930ea7f701b49fd52e18076))) (q (q (ReplayFast.packedGroup 6 0xbea404c16f05691eae79d81b91ff9181633a85212a4243143d541cd82de040415641838f2252040c181cb039a1e4414281630342097445d8d3917da34fc33289e113ba07dc14e8c99220640c4404877b0c0a021467d84cb1a5e1cd40888ffb00ea547a302cf611eca3ccc7ab8f690ada16cc34685970e5e051c30293bc90132fb418a817f0e461e944688d1910125482818d38719313fde7fa84b5823e3d7a0c1c79102c654c469d8ff7050a12d43c88d3917da199464c831102c609740c188cb83be3cec2de82bb11961e920c1c285096a1e843c88d3917da1994a988c9903ae060c34890ab057640c20c1cd3917da199464c8163034207dc14e9537202240c4850856d028e0ae40c187e91ff221eca8d92a90922126c2e9909b06f2420aa9bc7a10d2112d6a9884b49fef01f404281df0bee33ea7b6c0b51ed912d63c88d3f17da34ec97f87451a5e32640b181111fee077c25a85f72a6b021467d4ff782c606840fb829d03ae3fdca99d51b25513fde7f381831fed4aa603481169fef457c9328ff71fc2019c2b681470fd221ec2e98371011a003c95444b583be17dc3b78cfb096a3d7aa98c79105a23262a97c03d0439473e03a91ceaa1705c498a54c780ce0512926c069249952a60088116a8af1e4469e542180d60672994c789298d3db609980af265e0ab23d7d0d5015e1eba6d9d4330c7250820cfc1e303b601ac0cf47918f225462464c3192a151e466d9830f29520c047b68add0f2223243e5831d04f653523c8c27f02c607a43c8810528ad373e16e88f89b670a741fc94a903d23db456e816304fe087c86a80bb016a45b42bd86550f1615642ad854f0c1617e499490b926620c646e78db2aa5b0cc4227548b83023d2ca459020a9533db418094a918420c3c18e8817217e2b740b1881521765354164936917b20ffc9a280bb09ae54b2a54c29d07f23db4610830129520c7440c87dd05922f64653808528de330aa96c7950f26185c36e94d3219950ee18b90b8a8671914a194f6d9eda0a040f48add02c6087c322863919c253940a681910592268ca1d5457843a087c05d861728ae1e52a95c0b504393db67b69518a19f12b4867410d821a03d43dc55218cea54827b6c30115ba058c1428ce10be653940f1806b1eda23243e5947129df0b245ec4f6d829a0a14a779111020203ec2a98029233a3db2a94d0d52a4f0bd415654798a1a51e2399c72f0e6649c63dd9270aa4b00340cb5523a6ee440c0cb807509455486063823aaa3f546c08b4add85ba0b2456e551da3261bca45dc527063622eaa8dc29501c60ab2a8cc2c919c5545e1808792aa2b1c1ca1455138c92503a9b2c72926c93db605790d4888b11147b6551180fa078aa87c5af0ead50ee9a786fb28755116a2282acaa1b058c14282249b9f09ec6e7550b8d121a1ca634d818c4e3602a84c70b02d60ad2a76c64b044950068af867d28014df69be82ff0ffa53b204ad0d30129541e0b482acaa0b05a415a550386321a2412985b728f536c618c852721a6158ca35868904b522ee45d8db128f55406323879ca637148498d54ff8bee1df2994c2ef05ea4ca2a7ec48929f7139c279840aa9f30544997479184fe1e42a7bc2ef055953d63c581ed05f553ce0b8870b055d53c633086c0a9df0a143c8c1630f21531605d94c4a9db205c18e54eb8e464bfaa74c1710e160ad2a73c35308291e4615682b5281a1b743c854e58be60a140b181daa9c7031c68c54d1852a42e2a35c0cd29a1373681482b91fe520061fc944728d63734a0e8800a94f4d6c983d3070f59521e080939090032dec5f688011a16326418d89df13c652042fa915f0cfa1a041688d3b2292500431b870b02d65132a40cc9928630b345784dcd9b9a50c2a39c1db00d6078aa18cc9928624e1e1688d3aa547107432586bc90db107495147af816a00a21fcd44728d60fe43d7947310d94bb60438028964b1b743c94abd867a4eaa436cce106361e1c8af867d10da007c14a92ec90db4bfc3a2831b0a4e457c6d886810cc245242f8878721ba2cfca548301270e152c385877d099a10fca409487294e076ca6b886d157a031c0f38239100e1ff4a1c8b250c6e456aa53c2870d5a077c1d2858ea90f2cfc0b58587050e456c59294d70c5a02ac7be54818e1604dc09984f9056a452c1f7816b050e456aa39cce128630c6c3c390dd0a4e45248af867d0d0251cca18870b2802009c9c35473863645243c390dd05ea0a549c3870b02e24a74a365387a5fe1d148af86810cfa0c6c2939199270e045c0a2546d8c8a05c41115387a2be1a0433e94012332529a99cc13701764e1a8ffc0750335436607d81010051338616f82c919c13736140868528f6149c18c878703d242e487390dd26720a5c2db819d21aa50349a7813721a535fe2849486975f0cf420347918c2e1e423d7c3f9283a511a3d6c5070c5a51b21fcd46b288e43641fc915f18420c0497f94a9063a205c85f8dcd26d21eb414492e1175d1eb63c387af1b9a3084a7194730f5e1eb42d78dcd052e0a2c0b1878721ba0c0461094a9063a205c85f936929ca1b7415a8787020a35fca4085110c1619448ff4d7f9afe50246b654e58516058c610830129520c7440b90bf0f22185ca408301184252a418e8817217e4da41ff54e3860252a418e8817217e4da41ff85110176) (ReplayFast.packedGroup 6 0x8e4022829d29ae51ac12b93a904aa0794014818f00ea01aca6e952f258e4ad40a285490d8213bc292840b0eae107c40091b7161a09bc4608cb71aea020c0c143f78472535439e80450e161bec1fb868329c6248aa83c73d0ac653be4ef82c91341538e4d1873d0ac607c44ef82711d510fde11c94d50e7a01141fb54d796260404a6b43f787ee268e4f183fb8592268a1fbcb130df61c2c2b185d90d7e1b1432e83fb07ee4ca409c94d781f651ac9d48255032a00a2a6ac31704712c4e0a7814d04a52c3658994a7161952cea3c810508a5529604381e0a90f0ab41ff8178a8af161c32b54478322095239ec78b0e7950fe21a84c70a120cf423252eb9f5a01d412851338f1252927d6c25704a216cc0ce4f7b8a1244ca04fc09f25d53d0686e80948f3b3d047d680d11ef502562899385012a182c8af463b8a1e1e7431d80948dbf1b7c3dd5439a872040401e8138a8733e7c04653298a22521a908d215242204e2301c6cf0c061c5a97bc1012a0d46dea6b8b7a981b0af40964c0585fe0c725d0c5f7011929de5d08a7697f304444294a23a1a614445114b3f8e1a1d52403c70d0a1a54c2229c3ff25ee0ab2176c33108a508e617687870472144c9c2831b22be43743058094847346dca8c82ed008a2cfc8db82390512457c97f85af29ae47d436ad43f29a908e68db82ed0f0e1e840228b3f053a149c18d915f25fe19f43409329117654641fc82390a221b5456e85e902d6077c7cf9487011908e61fc823887ff0ab42c582b084732fe40f3830d0cc20ffc602823887ff0bfc40387fd28720ffa602c2c929652fe66068c0517f21eb40558085107e1f7c06f5329808a535a8dbc2ed008a2cfc8db915f25fe16bc1448b7b23ea34f4a1f8d38a36f34f40228b7b17da079c17687a1167e0a7440094e322be54d468c866128de1f64402945704710bb617690cda19a4ca4a1451b5827e46da866d0cd28510bb6a2394ef236a011459f82ed2196330e1648cc2a36b53bc0228b3f236a0bb2a9bc077022d0bb618a8b7b05da2ec2a94c315018e19d429083bf101946d68658d1882b70c1c10391b502b50bb689c82ed102953bea778bec967f2cfca948beca68752c42829342a89304143aa82b5052e5122a98c105218554be157858729b9431e29090c6aa3f143ca8f552984d209845bd551f8c8e1e7aa81c58721d152c6187831ca1871324861548980ce022aa40c757092251ce2928144a8af0c4464c54378a3a4404427841709c212029e3c6b10ef94e2e2f992c6912b225418e5387860e4d748da9438972f16d43a742eda1764c6c5cb42b7856e0bb2936c4f509d6119a022c04524da50a29b2c0af043251cc014526d808a49b4994c70719c14c6629390d2a4db0114866c70720611ede2d387b69ff319249c24fc5818e036a7d3c1e904fe087a7cec521263121f6443887c9f37065412d4f2d80ce01ac1284db385ea0a9c10f48cb95ba520204ac78525fe457c29385af012923260b7952a917b154c2ac868a8f4b05bca9747918b5a17ea302c017032d01160228317008a0c6c3028791008a1e9481882ef02c60ab49988d3f17da278c17894f30df604f409990d504460a140e593c71a7219947b2811f1ff11e963c894808c0b1e4464c93870c0a058c3c89457008a0bc41848d3f11920bbc156828526621b745f68d3919321e940ef866504ba17dca9a88ca8f4b2fb41428d390cca03c40eb8133020a433469286170a0a1e3c45e88c3217621349b287a50f5234ec39184dd27161dea302c8c904ba1e4469f8bed008a0c245788141027a32640c08d19018e181415e8f9a91931e440228c99027a050417882ef1192058ca1b90d491932fb457882671f391ebe21d87410df6537a0c1c73502223cb2022c7910306011499488c90f0e277c4f18fc52172063c3d748c98f224ca44ef89e3030632644648db3286123263c88c99270e4ca40c181e90f2234fc64c83131a72232412b8045286216cc4ef89e303d2058c0c7821f0c161ebca79926c9193060c3c88d190cc65222022c18303d24ca412890e70f22277c4f180cd019652c43c388c929a205c4a35821f043a01142c18fa6a9631e440c1932921ce07a412886611a7e52241898c98a913346429080bf13be278c98c83bf1a16531408080fb28d54ef61d68092a6531e4464c818304fe50c26d9c1e902c636cc10f526da65246427e2c1e92a060674a58807524c93e7e03494888f5f0bd414a87ae9edb3d2c7e781191fd53c7e13381811e6933ee0688f8083071e445f68c990622060c7b68f1f02c605fc45d8cfb1a7e078c2d6911100e201d40a285251a3234bc06387350c0a09b469c85f30ea23f1278fd51f17da2bc4133819926e216b4a718f1e9edb1e4464c879117da060c936816303b233ee9de879113be278c7b68067010e01b4034814519f6149468c8d2f018e0d4c0888f9e9edb058c7b6526d8f2250c27cecd19018e3e727b6cf6d21aa0bd49364fafaa4206fc6ff4f1f9f5e3c7aa90cdef03863a7aa8fc06b2a3d3ebe0e18fae8f6f16a43db4fa7856a0ac40b7932e9f3b3e7415c8fa6aa3f4854908808b02de0ab417a821ca77b058c01f803d2a51431685d87a4a1573c0c0dd8e7ca1433c0c0e18e08a1070bec27b80a29ff73c940e18fbc9ed316a43a7443f887e13e24eec7ab036206bc7b048d1854a)) (q (ReplayFast.packedGroup 6 0x54644f14d3b8636096408b4239a8ee337a106cc67047209fc02292ff22be16bc18d85270f0e34ec932820d2a724f748fa8613044554e697f8787063609fc10582fb28c24c12106c0bb229604dc10684f901da4c1269dcc6725fe08e413f915f063601149c9953898fb34ec63e423998ce0a2497f831b0a4e457c1238145008a4e4c11c553b8e7e48048cc8025022d54e6a7a93dca927434ca4984f8a987193c38187988c771e1c86e863aa72703a4982c6d705353d1e29080c72985360628584649a7f480c3f34d398bbe0eda661c2fd2169320628680b5272531fe09c92f10439200629291d282eb4c140bb8721233e05d44004c7b84664082633c04518ce34fc6404bb1809608720adc15b1b022ec2633cd3918ce0c3c63d827b270a185c9a98cc298cf34e40228c7b04f63d1c63f830118cd31ee0228c7aaa6b0b54618553184320a22a8cc3012299541e1808794aa071d0421d849ca9c71b743b954d98e821d1c9a74d39808a34e28c0c5b52301535e020916ea9ab03e49c454c98c965192a61c675265552a6266841ea4a704949c44d399e8e31125d6c1cf0ef52e2e871925282b7056c3118b8a82b7056c5d64c2182ce08725f6cc211a722fb2a52c42520a1520e0b38224a8b71424205945b081152060b381daa8eb02841e75461803e0064067516d8e8a45b2a2dc33d084946a68d48468a873142427c83ed08d950c630b82248da71b4c38c53879f7241449aec0d51eb52e865d081d8a6874144983cf8901ae3d6a976cf5b25c33f5408c8ff285331e2414c82faa59b15542ad868aa58f1574013829a9b2f147c2908d96a57b0c149b4487d90fa18c2866c14b029a076a69ccc2104da34e263dd0cd18f5487e08f80dca36f033c0a2516d8992474a885c3eb08c9418628790609a770b5416d8d3a9a7f0b5469f50cd85aa34e2633cc4518ce31ea858c6cf0e9d418632687030f3d40c62d585629f63199c20b4f7d8bee07827a3c2c305aa326221bc439086e0a6a04fc24d013d360e330945a847716040bd423784760ba411b4baf883a2eba6bec17309e645722c7c3430b1d1c2638486f9194d35d6384877c9adb1ac48af4d3d86264cca633d0b518cd346633094ba9a17013c95e4ce58afa1c62671c7090ac53386110821f008e4b3237ac32f06521192378c6f50a6e1bc2666c30f266532de17f8202994f1a1ca3a4af195e252a405e4045a19a01125bdc2ff040d2d9e7db8f8701a23d62586c13308a52bc600b800d01792b76389850b0f3d2a2601e91e294ef021406e48018a12102c279846c8e8713b40a243f98c4a3c221fbc1b11e7508e63c3921f22bd056e3168d7c808b20041fb815b0472011414e88cb05062a243a18c99010a329c53b83f89513056c4658743193209740228b6728c232dc288823905060a7453b8ce507f250e42128f5a94ef337c5b386250602097418794b1102a205c85d90bf14ee1e5426b85050f4e333439181050eea074c15a474382b6232c1648239062e278c4ef8a891a7e1e1c8a4825925fe457c3a18245048e0904343926505f6158c14a85ed02d64aa40ef4a8984720a0c69c804516f6189412e831326a6346251cc1ef016249a2491c0bd027123062c0857d05691b56a418b7b04ea34e20f2c5570a9e1d4a0c1c4c7086a05ce19e910a82b72004a6a817302b62304022823903ca520c17a829d0daa518432d8add2652060c12b950321d24b842bd916c8307050c0c148c1808a46da0f2c29505ea05445bd8c991a72189413a89e3053a418416882cd0cb634ec57883d1265251ac12b950321d24b842f6916c82b705cca6a8239008a1cf40ad948303ca0abc8db94570da90796022948304721cf41fd94d882b72dec4f189df193234e4312827502b6079415882af020203ec099950328d63df47508fb101a20b3417d904b1e8e2bc40f792ed084907965bd8d3904ea32644f1873d07f63a8416882fb1a76092c38586fb203a541c15d85af2151056e4ef89e302b60ac408080fb28d64ea401494c12861056e5bd8d3904ea18944ef89e30e7a1b741fd8ea1059a0b4417d8af11a7607940f792f729822cfc9c380291a4a342c07d85050a22530c0ad43fb8b06195a0b9c801047250740b94183852a0bdc0a883d12652288ca354173830653544918a3907ee0a5414b815111820fec11c8683052a0a5c0a88172918308e434189e302e750b42f2817328d623020b9c10102e60ad251cc92303060a5417b82f502a2535411c804504ae050c8db823904ae011451c8271151251aca308a229513040415a816915b928e612b8b7b13c63464a359329294e342a491c3f70472060c14b8151008a1c2c4918661285a46dc4f18a8914720c1c138830f0a4242c4a58492383061b7411c82f5052a0bdc0a894d5008a095c0a18923236e2c3451c94a714452c3613883010472095c38686dd28d64ca4a308d83268635b2491c29502a22dec4f18d1928d64ca4685930726b9060e0c1880199c60b2469e41838306507411c418383060fde67090308307535411c804507ee0ac409a813303061a0c8db88010aba152ca714801808a53541fb82b1026a04cc0c1823901f6040459f82af029651ac34188010a921794460d4c929021df2400c683055e052c39e94dd0ac617cc3d791330efa07bc12584cf294a00a20c1c9a3055e052c15880fb0202) (q (ReplayFast.packedGroup 6 0xec15082788de356acad483811e663d9c01d82d304f31bc48c9816082af56fc13c85ed0bca16040fb90652b9a0a34ae495bf0bda15fc2bd85eb0aca1dac3b7875902ae415481d8373034a410c87d901c82af055c0aa862703fe3cf4412904f0f7e40da79ec1b91e7a3d243dfc33b0f7e1bc2412cf7906763dfc412905711461bc27bccf79034a00f493b90149eff0dcc19d882511461bc482293fb1efd573613c828d20054aae0369126a0274014809844720154196adf82790bda15fc2f2876b0ede4aac82d9065088e40f2ae5c57b270957262f585ed2b92323c1668ae6ab930b2416e8ad6ab8f0694a10902aab8b568c7af55c380d6488aadfc5e50bda56fc16495c185ba2b7aadfcaf3059a326aadec509081551de28d9477269940968128373204556ee212908aab730f640ff8b4cab6f56a4ad584471ece06e480955abab563d4aadac1a51e65567e27984e908c9429eacf90a6ab6717ac049503380760694ad990330fde111c895833aab6705840d282a1206556c69da81a5204956be28d9576ab5b142423255ab837240128bdd00920e2424c817803b088e45ec19d502fa0120a84849500fa01e069481755a9a01606e47af55a782563d4c1b995a582463d5c9168f2eab470ddcad0c11f210248b47fa50f5a1ea0ceaacfd099088e41e2aced1930de1566e0428f5ea76b401c1b99004a71313f428b87c5271148ce9da86550f1648caaccc2731809565e28d83010a5e217c43090bb217e4d34a71c7930e46538aacad425282e218485f875f2a2d564e18082730c4a4cfc60255918e0e1e7aac7c663215e5636351889710c9562e323914eab1313142984bf997f24c3a387d04b103505de0bb815520111936326870f0f3d12c628b84b10a594d469a486ed26a140e618a9416a06b40e41c1837d2069462e18b918a896f016c25b54538e1a514a6cbc51b1b2d4c6e18a931a9057019441552a780de4a9a8f4c5e123d14f9e28093e6aa17130c25e8cf6a66b0c4c5e652938afa542a1b6c51b266a14b2083c48f06d9039e38686f5020e4a4c073846aab0f0c3c186830b17c1561626184bd15f9560e1838792ab0316d43ab5267829a499aabfc45b05613c663ce80d501a63c621b6c07706d955f62dc8562a92f11a4233871500920d2aa4ac40129294106889849c961713fc27e8b0aa07340e41bb9040a0a7525c92f4f5d9eba414c0e18f429e8b146c8a84f3f9e8a3cf41ba8f3eaaf715141b6557989e613a42345477a8ee234aabbd4150a5d4cd699a885eaaeb09845c155738a364d32ab8c26904e22d12ab7c2ef055d55b628d830f22a1559e0a59566aad70ed4194833f0ac5548618791469f5f3ebca90556985ea52eaaafc011052a03fca43528588724a122b9c2970ae53ebe0de8faea0375484aaf4f399e72406a3f5c51b0a5d18be3f5862eaacb1d3c253507faaca41cc1bb907eaacf053c10f556586fa0e0c834556389fe13f46834c0189fe13f4600555f9d3237bc74f955f1d2d558628084fd14b952c618094b0aabf016c8ed505fa1b253e482f4f5d837a06fc7ae555d826a434c86c555b8afa1604157555989fa4e82aabc50109fa34aaaaac7290e6a34caaa9c4bd0966348aaa8d0f70f25553e27f84fd1439553646d827111c9552e9d1879ea82f146ca0b4f39837e06f40d48f38887f0a5417b8297087d5526a7c82b1055e052c86c55478a22100aa9fc14b2a7d551630b86c0aa870d2c0098562a50b0a549425541a56a11b2610c715055d15ce380857288b3131425984c31ab1115622c845497db30845f6553f829a076283dd07b210e0df47ac54958b0a52525c2c3d9170954f603692c8aa7704ec0775539898a130c581501baa72406c0e18f34aa7306bc0d88f44aa6b0bfc1808928aa5709845f552d385962cd2553caa725a5546628084ff1a21529608f8f58a65f437499782faa8ef211c29752d3a5a6099c1308aaca5a72cdc1378ab6912b0c0444a9516a58f06b498152a5898a12f4694523981564e626b8c50109fe13f46b8505f827200a427380eea097211c2984f418966131425e8dac954f09c41348277154d0e1e2618085070d338e25984c51a6531f659b830717e5319e00b92a498432bdc1838aac97db2bd4576931315ed1be637c8ce28c770c6c31d420d841a05120bbd2b502ee1c842034a838a1645643cd4a23826611b2465c57b21d11b5687a92d28497162c38c423982664e3a106d39305f5027e4658045013e31f20b2c1652a55027e63387870636027c86e8045041a149c8af92ff0e7e08e45f681e905f64c1496380ed194e4ce46104239841a0114633915f0472499412790211fd60ae4a9a8c988473319c18d8259013e011453c820d25fe457c2d786610a4e1e1c9c994f505f607a491c8bed144654ec0b385ed03b5056e2868466813f011463e8c6722be092c932809f25fe0c6c12c87870a4e083436a8a79008a0bec98280e501da3fac11c815b0a2204e427c83e920a129e618d87871e81092e6338a79063609643ac804525fe4e4c10686d50342457c2d786610a4e1e1c86e809505f6288c309953b0aca17b40fa822704960dbc82f9021208e1664981869310f2174c1b894a482b7196c0ad8423209529e600b801f1a750836633831b0a4e457c97f8787041a0a2c14681e9048e0bec0a280452725288e5118a8314f2) (ReplayFast.packedGroup 6 0x3b1403287870ad648c455490eb0d2e1d648e88f149eef3ddc7bfc5970b323a0a7bbc78b0f0e3ddc2d7868d0d2e48c47624f779e2a1e1c3b085350d2e1a427b9ce831d023a4c3b08aa89edf01043c5878902960ca42c685630b2216bc7b791551d1a4f047424f6f9ede45547b9920b1da24f047634f73a1524f047734f6fa2aa4a0c7b283a5239a0d2c78383f31dc93d8e7b18e831da6167c8a0923525061da47568ed5239a3b2a7b1cf0f0b2e450434e92350ba2159c2b48ec50eb23d8c03291d70ff220bc16984710ed23d941d284d29ecb3bc49e08edc9ec73a443b491cd1d1120c611588309eaf45d4349923f1d1e48747414f3d9d9e3adc1bb8dfe9e4b15ac2b48ebc9e3b06b403287aa9e3701740d682290f55023e0358041038e023a566c62327cd2aa62b58375236523061529300911316642e9435d80c611ec1ae47ed854648a23d5c599249d14ee18785012b2912d625d84fd284912663329146892f0c1c31293e688c31804ae485a90bf9115e018857106710e561d593d883f3069478e4147a17253d4347403d8ede0dc401e814703f20e540e7902b204a48b40918fe6872b051c1b8876f2b4e571483b42799fc222247ab41f98ede1dac01e814703f209e41b895a7024604a47f692551fa109e63b7876b007a17cc0a381f903420dc41c08373072a48b413c8f57210a07542ba84471f4a00ec96f87ef22560cec1e88420872b1dbc3b5803d028e07e41b88457072a0754ad344578ede1dac01e814703f20dcc1c0908521264aac7b343958ede1dac01e814703f20dcc1ca81231fdd0e563ac876f0ed600f40a381f9088e15d41c081a108ae00ec15092df02461f9c3f68ff31e5e1a4c451839503ae1bcc7d08feb0a7649f222bc3710b52497479941f986e241dc84e908b2b8a06840ea81d72016416c01d92df0fce1a4c0fc922d2102169493e813b1f7507e696f87e70d263fd443982b900c242040c28395045212620a3c14706e21dbc0fc87ab0086422c091916f1fe507e63b7814706e248b47f99287024612d20a3c329007a17cc1b881570b524b940a3839508ae07e4179878905f21e2c71c93f50ac6550c787814b029a0fcc1118e7d1d2a096c78481ff0466242a0fcc371028e07e40a383710b524fda22bd2e50ede3e341b88147245a048c7b741f983f2055c3b585a9069a0d2c1f883e5235a23020fcc4972641051e972803d03420dc40ab876b0ede07e422b804303aa075c9e084611f2a3e147b98f811f223ddc150857703f6051c3f3869310e645bc7b7446188ae00f40eb804306e21dbc554905b02461182554d16f011a019c06984999f76048c7d04461a2de3faa22bc76f02ae0dc4364804d069a0d2c22b846107ca12647af8e09024613e409f8f2e893304ac08f8efb1fea04fc27c41f986e2073c364804d069a0d2c22b846107ca12647af8e09024613e40fc8f2e893304ac08f8efb1fea13e40fcc499116d00f63b781f9007a013402186c88f573d6c845837b20f91b263648f5f02523c9a364c12b024a3f5a235c7ab035e56d201ec1f9001a16a41b8876f007a446413cc27920f900f60fc81570b520dc42fe876b0ede1ad435d86c9007e00f4020846b056a089456690fb1f4a3c940da8aa8959b07e4364803d02ae16a41b885fd0d761ad402082250ed600fc15a876f08d6003478d8fa51efe3c94554caa9053e0a847ee4aa9959a2aa40fd90a69e4b416c823837320793c6e2d491188d9316a41b881f9001a1dbc7f086c922322226836838121011b260ab85a90bfa1abc35d8f57072a3d947a58f25045a48b479791151e7609549eb41f98eb21dbc2d4876b02ae3cf40fc83710d9256847af46c986e2055c3ac876f0b521dac79e81f9025656920fcc3710bfa1a5c7f08329069a0d2c22083d1200a0dec7b38f5b25ca4f1496d86af1e363d8c7a58f6503fa15bc30386311112222c45187c303f23ccc0a5823b02f20a7437982210d92527a802cfe11ebe422c97292db1f1a035c82d4fe19fc23d7c1bb90769fc30dcc1bd8f5284f3422c1a882789f4b4ed48054f7f834a06d481290189ef306948104f4980660a840b04f3d86e2024a460d0c306cd20960e986f08fe7085495a46f1842a52da169c5a5232909e6838837320f9055e2f695b30afe1dbc0ab90770ede055c7af876f0bd65724ad1815782ae5724adf857f0af616042b2876b0eb209e409582d31ece3ccc01d84470542567496f42d38afe04ac7a9427984f23d8c1c0907884f304ac31286231e663d9c7a9844727de00ec87a4157ab9217b42bf85810b521dbc0ab95ab2b520e041b98f33034a1eac7ab80790339055e3b781570bda16042d495c72015055e2f6857f0b0216a40ab9005034a5084811415782ae56fc13c86250c4657242f6857f0b0217ac2b2876b0b521dbc1b9917b284256c48198ffd245a01b49fd839524b6404c7b98fa51fc201848088035057208cc2cf833b0fe6063213cc5ed0af616042d49421201d055e0ab95cb059a327a0abc76f0ed617ac2c0857f2b92572c0ab95b7104a404c16982c7034a09e401f9277204a40aa13cc8c1186d055e3b7876b0b0215fcae481570aca1d64378876f0ed617acae495cb02ae1d64412857f0b02159413c93b51e7a00fc93b81a520493cf62bf88c108d60b4c63948258bd64ac23dfc03b02c109e68059077213a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd474982b91ce906160c28dfd1d960ddc75a4185830a37cc1bd8eac830b0dcc1c08df680bb1e2c3c484f10f0e16a43ab874f0ac61dbc9db40018342071c0e8800106e2328c02e81852612229c17982f90f1213c43c384f51efe127c71487510eae1d642d7825311023a647418e651da63b2c15c822b17ae12bc5ec488186f23a2474e8ef31eca3e4434e85671101229e1b891c71c6e3e04244845d114e3e8473248a7a38e38dc22e91cd1c46229c3b38e53023639ca453c5af114e38fc08d8e5e914f3dfc7f3869310f2229a7f3cf911cba046c71e4f9180ca21cc72f91d71ce138de76c83751d89388622f8716914f38842e7418580ba328c000837103a2071c0ea81a109e213d40c28f7f094e38dc4538f911db20dc41ba8e631d02483415c847b0ec21fdc08d84cf10e2390c39d845f0d963af27c8ced706ea3afa453c4f109ea129c24491cd088211744538e7502363952453c2f705623dfc4538e5d1d0638f474882bd08f60a8c61748a78ec20aec7c88e731c7639942b482a30d96229c8f64f918ec248343fb88711f2211ec7d0c11b1c893e4615d87850236336c617873b0dc6394a71bc4f109ea129c7bf83711c5238dc76584891d06399476b8769057211dc08d8cd91c8a118c3bc4f778b1a49fa7b1c7611e2938de1bc8e891d3a3bdc7b280650ec2466c2b3869f110138a6714837506f23ad2714cecb06fe3ab2711c5670ad23c9477293c11e0d388634e8f0e994707547814185800201b41b892be80bf1e2c3c38fa080bb00041b894d680030754000805f00ba3b3a02fc00103aa06847c88693038e3a2c0e88e9f00be39b48ba878700ca169498182d323ae49f41138e3708e2122c77f405d800207540d08f910d26071c74581d11d3e017c73687890f0e0614717805d24fa466c2c88fed1e0106160ea81c703a2000474f81a11f221a4c745805f027639b202fc78b0f0e018496882b923ae16440c28f771dfd00067c891750d2607440e381a11946000402f8599247e388c968878909e21e1c27a8e2100ce38a473a8f631cca127c032875723ae16bc7384f638b6a399c1cb836a9c5339a427884f50e460aec90584a1030e3994115928b1ce1388e91f85991c4638847148e75057647b40c38e6504560e6497e8e709c531e1c8e38e6500ca4c0c16991d7044e11c42458e709c471664968405f838e00040d081d11f22328c8ba80410f121e1c72e805f1efe3a0c23a806310ea3a241ad8e9308e21d5c2d78f571c46019c74283ab0119017e00081c71cba010402f806d0732023202fc1231d1100060d081c703a23e446518f6310f6208c00085910b323f9c7bf40018342071c0e88f9119461a4c3c487870002017c91f8e371c523fbe2da8fed89361d5a714d17503421a4c8eb923f09ee1e2427884eb0f0e13d471487570b5e04ec8984e2988e20d6c09d8e289c6f06847c88693233604ec71b405f800206840e381d11f22328c02f8fef1fda3e563c582f905e61e1c2d78f950d293fbe7ab90129fdb071c7418f9122ea3a4c8f38e8929ae0eac742405f838e06840e88f9119463d8c43d88230082017c74987611fce3fbc71e8fed1d020e44794848f02523a227f6d2451fda3a227f7c0691e460d7c0464fe7838e0cac020878b0f1213ac27a814b1f02158c740858b02d63a4442a8e3d1e46038c247929080bf3f9c91640018342071c0e88f9119463d8c43d88230d261e2c27b84f109d6052c0008fef00be0cac2da91c723023e042c590111d123a048c18e90a02348fc09d8e2d1c4e460c71a405f8342071c0e88f9119461a4c02f813b2021017e0e38e8300be404e09d8e229fdf06840e381d11f22328c3498fef02764044741805f1c45404691f80651c51403e265849ca00b3a140328ec69fdf04ec7f781a1038e07447c88ca30d260104802923f057638da802ce85072e45ba7f7c2f3038e06840e88f9119461a4c3c582f90f0e04ec1288fef200a48fc1158fa11c6540163c587871c4608b47d08e8e9fdf06840c38bcf1fcf0e5c7424fa18b621a52651c6931cfe16649068e5f1f4221ec4118fe71d4e0aec8cd91ed030e017474c8e2519463fb61cc926e99473a9c3b087871d3a3fb474b839127a232bc751867519453fb60008041248a44748c18e3f08823a9415591a69fcf1a4c9068e5f22ea3f9c74c922d072e3a6a7f3d20d1cbe1e1c98182d3044e11c42458ea3119a3e9609d8e249f43483472f85990f0e3e949418ea71d4a3e8474e876d1fc312443a84f9183a2071c0ea81a10f0a208443c8f911d3e39fc2cc92831d4a162c7d28ea71f423a748e6876d1d2e43fc2b584410672117c01c8e3e9f43166497c87691d2e47747d08ea09f4b16643b085d323ba15ac7508e971f434f0474d4f95827609427c8c1d50342071c43c8f631e053e162d786949f031e2c3c4814b065216342b14f77844e1a527b1c0410f1613dc3c484f109d6052c7b1832b1ede16348c085630b2216c48aa92831eee1da43b08ef7239a3c427bbd1411e0a4fa47714f6f86561e2c27b878909e213ac0a58f6f2302158c2c885b11eee3aec75f876122813dde2b592350ba61d847864f739e0a48d475c4f6f8b0e162c7b785991d1a3a4434f91fc9edf45549418f069ec71e2c3c38f631ede3dfc7bb82271f023a047b992310b5e49227c0ced9258e1fe441782d308e2) (ReplayFast.packedGroup 6 0x1bc7164fe79f42118c7f34fed8a6e32bc7d084f709e213ac27a812b0266506a7f3c58d0f121e1438f82ab1f4304ac0928e4a995f32bc74a4f65824a38f2657c53705463e042c680570f121e147b285af092232bc22d8e538eda1c5a657cf810b2206847d08caf06fa2334729928310f24a9c0928e1e9ca704947294fa186fa038c22e8489073a3b8c77288cd0ad21d9c7158f9180de20aa7b2c2a30a6e0d447c080010b7a07842dd8f1506fa016c3c390eb22c6159c2b486971c461a44783827f27022ffa29bc0011c110a8e7c085910b1a0ca400085bd03c206843c584f709e213ac3c3814b0a6e37b46fb8149230216c47038e030ec20aec71b82a31bfa3d947c88e2319d6380411888790d26061c33a8cc49f23000414293811eef04a46f44f659c0e16f40d087871c0a1de42b486cb19ce26bc67785cf050621ec5ee866b10dd0a8e00082f71eee0e346f4848908b6381415882a3233e0a1461945379db200042de81e10a6e1634194878b09ee13c4275814b23023a5478a8059010a458a780c12b1d1139960958eca9947116c76a45379f020cc434b8e2319463a0c76880590ace1a6476985af1dae43ac1b88385091214dc22e81251c89328e7c0858d06521e2c27b84f109d6052c8c085b119463c3434c90a899473e042d8833119463c14747856700b243ac1c285371eee32be0928e5099471a640958ef11eee2ffe0928e4e97f72ffc3318bfa8bbb1e1c45e435d805a159c9dd405d87b20cda02bc05d03a6015c1ae8e2900ba015c1ae8ca3195e177471187610b2a0d740d091f90d2621e41188e748bbb1d841ae81a10d2e399429a837107063b14244811f0bb93a367428e811d064f947464e6590f21a4c8fc8cae9947015c02e835d0342328c08f8e710d66399a651cca31c4639942b38e75823e39ba732c7610b2a173c43c86931cea47e47328e8e9ceb32bc726c05921d5328e3b085950d2e388c7268e8d1cba3a3c2b38e650ba621e48ba8875194539961be8ca399463a0a726c6971c461d842ca805923361a4c43c811f1ce239bc8ee837d19463992711c78b0f0a388a651c78b0f0e4fe229bcecb1d6a3bcc2d88f8086bb074c00081a11bfe37b46f58761194614dc71b8e030b6237dc43b835d06f237f229bc1a1237e1a4c43c87f710e2018415d87610b3200048b185cf06e214dc2b585690e7637cc70284770912116c6fe4e378f161e1434b86991c02388e10b9456994706848df869310f21664000878b0f121e1c0a58f811be615ac55485cf1bee1a5c19585630b0e380434c868b1c05015e02e81d3000206843c4878700ae328c6ff8ded1bd6381c2cc920d0b6a1a4c7c087570e9e21e46f9848d0eb245946fe4ca3995e08bc2da8ca2845f0164195878b0f121e1c0a58f810ac615942c5822f1c5238dc3ab848d1c4538de73a8f110ece4fca711c59900b21e24278878709ea12843a7875927e6174c7318e731cd2388c43d4e29823e39b2711c823285508be3c48787045e3c0475b875707021234777422f8f121e1c1c283831d7e3ad40c5c48d0ead015e02e81d3000206841178f8100ae3cf40c2818b06fa0e0c756418b80020d746fb405780ae1e243c38e231c5237fc6f68e071be60ae43a7856b0eb2062a714c11f1c471e243c38e6d1cea39947318f7f0eae1d3c238875906b64764554422f800208bc6f68caf823e3972117c001045e16bc7038ca3823e39d2117c00100ae01740e985bb045e0ae473b45dd82560494734845d1c7508be2c881d30002068427884f524761fe4417822f08e2127c2ee8e65023e37da2eec00106b60dc41ae837d1cda3cf408d848908ba39321aec371000237fc6f58375023637cc6f4845d091108be0d0859124761a4c43c854503a600043c587850f0e1d443ac8ed91cee08bc13f82830cae047c6ff8e031c0208c62b386990b9d08be3c387510eb206842c8923b0d2621e40e9825d000239dc11786970462047c6ff8aa906f2173c6f984af1bf2159c02793c31c0108c600081a10a6a047c6ff422f8f0e08bc1b8921704622f6c5f086631e1d08c63c3835d19d6199c118435d8cea08c2117c5dd045e08c608f8e02845f1e1c119822f0462328c1ae8cae994719948638cc48bbb0d745e744af9dde0df46fe435d9e060df4704405d8002068427884f5029607842c0805d095e16442f085dd0bc6169c2d584a71e2a015c17c82f304a62f641ae88a71946490c72e4ca38f0e0aec43b8caf1952267c3328e7097b30be417982530f0e3a647418ed3057608ac4cf435d85f20bcc129878706ba397474782bd08f6267c66e866519ad0d763c3919b05761fe4417835d1ce2267c1158e5e933f2f745eb872717c10d7615d878708f60d7466c8cdd19ae046c3b186631ca2204477948a79db2220676283771c1112be0a5800103c2160402e878b0f1213c427a8f810ac60cac2538881114e1dc42fb84af17b2328c76c899f06ee398c75e847b08dd267e6f582bb08f6267a651ce071dae0ddc75f4bd99bda3a0c1bb8e80914f3a5427884f50656129c3c38f15057626f44cf87271361220619581a1030a12bc2fb84f109ea0cac25388811cba3a0c7448e9308e60af44cf48818656061427884f5094e220473a8e6924163992440c787057226f44cf89b10e4e381c0908ef6895f13c427a832b094e1e1c4ca8a09142a)) (q (ReplayFast.packedGroup 6 0x39d41ae811f1ce50d763b3853510f6208c42a835d023e38ec0998e0e9bbf38f476f8ee51dc2377c3b3869f1c8e14d487788549c7b13ac27a8e2ba24611947154e338d2e1a7c34e8e2f8d163c12715d1a71f41389670685370496015c7568eaf1c3f16e408f812b1cc6448c75a4e0d8a6e092c02b814b0b1a3764763804f1cc91fb636587ec9bbf13ac27a80e325ea4a426ecc78b0f120cacabe4dd78a02565a651c4cb138530a62488836849700041258e08809f015c0e282f7073a013a5ecc3590911013e027848886b31174abf404f88b61174158804e8497092c02b81c91e05092e02b81c503421e2c3c4859706fa092c194858d1f0246442db83591ec622de3c5878523ba14d434b884322823b8c9f88f0490871e2c3c28ea127e23a6a1acc05704963e042db819303221e2c3c4858d065246441be81c510f245d41ac8ea71d4621d490e8fa51cbd0d661be859710f245d49e484710256049408f80d701aa0d644218e6925f6399a421cc67022e033c0718e1e86b3383489a8e0e84970d641be859700b6015c0d0877f108600c425b824b1bc63bd4092811f1ce622dc3ac87611e2212445ec424b80ae068412582ab14f712dc018837d0b2e016c3bf8125023e392c6ec8e3b225239543b088b79552476c43d8879104645d449f93eb2792140c2158451077e1474967424b8b161e243c2824b0e3e1d642208aa921de24fa421c3591d7a04ac092811f1d6a390c731845f223d20de3c487870b6e1d5a1acc37d0b2e015c0d08359250621e48ba93c908e2049408f8e43116e398a1acc1a100ae30a41be859700b6071401884b7127e4fac42a8443194621e48ba93c906b220dc1df851d0a06110402b81c503921dfc08f88431bbe38fc72f87e30096038c42f81090a560112421c11f01ae210c6ec81331bad210e1df851d0a061b743bf84e30f8e433c3918774906f0df42cb805b22ea0d641df93c90a3a11c428184410ad20c8c3bf8767023e210c27187c714f6433c365883694f7134474e483781ae035441b484389a2378241bc3bf0fc61f8441b885f10860f84295932b0c0e29ec3dd4bd98f121e1c5ec4ca38b2e4a0a614c37d0b2e208c43d928297b316dc3a64a118f121e1c5cb499586ea21524acc5b5091a1d323b2cebd0eca3ad249fc56b070647da245ce9b247e475c245404f809e467a245cee31d8e4bf4715404f809e0be424548318ace15a47838ee527ca3b522cfce2510f245d42c683290b32016491d878b09ee13c4275814b0276397c8df81111d4e4f248c08e98813745d42c68e331c364bec973809b1de63b4c901847500de39c20e9ce8b00b23a7c77f91d70ff2035c70c882f0b3e163497d92e71dde3b3c23a81d31cd917763c582f905e61e1c2d892fd04a21a52245d2fb278608820e9ce8b1d3e0be417982531dfe2334717806f01ae47ec70c405780ae3c0c29b800103a6122c2f085a90bc6169c2ee917d19560b2467f465d9852323c61d82c519fd17760a58581026213c427a88a7091217747418ed717b211c424e846f194517761bd804f05f20bdc77d8eed1022116c9e292e5056208848cf448b8296160409881d30a6e1e2c3c48f810ac63b6476283770916177432e85f7132a0aec74a465d83421e1c74a82bb137a26c439382a28bbb068417c82f30f0e3a9c749865d127e17d42ee82531e1a08ac41889590cc6253a49fca1105a2265232ece931d4e0be417985f30bee17741298f0d045624fa245cec506ee13ac27a836f0ed61dbc2fb8465140a3bec2238f1286df1e243c3874e8547481c16941318f161e24195903080af14dc15180010b7a078402b810b03421dfc7f0836f0646165c02d837d091600c42b584b71552476c43d887910fe0494411869322ea47dc19b835b0882140c21583bf0a3a04bc27187e10f8e2184240852b23f238f402580e3008a0422097c12f026237740a487bc89170df402d85971d02197475f848b1c8a14d2245c37d00b6165c3c388790d2645d40c4835b044e11c42458ebb119a04ec713465da3f24624729436f9fc20a8c00085bd03c2015c0d0836f1d023ab402c865d23f21a4c43c8e53070a3abc1b48eb49c471ae47114e538b32458c722d1dd0d2e388c75c465d9d5a1e243c38fef1d7d0dbe7f08057034215ac1c18e531eca1974411887b0ba622247bf836f1d2519760d080571fc2394c7b2865d20261e243c381251f42391424895808cbb15ac0188383066e0f448fb84410342015c7f08e531eca1e2c3c2814b0096038c095810902d6058c32e90151da204cc1ae8e12a02b1e2c27b84f109d60caca9b9181091e3bda7b2c3830ad616542e9887b10f2208c34991f91d063a4403b942b10aa3a2471e848f2269394e1c1856b03421e243c2858b1ca616542e9887b10f2208c34991f723f2110438f82ab1ec9394e2c583830ad61e2c27b878909e213ac3c2814b1ca60cac2b191810b22174c43d882323ee404c22082ab0e3d394e1c1856b0f121e147418ed7111221ec41191f7025611047298eca9fc30a8c02b87890f0a1e1c3ac87610ece3c4c2c5871704960aac9368fe12027049472a50118f1613dc27884eb1d7e3ab47f3c32b230132be2b58ec4854714dc6578fe705463fb63b487671de90a8e1518537195e3f9c02b8fa101c606847808fed105615a40958ef490570df4095882b01a2) (q (ReplayFast.packedGroup 6 0x170c391849d01ce1d7411d824b1dea1d7c0de8b3116461cd4570424b88420ea40e485c3095e039c2c0875d047613c41a884f50e46127400084730ec606f4591423b89ea13ac23284f106a21c8c24e8e971d3a092c75240e789e20d4427a8723093a1604000878b0f1213ac0a585f10bbe158c8cc8023002a08ec07386f11d2e3a742398a4f0892111c71f92f11d49170e0e48421075212bc2c080010f161e240a585c30be2177c2b186f10e4b04ac74e46f1837a1b7e47e827b11cd170e78a836f8b520dba0e4c421075212bc2c08323000213ac3c284f51c461aec2e1917f0bf61e442c885a90de21d7423288110c0e072442187251d7e3c4477b8e93088e50ac0a48db51b6e1b7c41048438ae215bc75e47258c0e13c41a884f50b5212742c887871df60c8c23991af1b8a371c533882f0e4a216a408c4f509d611942788351093a3c1c75c8ef1049642a20e4c421075213d427585810eba11942578e2300021aec8bf85fb0b521bc42c8879103920c8c30388111d7a3ad47408ebf0ade05248d786cb266d204677d85810d7600042fd859110223c4a418c1af23f120463c28787088e50ac410917527b6198c6b986231b7d1d7600087890f0a4bc493687168de306140008ebb1de63c1478680310ae246bc416882323064b0c300cf0b25e239422e1c1c90d76388c21083a9095e1604000878b0f1213ac0a585df0ac6466401180150476039c30086f10b861d74408808311e120463c28623010624023aec78b0f0e38ba378c0010f0a1e1c5168aa514c6188c75c8ef10892111c72792f11e0d180604188fc8bbb0f64a0d45c38cc6170a2e3cec51df647bc78945c3810623ca210c4af0b8e170c35d81c90841170e000858106b206143c582f90f120bcc0a5808311da158c75485ad04a6170c74a45c7800216041ac8f0e8b8b171433386751ab917166a986651a9d170e1158ab8895f00049de8e088497111c3ae84731b5906161b8824b030a44b42e143598b4e4a020e4c359000213dc2758e230de2102a0c2c24b03920dc40c28489114d0d6600084f709d610149f08402830b092c0e488a7030a0d6400092f1049607241b88f81102216a42e283f5095e1ddc30045c58b8e3b1a0c2c3590b020dc400081850c0217fc2d384af27c252dc10a85c525ca1b0a2e3cdf906f63b722e2c24b0b87072445344af800213dc27584af256a101435a840a830b0d6412581c9000213ac27a85c31a16492c0c245c385ee1c3415844af85f213dc275864b08121aec11043598b86092c0e4837100020bdc79e8dff1d9e342c244837b06b212ba2e1c1c904960dc400082f70b8a37dc1bc83751bfa170c6f945c583920dc400082f707060df41c28ead1d96170e5ec8d0a8a6b0dac896424b86e2000404941c986e2072412580012a790dae00084f709d64f8c3f984088393062c0e48371070a0dac24581c308b5122e245876109e20cac0a584eb0f1613dc2c691811e29122e3ac87890f0e3ad43b089591d7d116e195835100021e2c27b84f109d6052c76292b50b1a342c7c0912d091207dc6ec9181053a16442d883d1088214d42458ee31de63c3422d8f0b0d961bcc44f8693237e0da4738448b9f0216442c680010916173c11886970d3a210c9f18f088917016489683d100024ad40fb887b10f22214349848b0a6f181c34c863089170d4400085371dc24f8c245453789e20cac0a584eb0f1613dc2c6918127ca42a477891bf06d239ba29ace8d1d1e181c34c887d04610dae0e4832b06a20dc43c584f709e213ac0a585650b8e159c2e28dd923023a3476280011a161224418870d08b63bdc1aec2bb15c1092e0e4813106e200046ff8df3256a342c89684890496171c2b385690b8617147008e050c961c34595424b9bf20d740e48df31f0216c470184f10656052c275878b09ee16348c08e071bb237b41b8859100024ad40988dff05f21e1c9f288b90496088444188851c6e1a4c43d81b1000e48ec2e78729120d0d760a581c91be616346ec8ded02923e042d88e0309e20cac275878b09ee4604703859100020dc42448df927ca092c70088870c0e215c3658e0525e2116c6f481291bf9092e7c085b11c0644b41e88001256a07dc2c681311bfe0be49f288b90442380471b920883930cac3c582f909ee1e2427882f309d61e1c0a58321031615ac1c181c91bb246042b185910b62092c029807700e601b41b28deb04b6379c6f68e071c060afc119814917ae2f4c5f0818d0cd21cb4917424b83160e0c1b88e0900024b220e4c18b06fe0e0c1b88001039254f46fc41c98b16161c2a2856b06420dac965805300ee01e40368deb1bda37f47008e051bce16640b68e030c0e08cc0e4804f1c0d07260a486cb057e150c3fd818c838b0004048418b9e0604c60a58581026105b63c587870b62177402bc6b30d15013e3c487870b6a062a000c05702da0dc488a816d0496015c0e480011bee3b3c1c283831d8e3b2c0278eac82db092c76c814b00ae37640b5816d0b16161c2dc8e251c1a14dc0e281c9034213ac27a85351d3e3a947508e9b10aa38ac1ae48558f161e1c34b86990d163a8a29ac14b00ae37640b5816d0b16161c03c85b91c4a383429b81c903421e2c3c38ddf10aa38cc29a48558342015c0e48537029637642c3858b1c1a38942dc807902da05ac6ef8e288a6b) (ReplayFast.packedGroup 6 0xac048859701ce4bc42078759025e12dc8b2924510f237a48ba80410b2e1772097c0e7000600049788e43025e0474731412f81ce000c00092f11c864b040938df281cf02442cb802b000612a40738351030a3c9425787650ba621e48ba84751cc6160409793ff1be5160625484f509d611940c280010b022bf22eec47524ae38ea257c0910056000c25b8597030a12bc2238e050ed204bc8b28e7310f245d423a44af8122000c25484f509d6119401580e7000212a43b4877d163500ae073802b1e05103e2c5875c839338040e08ea08057039c00184a906a200ac1db8185000213dc27581c3036206fc3b48faf1be637b40a48e230392162c97892b324da37a42058de508920f646a541c99be612a41a883b709d613d42328e05088e048c6aa8deb22261de2015c00301ce00ac091812f1cd900ae0158123000500ae01580410002495c0d88e5c825f01040009256805701ac02080010115000e0c28001000600ac048812f1d6a3bdc3b381c9038606c40df8dfd1d123a742db8e2324e6498c7788ef320a638b20e4cde10ad2165c3bf928310f621e4411869322ea26542ee8e4b1bfa07249508e88839348341698e6908e23c8a097c0910056000c0c281c90756103c70485690b2e4a0c43d887910fe208c8ba812f1e29103e0e483ab01ce42821cac40f0fc504be762805b06461dfc08f85dd0062376c614812e8393024407381c9036242843788e948393000c0c280010f0a1e1c5828b0716021404a0b831315ad00ae0488caf00060614000877f0eb621ec43c88230d2645d477d83951bc63af425785dd1c0a00ac739887303923a422eec597006247dc08f93c927b60cdc215851d077e140c428439580060614000814b0b164bc42ee83951d7e390c40883ab024a37ca408d1750d261e2c3c4878711da2c1c2b185b70b5e3a0475d91970cea4c0a1cac00125e2162c0c287890f0a204438b8441067224fc01c839490231db478a408f800213dc27884eb09ea388c047475b9df6165c0c280010f121e14789858b25e217742e987590e2e11047628e5b00720ce44108693024a38240158e7710e6072474a45dd800600040e181b10bba000497886f11c0e37a4894811b1bd51bc600081c8895f070c0d88e05095e3a422eed2b91bd90e5695c8de884772c1457e86ed1591023e77892b30bb9000e00186970b42039c1a8818500023b141ca8eef0ec215ac11d85cd1d1221e48ba88751cd21bc43ad81c3011e37f23adceef0ec21c8c3bd8b028de300042c0d2c1076d0e560488ec5000616042b586970b4206143b0823b0386173443c917510ea0e547044581830a168434b923110f245d443a856b0476160490e8e770b8704ec71c4395800200ac1ca458180023c3c73b8e950d6600ac8e58ea91c12035471c44af8756023a1cac1c91cb908ee03290ea829338047118dee805701041d591c88007000c07381850f161e1c7818f0f1d8a15ac11d8f09029200ac754869f0d221a2c11385b31e3a3a52015c23b1e121e1c871856b030a000401592b31c3a0f649f58821104645d443d8875236639dc1ca84af239e3a52257c1b324ae38221cac78b0f12005402091911c1206cc74a402b800200ac01a81790497085470e423b8ad60614000878b0f0a1e1c9f085871c46195470e8ea907a200d419b88210d26034c71c91cb0d223a5411392c680070244001869d0d321084754400381ce024477d81850002000c0a48d5b16560eac850400381ce1c8c3ba875906a2039c001854501223bec39186610b7616840c280010f161e1436e92f11d8a396c2b580390b9a21ec43c882322ea0cdc43a83d11cee195403a8f0907b238741ca90a114f638220e4c041075649d2048c0e71e05000e073878b0f12052c11d80030ac646641258f030b420c8c0c28787029202442b381c882931c8c7b1409180024bc40738351012205242578e2317fd024600a8090895f00042c0424b8002052c3c4878b0ac600548cc85a101ce0d4419181850f0e092c7818f25039212bc04885819c02388c0a444af8f0e061419185a101ce092c79284af03931a640e48a8d09962832257c00106a2039c125807d029210867118f0882931e1c7d788fd12121a74331901a81230eac048400381ce161c0018f090d323c0a001c0e70b16092c2c385650b4206140018efd0b9a21e48ba8875243a39bc09d8e308007039c11d858b049615942d08323030a000430380031d6e3af42e686cb10f621e443791750292282c47d8875243a3a041d58e631c4e47fc1218fae8007181c073823b0b16092c2b285a10646061400187230eea1e146ad8a8b1ba2131c6da8f031e261b84938424b9e061d6c78940038b16159411d80e7030a000478186070b420c8c3c385cd10f245d44468875243a000c3dd86cb1ce638d4037824b0e5a357433c8b2d0756089c702819b03663a42125cd5727920eac70240038b42173443d882300064fac1e884228477168439180e706a20c8c0c284f109ea3bbc75a849d0ad608ec2c3858b1de23bd434c86070d961d6c2e6887b10de1de4545423b8ad60614000878b09ee1e2427884eb0f0a1e1c27a814b0ac6072477893e11c461954a0d8e9d07a200d434e8337152a29ac41187272535072634c860711b22a5453587270e5a49c2073c421075212bc2c08351000213c43c384f50392)))) (q (q (ReplayFast.packedGroup 6 0x4a472340e780b602440c58edd00063e042c880011a160a740c28ee50ad2039c771812f2506497c0df816d1dc104be02d818500063e040008d0b053a062c76e80911dca15a40738ee305ee0ac42de887b10f222848ba86f30d963b9c2da85b71d8e3a14091915705a6399c74d84711e460ee429a40e78b6216cc2d78ec7200a039c77340918316016c76e80031f021d8c3b48ee70b523b7a02dc12f0122000402d92f103163e847bb412f8002000c1d0809281371da4781409183163bea02dc18b0006016c24483a1073e07040008003256a016c97783f505f20fcc110825d091210741e8838b073e0e840c581f71f02163419481850f161e2427884f5013638146fe8df702921d9c04881b11bda46442db8e030ef212747038e3708e63712048ce050ad21d9c6fe859109e213d4941809110f616bc44285371c05026e001805b25de0fd40c5812b1c2e047c0688e69027638b2048c779093a2c6c59184ab164d016e00181c507160e7c1d080011a160bdc15880ff03163e040c280910b5e16dc02d87f301363fb40978e051bfa37dc7018ded0ad2048c0d888cd1bd63e446f3412f838616dc095811f1dea3b2c7448e171cd215a4415409b8316070202dc0031f0202442db85af038a0e7c1d081851f5e016c0e98dfe80b7000c0e283a1073e3ebc7c080910b6e16bc1c5818b0b2216340c2812f00b622dc94187691de9016e43c869300b63a0c76993b91d31016e43c91750d26000c0c2805b1d4639fc90e859e80b7000c7c08591030a21e402d869303163d5c0e48e8f01ae026a0e4d1d71e0104be7028df71bde380c6f6876700ca445a048c003038a0e2c1cf83a10002342c0c584f109ea44f424e81c1025e02447d78b23081e381c6fe84731bed024612e818b0002000c68581c5073e44f419e838b07421104097840f09e2062c27a849d00063e042c880011a160a743c281491c0a381c6fe8df70ace1b2c19184730de635dc5368dc90122227a0e2c0010316024c0e281c10002024c0c581851c1204ac77a81c30ece1df458141c58002000c049818b1f02061409885a90b5a07240e28ad705922b9a0e4c4f109ea12746f68e071bee37f415d8473194907162d681af1e010706777812b1bfd062e00080031a160bdc776839d17b105b69f18e9a825f1d843b48ef681cf1b2c8f3905d0de5023e2398b2080af131429d4041844e017a001c12f03163bb402b80031db201047044057825e023c77680e70ace015c1c9816d072616f40c280010386071489190fb1ce23a3c56b82bd045d015e0478eed0382015c0958ef2838b16e42da8e8f1c9a3c3202bc78b0f0e16c402b41c1811e3bb400081c10b3216540958e891dee047c8898e68838316f403e8faf01ce159c0c281c1104621ec2e891dd0d3e21542da905883830cac0c2878b0f12052c0958ef30b62158c2c585c6811f3bb407385670b7a061400086070b2607040e281c9011e3a5c6f78faf06420da408f8e5f0e4a1e1c1c9848f160e23a49168aff10de1cb4753408f9dda07040e481c50b26039c34c8567030a00043c28e0906d2208c1eb808f09520e4c0e18b05081a00c401593eb0c5a092c557440d8916116a047c0e70ace000c0c2814b0386174443c8693011e3af42c58dd9202220c4740408f830a00c49f5812b1dea162c04743d79dda039c0e28e0906d206141eb86dd1046171a1ebceed01ce07040e48593038a38241b488230c0e159c0c280010f0a12a41c987670386116c58288e911d6510422b43698b261a642b3818510f6070c2e841c9838a039c0018ead1d3237dc2c986990ace061400082f7038648c443d88230056384c10a8b0d0e41071600180411db10706776812f03820106020806d072e07120e0ceed025e164c07386990ace06140e48df30382174443c869306d2387c7404369845610320e4c369030a09742de8faf246a21e4446887b10463bb4097859301ce1a64303866100020be417984eb09ea115c92383d71bd219ec97884210cf207241c984648843097430b86bf16310da60c2825d0b7a3ebc91a8879111a21ec4118eed025e164c07386990c0e000417c82f306d20f5c33c867b03920e4c6fe881f088e37a49788e0487af089c11592d71bd90da60c2923510f2223443d882306423bb4097859301ce1a643038567000600043bf878700624fac1e983d701aa0da448186790cee1eec59482270456146420a842d25ae37743e4436980020614776812f06d20e4c207c12b1df50da612e82f905e62bec0e4c6610cea44541298ab8825f000c76c40e780063b64000813101ce3bf49f08e231c323a7c06b812f1bfd039e195878b0f12052c07385b10ac6161c784416da22a05b2073c4210296039c1b48dd90b0e44541cb81c886d300041b48e7f036604bc0a44369800206b40e08ded025f0e5ca9e40e781ce000c0c2800105f20bcc0a58eb91d763a5c2c38dd920223a0412987610456445c55c8059072e37ca073c1850296039c7548f730b0e37647b740e79d5221e4349887b10460cac0c280010f1613dc27884eb0296039c78293e10b0e386c6ec9181006a3a3c78691bf1ce20da4779881f23061802073c8790d26039c00090fa81cf0be41798253030a000474a822b081a2ae41cb8e088123186c3dd405d8c3642da001c0031dd900ae01a805c8007061400080030952) (ReplayFast.packedGroup 6 0x1acc0cd866106560ca41eb860b125e27f450a8271081a039a305c5010bf7451c2e6c30f0626263a1ebc3291256284c4fa8271081a0f5c81e43b38ad600ec0db92d483a7074c3b3875f2149074e8568761214506ce0e981b3117a1e1c293860b0b3e0ecc2b0c423211d074e45e81b30b9a15642a581d30cb114d628c852a876714d4548892b0c4e28a2197c32d065256f20d9c1b3117a1e1c37a41b3865e22f44d1808f0ab2154c2a5832b003a0054194868f048a09fc81485fb01161d9484683b51eb606cc476432f917a0ecc2b085590aa6152c04a86550d1e22f42938787065e4ce486d47f3861a0c723e4d58d0a611dfe000821e8ecb0cac194907120fa0dd4846475b93ea548455246f58846149c30543b3865a0ca428880bb0809074e2878656830b143437a408f86360614047825913b5023e3ad818522be198428b85cd00ba12a4293819b0f0e15642a5859f0c16143409b89f51392023c32a88690c46219448b88970d46097413690db127906160e981ab0eb6066c21085270f0e15642a5859f0c161954211822f030a284c4ff8623211108be2a9832b003a0054194948d045e0eca0e9c027003a1d6c33c85cd09f606ac25481d310ca1f7428684cf1a761e1c293860b0636066c1958329028a02fc21183b500fa1d7613d80dc8eb7066c4f482c913551c9618083e28e4312f452a46f18846422a1e9c3d3253d19e63b792fe8c030cb419486af0d52551a0cdc679033516369d384498a5620ec432419b8ac20254300819b0c5e16345138a290b9a143450e84bb2812231c42384488b1b18bc0cd85cd283a457c28686610de214641df852f10be218488090bf082e1b54262858d2812031c4aa458d8b1a2972378ca41148e28c425d851528111b5616489b083570c6c12c419b8daa154c00e80150046173437889d111ce0174288941d019e24f40cd926504ce031c09b92570f3a06ac1d4841e8de3173402e84a913a2146436a88e709f614ac430886510721f744e8825d0a22144c4e489f50f5a245c14094b512791b5633c89ef13a2146426285cd09f604dc28885130a1a14ac4e489f513aa218437290bf294e45e442e89170c2e54344b44679804e00740118527283a0c6c69d91b68cef17d4046462f8a0213fc514460f818e4caa305c51121a5181e284846c8c0314442e645dd88be04e22e6c7872631172e324879886d70cb4194864b06d5171e08494c482b70ca4197815a8b67143c9ab459f8f0a144c869458d928a27542c5c70f28e1160683883d91f11112e0b182b4889314b428c8a18888f0c3ca0b444586e20cac76c8329003a00540468880885b1acc8af436b8a2202ec205436990c242fc9a4431f863e12f452e431f865e1314a118a9880bb017428989f480bb278c288831f00ba12cc4ed405d89ca278c02e89e90a220c7c1b489ef1392188c2ac854b0f1a19541958329065e0dac24e89fd0e46263c83c851b06261e9c46790bf22f2111c28689d486d313144f1431f80ba27a43c685590a96272432a86232131017602e813706d101764f1850d13aa12f421089c30a1a144c28889c913c627d44e88519088a17c43ac83bf13aa1a5c46b84fb0a56218441c884b217e017418f83d922f10c7e210832b063e0ca483983db089a41a42cb86290c3610b4938405d89f6278c21089c30a2627d44e885190a56218441c885f0be21d6428889c9077e1e0428689d50d2e235c195831f06521ba437686e112d2112483983db20d2165c02e85cc889313ec27584e50ac20074011844308961f8caae8e48888b27d44ea89e30a96157419489ef0e2e12ec372936120ea21841ec932286d3144c286836913ea27544f1854b0aba27bc38b84bb0dca3e2a1b4c3290a1a27541b48e111c2a112409a8e0a86d314444e489d1077e278c28c851313ea1e0428689d50842270c27d84e5065204d41b484bd10be3e0c22287e28a6f28b49ad892e8a6b14d4512862d124d14d63118625123111d64e4833313a9108621084748a2b412c46344af804e0054194832f095e04221c0d241089d0dee83f837b070a0e0483540038ae200ec0fd862f000512de1b983791ea1122e382848a895f1434232448b86520cbc6c0447586520cac13c436b8a460daa22dc7232aed115e1b98f5488430dc4206c01d002a02321f9c8610a610f5e195904706ee3d2a1dcc28121b50e7e135913886d70cac19793d28677145419d43698a5e0cee195832f0a2e146428d8a351496132c9e9424b84da172a0e9c1d30a5908be2fb808a83a7146428b8a34839313142598a70838b12f42628a58838312f4531418b897a28120c2c4b3141105b601c8579036a1b5419d41498c16183c12b41318a8a153c32c412f857608ac0c340e7a06a3cfa048c3070c4a14043ca402b8ae200aa047d5630a59016e01d8338800707ec0da9170800313d427887890f1600040c2800306524ad42c68f810316016c76e809101ce110424492ef06d63a6c0978edf037e04c42dc91910b6e3b1c771886d1dce127434e808e826304c4252812b1bf104c674281bf1d8e401490591171dce16bc771412f80b6000c073844125de0dac74d818b1dba3e040c281310b5216b47638ee7252a3a12073c05b03163b740018f8109e213d40738edf026216a424e81230252399c0958e471e4637e2073c05b03163b7400080e725e2)) (q (ReplayFast.packedGroup 6 0x3a540e591e3007e396c15692dc83ab3bb40ea8f0303ae1aec8b984611e2907560008e7d0ada16640ea8efb0ed2174c43d88790fd21a4c8b3920d1cb6495473b41d58b32000473e856d0f121e143c382f703aa396c15691670fce1fa4349887b241a4a0c4448e771e261d647b18491235615143a641d589e20bcc01f916922de531a0e4c1a1000239f40dc81a51c12570c74a41c59d8a3c240008e7d05f213dc2758e1d0446102c0ff8b84838304e42338469009216241f6834a831709ec8a84185811e0b6c16a8af4811f2b1c16f8ad080bb017458b84b31629017625e84ad163d009eaa98026806342247c383d920dd009e69284ad1a5d008e1388c04803b147c3c1842b09fa14a442f90bb109e1e9c3d1847d05d60e5200ac9a3003a008c00a84a9004e06140e2818b095e00c402e9561011e0704187851b0a5e217c85d934d22a21c8c13d872102b717c43bc405d86020bf44c14023802a12a40138185038a023c0e0851b003a017428980230f3e185c390827b26aa056c29784fd1461056e28d885f10ca42ec44b934d02b61c8c9c1415b84f61a9a02ec01d002a071404781c1061e146c0c584a9063e5584180805d2b2e17dc8a882770dbd017600a81c5011e07040c5801d095217c4acb40318a26167c011879f02721494a48822e804f0054254802700620714082815a80631b7400e80150952023c383870d063e0704ab0851b220e545a013c031002a12a425984bd004e167c2458525149d009e01886dd004d00c600a854b0aba072438c85250b3d009e00e802705aa260a013c08f003a1404a8b88c7108e0b24297851b1379007600a84a90eb612cc25e808f13b627544fe88070916061428d896913ea1b741828501220e1e4a00ac015003a0b444c7401d85be005600e80150652009c4f7808f006227d428083b310be42ec222850d00ba14442e384cb011a270c0ea8085083e3d3a222c02713de023c01889f50a020ecc42f90bb0b8e111429290d2888b3bec2228ca28b8f27f44ed930f131d00c604789fd0a36008c298885f217600c432c87a88063023c2e689fc804f009c2e38031153d171e04785c687670ecc29645c7859226f20cdc41d099d009e187802703360dae138870f1809008ea80802283370b244884027804e09ec13b819b0a620dac16488e086d7218485f82c9136e26ac28083012a2e1e5436e861705aa513c4b0419b8a62217c85d8ff90b3e26ac987852514d5009e36a830f004e0dac0cd853110d61f2c18e82fd05920b7447081e904fe25843838163253a43521b5c32f059226da197c30f0a361404392419b8a363fe44a7853110be42ec0cd87a8804f0c3c28d860b065e009c1b683e30cca0bf47fc897a804f009c00a84ff06d6171caa7436b8a36453c30b86490ca61804512432f861e146c3b085010c5e55841b580bb065e2a4430b93268c17182c3b0862f28aa55823b0c30f0a360db41f186750602291a305c51b2a2614c442f90bb0c151d6e26289ee8deb185c9c2465993d227f433189d08c174d1498d8a3c8c0309b418a9326806300c48af45fb8a364d122c0c315093115667d98c7b20c510869cb852a831712a4210818a8aa71b94ac145378a02560a23ad14526c10ece28d83b2881b140429743d79f123d6c0688fb887a70efc19dc3150cea031c7ce432b917e1e520d9c2f90efd066e33286631285039e282842b01f24d42018c9a30062039c27f862f03362722073c6610bf6039a011c027002a008c28995151ff24e340848922833706cc073803103361984195954f2a410cae28d830f0f52234c423853109521314245832a83ab11d44e141c79c420ab2073c1b3033627f419d81b3033600c451684ff038e1984297885f10c2440441c83d720a2292c1df841701ce1b1c30b80d3274d039e33081b3033600c451680e714960efc19d84ff0a5e217c8808417038e0f5c8288861217e1aa41e981e926ba09dc10f81d512110f5e19d81b3033600c451684ff0a5e218485f81c7004e007400a832900461ab484783d30b020a0414282151212499c045846a867706cc0cd83b2838f06cc0cd833b038e0ece28c8a4a838f06cc0cd8031067627f40e386ab07661acc35786610a5e218485f83d307ae0c2c4de43d793fa154c00e93850eb60c043c991510dba4c540b18909033a06fc0d4902c87a714dc9c28aa4867700c40d986ab076619842fd41c7838e00c40d9819b0cc20cec19543b3a70a18ba195ca2713de0cac54f433b83661aac01884c50a62218485f833b139225a427f885d270a27d20e3c1b30d56071c19dd385036600c40cd86610c5e548416a8986865713fca9041c7838e0cac25489f5006218bc0d986af033619844fe851b228e14bc171885f10c242ec85f94e30f450cae4b48031038e18bc0d986af0336198419589f513fa0c1428d852910be218485d90bf0f461e4c39186dd29521dca196c313228d0cae01881c703661aac357854b004e00542ae871f02122754317832b065203e472b8fd11fa63f647ed8e591fba0dd43768443142628a419d83d2838f06cc355938481cf06cc0cd85590aa61a52018c3d10366066c34b85590aa60cac19683290c0214440739547080a1ab4838907d20a242343b285970ad60ecc80493e103424b540188f5b038e1a5481482271e39039e0d9860106d610740d986ab270a) (q (ReplayFast.packedGroup 6 0x1fa402d404f800239f403b8f030ada01bc02780411c1206e478a85950136445476c837d2366047c09288791cee396c8ba80e323e24f2204dc0771e2a026c3ba8f03000239f40208e0903723a540ef883122e61fd41c187e91d8a459c40e8e5a813701dc781806f008238240008e7d0136048c76c8129029a041c6ec90fb22063bec2c181e3048a0a0c1c28f091e1e1a646ad412980de000473e8e0903723a540ef835c824715b40dc802f06fa46cc65582c3255d041e0a6809b00ee3c0c03780411c1216e46ec81070b1239dc76282bd070632aa04dc0771e0601bc0008e7d008238240dc82f71e260abc1508c51186a2b441be8385057a077c76c8efb02fe39da03bc0411c12103c03b8f150ede0dba03bc015009e000473e80411c1206e4017878b05ee13d403b87711e264b7c3f3869310623a540a685ad23d2067203bc015025201bc02080010f161e2417b815d055e314461a897d05760af474a8e770b5a041c2b18ed90afe2202037c75900de0dbc78a875f0ec63c4c0ae8efa80df1d6400087890f0a1e1c17b8f0301361d9c7b18efb1e261d3c3018545025d016e091815e809f0104704804f00ea023a027c01500a6006c3c584f709e213ac74a805b1e2a01bc76c8077009e28448c08e771df6055c3be858905723c0c7d48ec480df016c78a8e95000239f40208e0903721e2c3c385a5030e1fe498192d1044e39dc0378e3904663e1478741879d2a169402d8f15000239f40208e09037200bc3c48787225604ac77d81871e264b7c3f3869326064b4473b806f092238e43ab82330b5e3c3a0c3c7850f0e1db430191e506de1104762893f1e05016e74a8053000239f40208e09037200bc3c5878723361fd43fc87e9105e4b7c789818700de01dc71c8ed900b623348b98f0f1dda077c35793ca830f0104704808f823e39da02dce09235e22048f28efa8083000473e82f909e20bcc27a81c51d5206d4020806700d601b40348e3904a23a5476c8e7704520ae40c38f15094e11ec5eb40418082016c094808e82bb00043c4878505ee0572094c0011cfa1e243c2829d05423c4c3b88ce4811f016c02080011cfa071475481b50f121e1417b8129011e05762be81c719c9023e1b78f1500020bdc78982af011e073c74a875f057630d2094c05b0082000473e81c51d5206d427582f709ea1dc478982af0252488c4578e5b1d8a11b490c4129802a1dbc78a878b05ee13d40e791e9277e3a5202dc0410252048c02d412fa356117c1564123800239f43c2829d05420a7c7898e5b0eda3caa02dcf03008204a48e38ed90b2e000473e856d038a3aa40da8785025e048c8e68ec500760dd40af87ef0fd244ac43d805b066e17448aa844107a21a5c8ea8f0882473c0c0208129238e3b642cb81c51d523c4c3b38122825f3c0c0208129238e3b642cb81c51d521d6409141299e0601040e28f151ec604a43ba815d025d05fe2dc810682bb473476280011cfa3aa40da82f90f121e140bf8e5b007e117c0ae829d0e3e04242c180e31e12087c73b81fb057a0b545ae415d8002057473e417f800239f475481b5053e057689791151db104be78a80011cfa071475481b505ee3a540ed82bb2446396c156829f158904a67818f631e2a000473e81c51d5206d40948e9503b60d72094cf031e2a16547b181c51d52445476c81239dda000473e856d036a048c3f4887b0b9e2aa434f8ec527823c22091c0011cfa459c8b48e5a8083010474a9115002a053477d80011cfa071475481b50f160be43c484f10f0e13d476c8129024604bc24e85b7222646342b181cf0eb21df42c185891e063c2410f8ec503f644bc5af82c116e104be77d8ed90252000473e81c51d5206d441b8f150ec611cc6ac8bad15fd048e77d81231ced04a600a814d0f161e241bc83731e063b142d6857f0ac5010677d80011cfa071475481b5008239dc0948ed9252e07e43fa87e902b904a600a8e7700c20ae43c58789025228442da812f007a055c4c88562825f05fc77d80011cfa3aa40da878b1e06076c3be8fa911be224476241299cee05fc77d80011cfa3aa40da84f109ea3c5425084772386076c56d404182fe3bec0008e7d038a3aa40da80410fee21c4094922d1e2a1d8c2d182bb025e076c3bd8ae0825f00540008e7d036a1e2c3c491c30b5611c439d86cb1e2615f42b189ad1316237c2f9827b134d04a60e28ea91df601043fc882f0fea1fa40008e7d036a3b64094812f1e1e057490e85c282bb000473e837906e63bb47818ec525ca4f0470e815d1e11061e00087890f0e2ad45e7819f007a3da2094cefb09e213d424e8f230252396a097c17f1f2901060008e7d036a010476c85a524fa170a020c0011cfa06d49168f150b460aec097818700823c3a0e2c1c50126075c78181c903963bec1bf91eb1d89072e0e4809303ae3c0c95d8e95038a000473e91691cb6459c3f38693241a39dc8b7801100863b141ba8ed9091e045a0e4c09303ae3c0c95d8e95039207140008e7d05ee0064006806d00d23b6473b837506f221cc7628efb0fea47943f482af22ce396c22e810883933bb40008e7d05f213dc27582f70342072485581a51cb60ab474a829f151201ac9ea8e1d256e3c24111840b2b723b120e2ceed000239f40e581a12156069474a8a8900d64f5495b81c48397000473e82f703aa) (ReplayFast.packedGroup 6 0x53bc12e84ff0ed2037c3ee881910ca09742ae8309063619dc60287eb13f11da605586768cb3271416489968c6f004c00d839b01160e6c3b3814d02961574184831b02821da432c8fa301a218da3b4c8f911ca236c477890505fe13fc7a24767aa9a09dc13789128ecb09a42ac4763861e0c344ab476193ca24e433289f88eb70b244d3474d8a0216e2390c721128228ec2fd8a368e6f1bac37185428d73088c35c821c8e4b05440a582b28e43333498d894c8e3343dc25847098a02545a37cc4c527411b7e280852c8dab140440d8847215e2922357c4bd09151a66a808568875b140444a43a78f0e0c6c86e439b8b3e0e6c4f582d113150e6e34c859f2a7e43340d0814d02960b2416f8a0f0bea0ebc1d3839b075a15a481f901723da0a8c3fa9009209240dc41184ad23c11a66a9f8013003648922d5c513027115a62d589e504ea244a275c56909d519de48982c9121d13ae4ae82d513150ae615c84ea898305340a58f79200508ae3308559045a08ac7d5407789824e82037c14d029601dc0378e7a8cb305340a58f751e2e069c7b846379e62069479a462f8cee43322e3c6552acd16ae138827b1249168e4928a931476432c4a6459f829a004c00d814b174243322bfc705218515f618b89528adf148c8b6456985860b244b2455d8f0a43722a5c6350a961ed427290fc8a970bc487e84e90c2912de3a5854a88af16ac91b40d78f3a3c6479080d71ed50dee1bd907b08ae12dc7a642e384ae2c4c122418d8ca651920a9c51d06a6106204acc9b02a60b8c5ed8317031a21ac04a87cb19d60c3c2ae8ce90f0a144c09c857d00462da22aeccdf02a6063443587cb1936025467582d5186651e466784fd10c242fc1718bdb2a0e52c430b855c831b331466f85190b3d025643090bf1072217c427852705c62f6c18b8c9b19be331428c8153134e025467485012a0e545c2b786dd05be0b5416e8c3315be51e466786e1031a09fc5b487ad19724ca42e28245028a042c2e38cd729d6433a0c6c15328f2333c673861719be14043c0852705c62f6c18b8cc51352269c4d2940b16d21eb465c8511265204e42e28245028a171c791811719ae063403a867903c115760a98c9b04ba09c486d8b68812b269c04a42e399360c3413482e319d20b5416f85a285c7337c2808c9b06020c748a991511036335c28d884719d614c418d8cdf098a096467342018e26533456e41538266337c64d89a70ad204f409d815304ba09a4138827717b62da456f81e9221e531405780b504a2198465c81c9031e13fc08b952101d2468467541539936157409b80a519be326c298886110ca21ac3fe90bf0fba1f2c06f807d010a020c16f82d519522b7c6738c330bee054c602831d16d20c04a1a8ce9043256420a9c133014a337c64d82e905c6545467485012a2e1b7415a815302c608045b44569998a04cc09b80a519be326c28c859f10ca1f743058bdb0c5e0974138827716d22b7ca6281e9197215fc10f81630ad118be0528cdf0a32167c43287dd0266037c306c125023e3f2a305c2691f8918269a485d3a1ee4d822e8d39701b9173e259852c8b9b145c245459f8a6214bc25e859f199d171e9948a3903910d5621e81130941063621584b30a2e14b442f884f0f42089c12292650216045c867847700a601d41aa8737115622d443787fb0c120634743929e8b8b007c00c80148b871d2c3a480588b730c0499f831c8b6f144c08193908b47339ca8a8c328b3f140467484c5271a339a2ccc51b0b2f13f445f93488aff185c66f84ff198a1464297885f10c242ec41c90bf274e541c674859705fe2da42bf8bdb263629e467545978c2e13fc28c852f10c220e49d380ab16d215fc5ed8595861a160e13491508aff029430b85190a5e218485f950719d204e43c283170afb07a417d856928fe09fcae0456985aa30ca2b1c617229d157616a8c3305ba2b7c16f8ce719be12a425e84c3199e32a438694fe8a97148c3d8421384260bea15cc2bd0572407a275cfe905763f8a19cc79b09ca1ecc86e81d6806b00d419c44bfa79e530c87e863d00b112be039911a891713f429644778856145c23f447385ee1e1400082ad0e3d11869108830888b21d423d882680930124a4a834f0b121e7a04ec60d013a0f3a00ac0152a91103e00a94a087b30054aa543b3802a53e21cac01520bd0e1600a932e86fb00545414379802a43621b9c0150df10dbe00a94d886bb0054653432b802a1c22194c01528910c7e00a9364848b0054a35422f802a532a0f8c01503e107ee00a94e083f30054a0041d7802a48020eac015097d073e00a934e83970054a1641c9802a4eba0e3c0152765071600a93a4837300549ca41b7802a18da0dac015274506b600a910c834700548ce419f802a46420c3c01522b1016600a856280530054014402f8b3201642b681b9005e061c91d82d105864abc44441878b3215b40dc802f0fea1a4c3f4887902be0b6c2e9417fa232153c1e7415d8a461d143d8412f80da4982094c5950ad2489a091c45d2275041e280851b282e14b4171955081c7140428d832a813714149a8408f8b5a073ca104077800206dc0d68e7880df06dc0d18e8a80b71a7c78d404f8b8a2fec5fb40418082382403780771e06013c02d8ed9245a023a02dc0011cfa15b40dc802f06fa46cc095887b1df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c3e18189251e45c201bc3bf0a39009630b94f08027004c012826f006d004e01280130981009600980250b3e02f20a6c4ff02970bf4ab640bd802600941cd814b029e087405e81512ace05342aa855f074e3aa486e813d02820c5c3a785590d5641420a8c0130ab6153405d85c6829b004c012839b03ee00da012c025074e2412012c0bd11ca23e411488ff06020c3c01287672ad9009600981f7006e16e430b9566804341c484683831eb5006e0d2902c8027004c392814d004a0084141825d0036054416e890482a300940108283029a0974a58881b108e1e746e7401b860229243d68a368027277c0a6802500420a044898307139a0a0c47280130036052c280879d10c2219485f87dd0f2a022c041939d03fe3cca0a6c025004202f44f882830f55008601280bd00421c945508a8f044e15542a6855f02a24b3452186630afa3c3c0f840218042279404f83a70042069c01283170042053447290dd0d32069474a41a7804a09fc48989f90a36125a010c301013e140401280bd04ba0534009801b062e1c94010827f21ba022c34c8e951c12069cab6890480430c5c2ad854d0026053c00d80210cae1dbca588763152624b41fc83848edf0c042808817217e541c3b786252ada24b23b7c81b108e1e7451d4763a9620b544c24725804a0c5c3c390dc8dab0c0424cc5010c4a4302012c3a7004a02f424c898b137226cc49a89a728e220544d090bb0bf51266012809f059200941d389f90efe279449c83150a021262012c3a7004a02f412e86d513f2255c550876328e2205c85f879f1456141c44a85b90dba185c3b78133026e1c944c2934910ba297c54d90c314ea454c54246d5817a0094142825d029a004c00d86d513e224e447283150f3e271428389df01161fac041914710ca1f7406e82331e751b5605e8025050a1b543d5c2dd11fd1b5601286d50f3f02ec325876e8dab009414286d505ba23ba36ac28504ba52c440d88470a0e1fac6e74025804a1b5449c477f817a27c236ac0250036008414480cf139a1dfc063915f0d663ee2012c0250daa02f44a987ab1281009636a80bd004a24a43d5891a804b02f4a9a825d061a0c7440a88050daa079c3df87d90fd21b5405e953504ba004c0a7801b00421eac5248787063649941c280250f3d1fa6550915f1b06290a3ecc30d063a205485d931b0f5a290a3dfc01b0042033a3d6c5012ad91b5605e8a7f1292248451b90cb150a0c6c36a47ab8a0202f4a9a825d0a3255b48a883090dab02f4a9a825d0026053c00d80210daa1e1c2938385019e0514012879f05aa25d23cfc5010f3e1e7428c886122a242fc186870912621b9c4a8479f928225bc51f830d0dce2252012c01b004a34ea36ac957150a1b5489c479d8a0242ba3bfc9f9139a156c2aa801b004224e434a80cf018e4d2a3b7c14f0296088a3b4c1671f4d1d9628681ad21851d8687d90408eb7519430b93e6846321ec118473382ae35d201ec777007a1df233bc011001a045a030c0610ced18be12f862e88e71e242394477895611da109c001042508c62c982308aef15dc7a446a98d52232a2bfc50b0afd0d5629283548b8b00442e2464d8a1e1932390c5790f7d07ee17881fa813b0fbc04e46b58c7e51a234cc0011cf90c7e05a831e8d1b1ca4399467783624fca32ccc6715e118be186937c8b470bbcab4451d8a3a539a2aec57b252507ee17c81fa84a7148c2e187b28457435c32980bb298a4bc4a1e42298a022bdc28082c915c507760f494c880df0c3426b84db082e203442482e528bd00de2d1825d2ace01bc01b81dd04ba052c0a68013003609a413b88dd0c5e07620eec2690aba253202fc78505f500de12e806f0b46156c2a68013003624e412980bd13e202ec4e2865504ce23940ee808d0bea08ac86e878713f204cc01b8675139900de0a68e951272099c00d814b004208a473e8e391e06396c787805f0ada00dc76c8d3f22e108ae0a083a7061224e4283814d13f2277c12e822b228d094e2d1814f0296097410e41dd829a052c0ee85f50d6a26fc0428f5a80df168c113855b0aaa15340a6814f0abe05440a5825d017a559c10e80bb0caa1a5c18b825304a207c435480411cfa01bc7818e9506e215b409d87ab00c239da31bc31905f5182e18584eb8a32454205ec78521ba0e9c05e814f02960c5ca77860b09d6088c30b863713f224e44f2851b0c0118de1d386370cb20b244dc46598a3618043ad4637859224d2275c317027a050430583a70c6e144c9ab84ea8c6f156c2aa868d029a157c3a793852a6215642ae89e50eca25322acc14d20423fac8338559057e24d2305cff9017915a60688f5a8abb09ec1368938817b0e9c33b86590aba168c18485690fb21f7485d8819017a301449645698ad215742d18309014a18dc05e88d50f96301448d860b121502f600980210ad202f4a8087208c6f292430589568b4709741cd87668ad315a431b855b0aaa05342ae8a79062e0504a8086990d2a242c14485588ad319dc2b486372a02006c01080cf05fe09c42ad8555029a0a24347915f0eca168c4ab90b5128115a64ef86370aba29e49c28309062e54044fc86170ec215a44f2851b1125196648989f9139a432c2ae8317127118de3b486590c6e156c0a6814b03be4f7c9c247698c6e0a1c33bc3170ab9196631b807d0cb2) (ReplayFast.packedGroup 6 0x122c296929f10c221ac42587cb07de1e6436e844d08fa294a1f7c321064610041f78eb109063aaa2bfc4a5009a146c3c18321064e0c8c192857f103e012494f8eb11d563904247811b1cc115fe2bf88108e1f1294026870f102220ca245c4fd091520ce38785ab014a144c28d832106460f744e3951f0dba212427e89d3157a20cc4e0484993da0c84193852d10f62184271884b089a274a387c51b271a540440f8049106d122e28194c5123a0bfc18782710e1e0c721c0c321064e13f41c0848a89c710d4286884d0e262b740829479240a11b2252c41b094a138c43f8a9714f22a7241dc83b109112de34084b691130f2c440c3c9074e148c21a831b036e51ec0a28801094e131c97e487f88361294271887f05be27ca43fc2df14f227ea43dc2db12cd213628984350e2604142b7c4c708d1138e2718a6f05a22672271c86d0ade20444f6850109c6217446388470f3a273a271c4e30f0214042918787064e0c944b389d3086a0414a3c89cf014a1464857929f07ba218417389c7217e2c94a1c44e38f3e2134461931305ce138c28c89ce90a3285c517943f140115be53e89e1008a0b5c4bb44a58836214443684a503562762252c4a5035629ca252c87b094a06ac2b78a69283a457c4a38a330cc221f6134806e8adf14041808781064e0c94298827b10d61f2c18e82eb253e146451944a59442299402289770e8a148c288878728f6129452884350ade132424e93b109f204542d8835d0796004a43dc81903562994534853110d650743e59471128d21d619183250a32104a436c86d13f521ce21e811301f649e2436c2c9137521563c284350e0a453c264910a90a30c841939429271a1b7453c8a8714c213f4226884b10c214c454343f389fe0c84193832507e60f6c30b87990dba1134920853087e720e41f94833870e14c4419886290930c8c192841290772104298482f8a321052224c4ff06420c9422485aa8a07207c52885031441207e27e84ff14351f1e2808781064e0c94138929f05d60f8a252c505105d11fe1908327064a13f440f441b8836013423f8111094a263238cc5010e322172252c1110f8e20ec28084a51335210ea808a52903b207451744a582221294421884585aa260241dc5171076266a421c867136920ee19083230a5a219441a8387107626644c99453102120ee16a8321064e0c944b6896b067a210c94f883b1d61210e1908eb310771334408483786420c9c1928ec31d824a7a3e3c51713360f740529479131a0b544af47c58dba435a1eec321064a13fc1ee451f92ce4e3416d89ec88ff013419183270a2e11fc3e388630a6112969c6881088fb566448e441b8836013602289e105aa25da024c513009216ac0269299069e16143cc441b8836147c220847106420c8c27e847d094a3ac475584cf073220dc6f844a5883611f427e851f088211c419187c5099e3b2425288371bf51f1620d847d09fa147c19187c5106f14b419083270646217c430884f109611fc08c844e8f8b1f1476483a51be91f161c683911bf51296036957b094911f627e851f0f060c9c192929e889302941eec44907b9106e3e2847d083520c61918325018e14ac420841488fb14144178321064e11f4227884b10c21734022897688fb14144178327064611f44bb8517107511f6022851709160c9c191883088370c9c191832515022a8c28b848b10be4404427847f08fa042c391926528f602fc330841b14891f161908327064620dc28b84fd0f8a113c41dc48b1063217c4278830906f29e4543479f86420c9c3cf4831823611fa417c321064e4d243769186905702147ac4827868e41da411c72308f91fa63f49384903f4b3c22747e98c2e1fa240cc3010a0e206240ec30f10390d061a093aa903b4ccc422852090330c84192862326764da2408c2df059226ba3fcc6dd0f2a185c40945218a421fde19183250cc6104a3fac53300b11fa641c83da8fb30c8c19284148f7f294c08289788f5b1b74a1f47ab94c2274c47a82772961138e28284e28f3f1b94282844c89c70c8419383250f021b9498884e28eff149499642e582662ec4084406f818e0c3428c806f22a242bc172936310bd1dbe20b84db0a551d9e0228229156e2bac2ad8af88ecb073c0a24763898a3472108d479020a52cc10882ac8e4b14c49cb939c8e3753141e746ab9ec206bc81646578e3606122e3c3e5247a44ea2e1c55b09b60cea2cfc26728dd15f619283270fc113762f8841d0775026e25e93490136231c26e88470d5d157e16182c9189115762f08163043e157498a81ed0df601620a7c03b029d156e18a8675228d156627f87ea8aab0bfcab6454d83ce0984a9444c1822250da25fcf4b035e408215fd02b057e3fd2206c81b108e0fe628d840c87b354740af401380261d92129c01304a50e9e00985c28737004c25f439580260f621c1c0132ad50df6009839486f3004ca49437380260df21b7c01306f10d7600983728657004c7f3432980260dba18fc01306b90916009832a83f3004c19441d780260c7a0e7c0130489072e00981f88393004c6d841c78026075a0e2c013039d06e600981ca836f004c0e441b58026071a0d6c0130389069e00981b8834b004c0db4189802606d20c3c01303590546009818680b3004c02c4029802600a20a7d1e10af24b1205ec8831116)) (q (ReplayFast.packedGroup 6 0xc1c3ce8861217e1e4c36e94a71a120cfc57782cd192d0cfe141833e878f073c51c433f8a024ca42e281cf1472005464b852129810b4e68b85190a022fac063879d0b86217c43088651a6e440485f87dd067e2de42be8fc501ba0294016807d010a020c67c8aef0afe34c433384a52656105c20c82d3078e20b43e880ac8aff17d4142943518860c1442e87951a66185ca4181ca8afb345c19f8b7917d6170c69b879d10c242fc42f9101018e1464280825d04da099c6988aef0afe165c2be45d38dba513a2cbc44928aa059c62181cb10ba34ca2bfcbeb04ce2bbc1368d3104ba345c19f8b790b8634dc3ce885f2202031c28c8d232aa6165c6218163089215f668494632655112605d94ec867f1e7443287dd10c242fc5f585c31a6e031c28c8501060e125c22493732b061e546988fc501ba342430b80a5010a33e420e8baf080e348c19f86e5039634ca2b7cd350592336a2a5c27b0cce01ba2a0c2710aa914fea6881168a7b337466b822b198114e616a8c6489330c1c24c45298a32125a290c6610659147e19e84d32af1140e8998752894b1e74063885f100a08da245c305159911fe16a8b5288fb1fe43c9444da8162f0a224c2712a55106ea6995270dba04cca18878e881b19d498f426b861e09ac859934487e7193c18f432781d20c9a1f7c30f05fe4c6c12f90b2804b1404071802506d90f7645f885c8683174c989432780ea045a192c6752a4108ae3319520831b07a4115827f03190c8e07e817286431034a5842b991760ae212cc70d287d069e2f386c682b71e149ab940f0e0e139c27286410c6a0ce40e382ef0db61ec434081ac82631d1c3a08058825704c48fa40c98876537a026c67d0a950016002804c800f14940db8144800b069c00280c9064a04ac25e80070a065404529881d064d001e26184bd04b2001c1938a030a361e0c187832114a6062c29782e702b50c8619083232a0206d4024835f20d90c9e25e89d2864b03240d38325097a2982192c1a7000a032453c812a84b312f42598a4c82b715f443040b7816202dc014412b897a296a064c0c9000a069c9c689f3096629cc4038844819300140d380c9098a2a5a064c1a7019204ac27183ee825713140d340c9898a12cc53740098a1a04540db81870681001e25e84c514ad00160ad886d034e1314002881113d900160d384b30a0200144ec874528f6273c3308326800b069c26184bd096609641928819000a29345038a1f28a60b544b94005834e130c25e84b304b20c9413d88190a021d14a3d86610daa0c9c0028817217e545c36e8850800b09ec40c81a7095251c409580050fb61f7c85f889d2a2e1a9436e9382800b09ec0048007000a1d7406f80c90fae02b2193d0af108221d2192c9e7059226a212cc31b0a020c94a0e851904b226744ec894706160c042c1432586360964519415b82b6146c28081a7095212cc4ec830f0602062c26184c514d2281c53785f11bad056e0d384a9098612f4262815a858f0d843bf415b8a3614043c08327064a14bc42f88610fc642fc17387930dba0b1c286843508d204141ee943f07de146c280852f10be0c9419387810fc6056c2118ee887df25fc16a89ec82b7146c280852f10be42ec19283270f021f8c17587a70e460b9c43090bf0f261b740ad43dd92d60b544e042c78a020c9419387810a3614bc42f87e305ce0bac43587cb0f42295c4e9818b1bae1eac2f98a52834f106c252804d058e069a1c0c50d086a15ba163c3810f061404163851b06420c9c1918325253e14b44308865109620d43cf83dd13da0e1c4e084cb1d623b241c58eda87bb1404193851b0a5a2184425879f064a1e0c94f82e701c60baca0b836d0a8214f419782c90e7622ac4568885111e1a6c280852d10d61f2c430883910be4404190853d0a7214fca3887c70cf618c43ec80d322c10e061ee838113a50f763c18501058e146c190832706460c9494f852d05ce218443280e3217e20d43c986dd07020f744e3943f070e27021eec6170a022b3431689e7122a0f7405283b9127620c44e743818a020c9c19287830a364a7c173852d10c242fc3c982eb282e150429e853905aa14ec16488a90de50b1e163897305aa2762163c7830a360fbc50f8501064e0c9494f852d05ce21840718acd217e185c3168a690f26247c36e82c7149a51e405283dc858f0e04078945911ee2764163899c87df1404190832706460c9494f852d05ce219441a8387140e0fbc526838101e22764a6287c7123d0fbe19e8836834f106c0d38a73009a12941f78a1f07e6540453443f38a3614c442f91010fee28ca1f7c3ef14de0f4428d878306424e34a8a8a4d009225cc07c8ec108fd0fbe28d844907e6293408282db12e5069e0d389f3059226d20d3c4a5009a0fbc226847d06420c8c245844109c614c442f8865217620d416a8971199a1efc1c381a712d5122e29880f110c2212c245885f217628bc666884289170c8419384fd089d11f6078851b06420c9424584ff08f9122e1c08a1b09c60b544b6444d809a11344e383f313a6138c28f447d8a521fa4430444d894a013428d950113ce273c331883a87df1294026870f07de279c298885f220214844e743ef8e1e16ac2898785009a12942bf852507de10d4200c4f9013a4e121f7d4c5061e16ac28987850a361e0c1908327064a) (ReplayFast.packedGroup 6 0xc3c602814c8f770c3c42f886b21761f2cab987bb04e21f623ddcc050f991cfe25e83e28dab13f427f8d6a829b2e240a68b528d9b156429884c51aed10be34681c914f20b7c6e59515085d1a3604f81c92a0218945bc88111a6e072468480ab0ab2218441c8d170c6b1bd49d34625813e3fe40e44621816a00a229ed15f25fe418431a409f8a7a027a2b1c0f908a114f631088110a7a1fe40e485630f7a4e1430b82df1b964d546cd4563839214f431088110ff2158c5d28dc70aaa13f49c68daa8ac7072429e862110221fe42b182ff271a1a3427e956d0c49158e5d58b9504564d5427e8563173d18d639f831e864710e4191461985fe13fc05586270c6a509c26f83e1107e1f2c40186188c6b0bfc430886b0ffa1f2c30cc61905d25662310c1c9102214f46988d370ff2188467193850c2e1f243318d168c430724408853d1a6234dc3fc86210a624e34aa9462190ca225c68b86630dea1a8a30cc0ab0c4e081a2cbc667236114f629e85971a5e09ec6e045978a7a165c13d87ba8b2f34c44088d370a7a1fdc0e4818d1a12156442f90bb103e325a29ec09f039218d40c688110b2e1b543dd85130a7a186416a8c65045631e230cc4ff1af631646618d628a7b56443e386170a7a13fc6bd933d1ac514f6164853c8b2f34c46848d37273613fc297885f2176165c699930d192d165e27f852f10be440485d878313ae1d6440f8d1726660efc86f958f0b2e0bac3f186210c321b3439d481f9a7a345a40ec64f0c7a0162409cf4109a2416a31ac8110c6a34bc6e08c19008a31dc6e182fd1b2e09aa31ac8111026207431a86d4903b306c6e385c31b3118d60e488130a2618d43299591103a307c6058cc3178520762a58d9f18ca146c40cc2fd04d518d6409863510260b2466e8cb509fe1602409cbeb1a6e170c68b47bd8f7a34c2408ca790391203e28c80c70fff199c99547f98ff209c413a8d308ff32de413d8ba48fef1fdc5f5827b18351fde134826d1a611fa62a4926a8fbf211c85747b18f6248223edc5010a5e43dc9ad47d9974e1ca45b243f7850a52020e1c1c307ed1f5e7d581b11f791f460e890088f9b0b7c5d347c7861e0c2c66e47c186321e1c0f4946504fe531405d87bf04461524899804b02f51efe05d94c505f62304111473b8e7621c43ad47bd85be37123ddc2c919ad1ec644387a08d1b363485a8dae800b001434647ab800a1f02005c00500151e8600288568f3f001442d475d800a21ba2a1c0050a851d6e00288588e6f00143dd470f800a1ef236ac2df059233622dcc27b0602141c311914d0b72198418487b48d8f188c1f046bf877a102205cc3170c9607a41409433077244cc0d980b903725344171469b810a037a2b7c667018e1f32226c33d099a1372169c41d099a204a0e4c1c904fb34bc02282d518ed07262b7827d05a607220eec28103b90b4e280844d04e21554169941d0c4b0b2466e42d384e252bc180850105a60c34a38889522a21d3440d86dd0a32185c4238d630a6212a425e84c31b1a353420e8812889b113431282c916c918962be82c905aa30ba226c3010a021a6c31286bf04ba09a413b8c0b15761e7443090bf0e12541c16a86dd0c2e113235fd56d183e367c18684ea8d372cf42ca8b948c4b1894134863585922f5a312c3010a020b7c169830d28e2454440d8519108e366c29881cb095212f46c6873325fd07262b7827d060214040e482710ada36642bfc51922a20c2c04a456d84e20b7c28095930daa024431282e905ba0b5446288c70ffe225c4238b7b196e1a9c29880a90ada057c2c984c3114907262b7827d039214e6164809483930c04280827b064207246cf851922a20c2c29e442f85aa31e20e4c27b085e0c0428081c9172a14648a8830b16c9072613d857f060214040f481c90c6a14e428c875b04fe0b7416a8ace8a7309ec2bf85010602072429c463585aa31620e4c1c9196a358c1858519031515fe1808501159a188c28c85b906163302217c3010a0218d42178b3d0a962e52217c501060218d4217857f05aa2f0a2bfc54b0a7110be217869b04f60c0428094550afe0b4e605851905a645422bfc54b28e236342bf881a8d37300c2a58d628c6b366460d85958a321652318c27b064115fe42384bd0a6110be280827b0c4616e419fc30d05a70c2c5eb427d84fa15ba086c0050d961ba4372885910b621c43de873b085e043213ecd170a320b4c19f8b7903d21e7442f8861217620e485f827d1a6218c469b863518860c149f38acd0c2e3424a32827f0afd18d628c85010f0207246848623159a0efc9d3878f07b60b9c05287e328f2110c69141c9862e1e1ca6881e922660bec29380bb298a1444a2a9329118210fc0e7822307960f249328651070a01d40e446319a7a325a13ec33f16f21e7443287dd10c242fc41c885f220242ec113851913ae140434b828103ba34241df857d18860c149a487950f26185c30d862921b602948b0827d283a165c69b427d800a1b8c39b885b101e44ac16c827d01be02148fb45978cde1e8c2d084128afb0a040f48317286644cc46481b904ae0b8c07d94d1052a13d4a9d433f8a32125c698833f283a34da19fc501060e146424b879d10c242fc3ca8617067e310c42e8d330afa15fe16c8aee8afb34c414185f3192e0cb433086be867f140428c84971a62))) (q (q (ReplayFast.packedGroup 6 0x402091a5098e0d7c0e292328703320428684350a4a07a406680cb039e061c14c80ef05ee13e42b485470a9e0e04264877f08ce0704097838b25d90e06286843505ee13e40c3874f0da6129c1c0817e9063015c28684350a4a1e1427c80a1079e18f49c247d9883e4bb202bc05709fa13fc346d56305aa315a2fec0b5036d166e09680851876340404d8cf68433037417d829b25e615242a895030eea132c2fe40dd89ea403c02040578432015c29284710b360c5c0f480dd0226045409d868d016a05947d6828108463ee47c48eed01a20bec1068f5b25e6024c26587768d1b044c0db8109015e04e427480a281bb11c402b82190b360c5c3de88650fba217c85d8525028a02fc3468011016a1b3412e82810846037408f8ff28e070c3ca58831d05fa31b41158c848d9b07a417290db043a04e410984e7260a129c38184a082cb07a413f81648b371ef443090bf0b361b32346c141017e146c0f481cf0d1a1f6412e828101ba108c7f98eed10a11f660f487d90e461d1c68c87a28fb310f42928355094e1c0e26587028d1b05040f481cf053210f406680bf0a4a09fc34684231fe63bb417d80e51faa1f6438184cb023a422a3ecc49f0996023497647bd8a3642bc4184703a22a4bf487346f7894e216424f468d84fe07a428d85f3283e07143b481b900b21b0430a841f077a14bc265885f0942127c85d91010e460d44ab987a7082a0c4c649421984323fe428987850a4a108c34686f70226045409e8475001e02d443685ab01ae012c145943d03d218f443846f78d1a08647fc8525028a0bc418b828b0dee004405a82e50b551bde37b87990c9e18f4292868d028a0bbc02b81310db601647fc8219062e0a2c17884230a261e140bd821d0266027427c843d08ea0d9425184cb01264bb237bc0571ff20864292868d028a0c5c14582f10846012428987850dee1c0c6708c7f0c7a02d404e813100b213e421e847506ca128c26587710126210c3de468d80ae50a409d81410dee1a34007800d016a033c2d581e92602017a346cff90a261e149c2839b0c7a1d1c2b4869128c211d4039807109461dc42dd45698a4a032c42b81ce8433015c42d8ff90a261e142928423043215a40898115027a11d400780b510da16ac06b868d0fd621d47fc80490a261e1437b870325e653d402c83cf1166178427c84870062124c1db950a8ad31f6442f90bb1ff2146c292814506120c5c3d386910e46144c3c2938507363ee431e85e10b1615a400f84748ad302d443685691f111a3613f868c90b708647fc80490a261e14292842310de044c08a813d08ea003c05a886d0b56035c13f885b10eb1e6431e820f10e30f3c02f84f908764c0242dcff90a261e1437b870325e653d402c83cf0bc213e4243849307760dec42d486f9ff2108c02485130a4a051418b869107361d1c2f0858b108621b423a808d09960d52436c0b5007e16aa421c30f0042210c1af885b809e5482421c4a3076a12a4027836c8b170d940c985ba88eb042401480af0b5510060f6822284331004a309385043200641fed251021108662d580af04320ff4067807100ce0762200c1410a261e1429281e904fe1a340b285ab039e10f4200405780ae1c7495284750b161662366c6cd07a6170c4218d1490a30bec08c80e51fa91ef63ec885f22021fac1e982d90c11015e428871d00ad166e16a859b098a4e8429d8c368db710ec36d405785aa1ef402b870e90b312a439184468e3b50a497485130f0a149438e801f803e215e21e8fe48e3b50a42898525270a193c31e871d0da20f3c04e800f021216aa428c65703d209fc0b2827f03d20c5c28d85252a4214bc330885f221e42ec09d95730e460b8c21e8355094e13541c983991fe6047c7ad484d9a3a4c34649418d83ba06322c1c2fd0b05212642482d518d5212616b930d185921166c985c318291886057862090874d2468f483fa21e43ea41dc4c5097a36f23e3c4fd0f8d20de26284bd1b2120ce42f82d50ab23152418c5590d5e3582366cd7117e62eec3668be8903f34446839349187920466b887bb098a4e84664832517bd1cee1808501061e146c8a882690592015c5ee46d598923104aac8c2688eb11d462445999a8a35c49d08c9e8b170a743c6859908ea34a2275d5871ae21b54180858b097a305c2758d948dab0b24678458b8b160b245f0459b9ae2166c5e086d518e5166e187851b097a1abc223836d10c221ac2cd90bf0f9620445e4873b17792046a388803859230da3fcc7f905922f5239dc3010f261e5416486e90dc2186c499873a8ff3170ca3887f7859233223f5cd050ab62f923ecc51b0ab214b425e8d068f9b0b0c04a47c789fe35ca3decc6d064a2f223ddcc250b863692160c51b05fa454413482c117b910366878bf1081a3472275c26909d51c3e5e385c318d51b5618082692ad91b369a490f70fd51b0e5698ab30b862b2a342c685228518265758f47156d0f4e61e8bbb07a630fa23ac475058b32841628c4c88eb146c23a8c95184e182464f44758a360b1498684751881006600c800d02111a360f482e501ca017a312c36f28fe07ac02f447f83721b0a217c0f50e1d09f639b8878829b0c9c128409f84fa07240a69501013d0536312842f0d1a07240a687bb0d99053628d938d2a2a1b54297886b0f960534138847e829b) (ReplayFast.packedGroup 6 0x132426384f92852107c22f86fd027202bc1e7854f01ca05fcab240e58a4a0e0485884a68033144c3c28113022a04f4243801908ea003c1e78557053653d202bc51300224c949c284230c7a041c02b80e51076422a072c8010efe16d41b940578a264c9421193852852044c02b80e4820f4e1431e864f2852144c992938d073604c41aa80e509460d9423a886d21163fcc0908f5a81cb18f43c28115027a04ec9798475116602d443680d680af04f408a8113003332040d182f300bd004602b94c50176500c0838019029604bc0cb814103b207a410c801101ca0bec000821d048609fc0458184843307a4a62810905ca00fc0258165048606162358184832f197c05d8525028a0bbc1788309062e1b9c10787230db6065c25484d506da198435a8219087a129c1c9835f071a1bdc20342198dce146c296885f2176531405d810905ca012c12e82230c2e192c24a86d5109a4d4c3e6419786aa065a107c51b282e1e9c41b87df11a5065e32f94c501760424172804b04ba088c24d86170c961252097c14b00ae53140838019280602ec2888525025e132c0209169041e17740cb814103b207a40ee82fb084a0394084913b0d9a012c0b284070486194409884a7223244942a8802113ba1c7c11d9092832f132c2548525028a0c2418b86e7282e1c8c0cb84a6841f13cc21e913b29f610143258424832f006488c91250aa2151438f8774825f052c02b94c5020e500c05d8525025e05040ec81e9041e042402581970445083ea6280bb0a4a039417d81970002088a0ecc01928c20ff2097d4c50176146c292814506120c5c373819708b604ba0cbc6510c7e04c4250843b0e3e1dda0a5c10700ae500ca628525022604f409d810922760764254848f0922052c32f84d5032e0ea429881d310c2157c85f8c3519a24d246764197a98a00fc05d865f0096101c1da80d7260e185c325889908d606140b28495205e1b520a5c52500ae500c083813d0276531408981092276012c0ec8491091e12a401f810b003203c4265820f084a14c40ee844910c61b9c12e86bb050a1f940cb89dd0d86052c2cd420fa98a042401f913b01e202ec20380d7260e192c107849302ca0862249c51b0dce14b4431886b0fca1f2c381859a83b35314025803f003202ec28d84930cbe126c32b81650dce12d413c865d076e178c2fa911103b214bc12e886b0f961c0a25ad10303be0764893825d050a101c30b849489374a9436a909d0542402a24ac6e7061e1c0c3a6881b0f76211442384b48927531400c80bb0a22124c391849b092a1d043a382790bba01643288157080e088c1db81e9084a444487686e707ee11acac29416892702ec2888493093a484ca8194fb080a192c328863f084a34e402c4493a98a006428884930bba1ddc26e91190aa2151438f44dda98a4ff405d851109ba0d7c369840b0da21bde32880588da7531400c80bb09ee0bec0f491030da6101ca1e912703bd1b9e28084fd10891b4e1f3820f01ad041e02b9403298a02ec2888525086a320407e83d30ad212a426484c708be117402084f90796061c36987230dee0c241878315028a073c5f88bf317761b9c08346f78a361e9c82588d28da7149428885dd0176129c1b28073028a0bbc17886db00b21944203938f28ca501c35d8657030a074c16c8c488ad3149428884350bba02ec64094c501fa0f4c400877f0b6a15a485885b5086a1494a1f95ad0082446498491ad07ca01cc1eb45dda7621ad22b4c43506ba04c41a195ac87a7045409d81b702a3068c934412f8a4a0d54250913b29f5033e86b8785298a144429284351902117c27c83cb079206dc0c3815106ca1dfa02bc0cf09fe140409783d3019e13fc2808057025f317c16a8d1080af015c21a85250f121494418814500ae143421a878509f250a409790b10a9e16d41e7877f015e1772097c2ef1902143421a85251002129c263845f083e04e407780af070200a2067c0571902143421a8525019e044c08a813d027606dc0d180af014604e41de84f7041a0bec14d92f30aa204bc264849d08ca0b061c78772825f10d40978569091e11941c781d30e1e157c64e830f058104be28d812f0a5e217c85d9101109a15a41a884130cc220fc12d4569886a1274263916f08ba107c7ad907120fa0ddc32e412f886a1b4c24e8465223204bc1c585688da7131c8b7841f0ad3035c13f865687a7044c02b8c81022a068c09e813b036e02bc05184f705f60bce9799428819f14940678145062e0c2402b84350a360bcc26484a10e461e9c46990bb108e156485788330fd50bce36980570a1a149421a80cf028a0bcc27c831705de146c2b483d30a5e217c43090bb217e21342ad8bf110ba2fca2b4c4350dee15a425087232ae6234c85d8847215e20ca2b4d1030a3612a426385690a5a111c20f885f217621242ad90931b9a4f32369c057086a149436987898992453c250864f0c7a04c2369c0570a1a149421a80cf028a0bcc27c831706120bbc28d94290dfa1b4c297885f21761e9c42687230ab620045f88bcd09524e82369c4350dee15a45cb84a08ad332042868435098e117c20f813901de02bc9bd838180da4bb2067c14100ae10d428d852510620e04050877f094e1bdc254872307a614b481c886117e642fc42e84c917e10286286843500e6033c05084f90f12)) (q (ReplayFast.packedGroup 6 0x1494028814505e20044439810103b2033c02494290fe21bfc10e82230c9220741458423007a048402786f120e249ec1bf908c807b0d7c2f183b080630144018803d023b132c20f8fd502363fca027c691009d00f6018813909ce004406780512a2a149424f84a10e4600f405f8351029615f4211908b1faa04747f9414b9ae204bc2758d131a4242bc1df8841105d04be0c2812e80c313ac6e68ca0807b149409c84e709421c8c6b88873028a0bbc18481cd025e04f2018c0cf002201444398525026a040401884a9099601041a4803d0282107c29888650fba3fcc838806103da07ac0d183cf00e6019c03884f920fa3d6c814848506ee4254041887680c33fcc05f80a3043a097490f403d819e00c4265834900a21d6420f8ff31f123ee483880d101a63d6c828916924f601ac036908d205241f42b5837500c100c6292805100221ebc0188141029601cc251849f0e8e13d401e82f529e6103a01ec01100a254540188141029601cc251852510e604040ec80a3043a088c194803c82970044439810100620504292805103b254540d180a3234a087401e86b706521dea01ec4230d220a2c0a5803d29fe013e027909082971c2c15494f50ca9028e00088d08063004408080510a4a0514178887301ae028c1be80cf069e0c24a8a8d710f5e00c409e851b0f7a04bc42f87232176128c3d4836506c201b433091990242071430a413d8a4a076410c8242806314940a2830909e600c424f836100da0482018cd710a4a13cc104849f0e460ca41b0841f025e0864689950b006104be28d94150f79028e0518209079a04c206bc2ef29e50146067801110e6045409e813b020e04bc25480d709aa017c0ce813909d2052c0b78051071605bc0f4857d032e088a1c5c23309d634845fa80c71f7101461d5839d00a108ce6b8851b0f7a0b1c42f823321761ea4426867505e72fc4107d30d179906764398115027a041c02f813b021603c4080836f0346052c1de84f7079a0beca3f82a50446185c107857d04fe19542a290e3033a096a107c3811ae21ef4163886110c61fac1198599107242fc3f283e1025a083c3c780d10ebe103206bc12f091e041c09d801110e60a743ac84cb01ae04e4274814b02de107c8048fb91f1241f406880d31eb64144021809324f641c40d0912f2119035e292812f091e124406e84cb020e04ec09e8115002221cc08091690346107c17d80d7054a4ff411181210d6e1dd20cbd1d5056904be08382f3027200444398115027a04ec02f812f019e065c1c5823b89d620ec690823b17e90e2e6b8851b0f7a0b1c42f92a5046642ec7c68fbb21161ea4426841101a2107c84083971ebd0bce0088873022a04f409d810700be04bc08580cf01e204041b781a3029613dc1e682fb28fe0a9411182f30afa09fc2118655011615ec2c283bb02410bce179838189d60dce6a3835585a23282179cd710f7a218c3f282c7254a3e347dd80d102590b1e39d8810830b0c3c119412f8022041c4398115027a04ec02f812f027213a40a580cf0a4a065c0c284eb048734b46908bf5097a08ee0638fba832f21cc08384e9029605bc273852503d215f40b282230ec22e2c12d41859ae21ef442f90bb0a36065c11987a70e46061420f950b211508ce18a9334830b04e427381850939065e6b887bd10d61f2c42f90bb0a3604e4273830f0ff24d343d48723093a440c0c2841f25c63ee4814908b1bae08cc25c8bfc830b05bc3d7835f10121c2c02c81ed1192088c3bd86390bee0a2a0a5c115036e068c051412f8f5e21cc08a810702020dbc0d180a309ee0f3417d93fd025e04c40ab877c825f484c3bc81132249017e2d581012852068c154805e820f02bc2fe40cf802221cc29284350a1a3204082880728f202bc0db80290032131c02084f9083e0f3c7ea8ff30aae153c3a793ad00da04647ad4019886a0b1ca4b4011819e00640089403020d033e00c8011019e15a425484c90a62218485f817f189a351c9ba8d488243109c1eb41138bbe17ac02c4019803200440bf8c4d01430b6c6a34019803213240cb401980320044050810681cb046c7eb40a18032039400884350a1a044c40080a1026646a423340a18032004407281130efe04bc40085b51902143421a8525027203f40ec80a10e9e42c488185490aae119434a838f06960e441c580d702421af40a54121a466085c14281848227320428684350a4a044c08a813d027606dc09081a3015e127405184f705f64bcc232838f03a6157c67742198a4a13ac0ecc3170ec90396072819780220064083c10702ff0b2416a8c38820f31346968d49013703e404d40e58032149421a850d190203943a3810702421dfc097817f032e04cc23384690b120e3c973835d27621af20cbcc8104460884142873302f505fe640850d0846052c099846708d216241a5839125d9052e2118139044608849b3800105f60c5c0a0828b03a20f5a097c52505e207a405081448243044c08a813d027606dc9c981a3015e420a083c435065248ca072cc810a4a474c1aa8115027a04ec0db81a30eee02bc05192f326dd006607280190e39015e298939701bd006602b8019002211c43ac8ff9270a132c211864f0c7a04c4a148ff3212a1dc415e908d0e7222d43fd920d023e40a47ad806b10da0232072c0570032144c3c28525086a) (q (ReplayFast.packedGroup 6 0x56142b28056802f149401580bb002221cc99483d328aa531428887af002e051417880d724d20dbc067836106ca0d348cc863f0792102a067c02b298a004405d80170a4a21cc99483d3028a0bc4934836f03b2035c28887af019e0aac0b180dd0996128c24f9523026213cc03d863f08120e8420540dd812601ec9bb81990b5a1dd2067c21d0446192c31f8691051604c48cc85e10b15005e008802b0f5e21cc292814100c6005a05ec70721ad018e99494c501761444039836f03460f2c05182230c96194431f805906be01860208051884a013a00bc01110e600ac99481410f5e149405d83d303b2531402880170346469410e864b0ca218fc145813100b203742f082fb27fa1dd2028d455298a02ec0b882a5042653d409884a3094e132ca7e4017802221cc015932902821ebc29280bb07a60764a6280510946127c3a384f309ea005c03093fd29fe00c2030d4f5081e044c385894a802f01c4033805328aa531405d851107a207dc00b804f0062109420786970c96112435986bb0aca2774ac28057a102402c7c6902b2132426c01985a5017a4822028c01110e600ac99487af0a4a02ec1e981d900a2005e0388067002e53940ef86910bda178435a949c80a3132c020801110e600ac99481410f5e149405d83d303b201443b68031055d01460208525005602ec008887326520f4ca2a94c50a22129c279804f084a192c22486bb08160d1c3ba404f880a50142044031a98a02ec17a947f0f7e192c145402b819e00c4030852500a20044439802b016a07640318145061202bc0148133014a013c093816300ae0d8403687d880af548c251807b0e4601f402b88371076170c600812e80af14c402b885f027a05bc86241278a4a53dc0a2404f819e00c4030852500a20044439802b016a0764031804f28521bfc0a282ef015e00a409980a5024e128c1568723231a058c03d813700fa4a9441d80d9217a55ca093c36100da107c7cb8f21024e3eda031c06100620044439802b015e02d4014852500a2033c03980670946127c21d806300921d3c2d483b7083e04cc97640638a4a0144030801110e600ac05780b5005201cc24f843b094601c403380bf0062076405280cf0296108c20f874f00c6176c14294ac80c708cc41d813680c300c40088873005602d4292805103b204cc0678063028a0bbc03082ad02c64f849c2416f845a05bc13b81c482df558c5e693a117e104de29888650fba217c880939901b204dc0b7827704d207165858abf27422ad20b7d5630fd6020c3044137826e020c57c413d823a04de13b82691585047669080c717e9018e031802b017e12a40998137014a0144163853110ca1f7497080d880c70044439802b015e02d4014807100ce02fc067803109aa12a4292805103b204cc0528531273221943ee80d900c6097425492e1075252b44ee8767157e09a4561853b158100c6015805102660474067801100a200ac09b813310e602bc05a8029006235c429281d9027a01cc251849f0e4610a409782191a5a344c6908d49097a14641df87811df24a7a09ec0cf002201440158137026621cc05780b5005200c46b8852503b2051417782ad02c605c410a93e102de0d842518723025e04f20b7c52503b2548c0a2830905e235c43d78029012601ec1b2919902de04bc8a387230cc2082430a416f812614940ec9523043232845fa8d030ece021478f40318e0e52f4ac8402b80a2033c00888730a4a00c4015816f0389065e2e8853082df16ac2be81d902ca05bc0cb943c838b033c018802b0b560182031c163046613ac6a38ca1059e1d9a030c233070100be16f8d888057033c018802f09aa1494028801110e604040ec813501e207340a0823b0056108c12184a90a6221844258d7105f207b40f583cf09f210a411984eb1a5a351c6a480358dca1142015c4a90a62218485f885f220202fc26a83710a4a21cc08081d9053a07dc2388ff31f1200d480480330056071483e806300c241c42bc87210fce1fbc8ba912b06b60d5c19b859d02c314649954061869e05842a285470d2a4242015c6910056424201ac16326e208cc030402b9dd63ba46b883710066058483885790e421fbc8958337006a00ac1ea908f23aa424c22187e30a3614646908da92812369a0b0c371069e0e8c1c683a50aca423483e8f5b02c2164c8bb93c88477050409a8785009250a402f82a90dfe1c44207823b058f4c94211423b80ce01cc1da85db0bc60a2c9a141cd8a4a014400888730202076401880cf028a0bc40e6838b0466108c27586b91a5a351c6908d4917ea0aac37280c71f8507362928051028a0bc40678031005e13541b8801110e604040ec804928521fc437f821d0446192440e84230d220a2c1af81a10bc60ed489b803d9f72424483e88cd205100be2928051002221cc0808031019e00f40a0802f0296108c20f81cd038a127c27a843b0476090e05186b884770bd40d18067076e176c2f3840e838b0404039835f034644cc05181c504450736211834f25324bbc0ced4d328d9052e29281d921164a94163883a82434a9441b883b0456156c60984bb184500be3c280492852017c15487f10dfe1c44039806700e2103c25185a9076e077c4ee9539083e3d64843837b201200bc813403d8a4a014400888730202076401880cf007a013e119823a807b) (ReplayFast.packedGroup 6 0x1fca059c6612655025e42685c305e501ce2b3915680e33f540928f5a80df3d7c0688f8c805700ac059802880cf1e1c0f48636806304cc01840198fa615da00bc5450a92151c14d916a8023005c0d58010802f006400b804989c6017a00bc05f00220064024887306363fe42898523002e12a49528837025e013c037866128f61d243a5881d072a1e640f694f5054e185411184f3079a02d40838621093e01cc003404f85be044a024c8730a46012405a810703b1012618d81e922661e1ca1d85130b56013c02b83f328f5005e00880191ff2005c211887300ce16ac080804880cf041c09986211f3e4bb2024c0110032005c7fc84230a62218c3f288bb10e60c6c28985ab01e2013ca3d8049021604540968625034601f414580a3044601868f981de8093499405f8067009252947f8404980921354289831b0b56013ca3d85230f0e02fc030848309f210ec03383b52b9647cc2d38057081d019e2d5831b00fa3e7c0cb825d0c4901863089474809f1d243a5881d072a015ca7a401790e60c6c28985230176531432990d726520f4c030871124ca07b400b83a700cd0066027801900bf025c02f806381ae327200cc0110f0e148c21a850d09f23204a2a810528f20294057831b000e006405f871b0952131c04e854729ea0d2c9cc846d04ba36ca027c04f00e2025c952404f80e24a940278d7100c615f441b90af10d61f2c093404f80e24a94031804f012d04be13d8269025e12ec6094063802201c495282c900c504be13d82691845049e16f812128e2044a06ec2d1179901c603880dd012f017c16f82d51869018e291806305be025a031d2ff0e961d2418d878700c607a406740dd80e203742be82df02260c3413481210a020c041f185190592331a090c2c919d9044e1648bdc81bb004418d85230f0e457c97f87490e96051c17a80cf08460b7c845849124ca093c6e680979976339c2dc8cec809f004497f915f0cfa0e9c0b8857d11761d24340809710e60c6c291878701764ca43df844907a6068c35886b324ca014c7cf80730706013a067c02d0f7d01c603880cf00be035e16d8c26819f31246a2809b1a510326311826d0d4501c60388d71002214c443090bf0192025c06b8d45193a0b340678af481af0b441708c9f15aa033e0b182850836087a064c4710846457c97f908b09aa1234248837120fa499412790291b9a327417082a2812f0c6c31c864504a501c643980110636148c3c385110176531499483d324ca076400b80630c96015ca8682fb29ea068c7cf807100ce0e9c0b8955b13ba01e657a82d115a9019e25384a3275a13cca67406386361e1c8af92ff0e921d2c9ee802d03da1efa00cc50d10e60414a3c81070032188202fc2d10abd015e17a9442806305c40ce402d8ca218fc02c402b82a200a2010c3cb030d005ea6280fb265200c2008c4710a4a0044439802b01765314a2a932907a6076400b802d028a0bc4934836f00c2017c036836500f20d8426a80210556058c0b885ff00c6561402b8f5f205611bc84e406383861aaa02bd58500ad008626a83d103ee088c10e864b0ca24d0414580dd0bf210940d0900b20ee00849f640618ca6435c3f8822280bf00aca628011017600b4292887326520f4c0a282f124d20dbc00b81d928aa017c0b1806109aa024ca91807a80c300aca62801101765154439932907a614940ec8017005a0514178926906de017c0b881630556144403180672992519434880dd0c2e18fc8cc809700d6032439185a900ae1f5c03083ab20b6034c7c640c989460ebc2dd409780f64ddc3c881d30a62218485f80971ff6032406981bf1f1d032667d8f4a812f08a43b39507165d019e10b828b083a102420384f3093e129c8c2918d00f5018e2a88557087603240cc8695093e1c8c03d84a907560ebc02b92a30fae0a2c030d05101a63e2202fc525028a0bc4111821d0c96194431f828b00be01ec04393ad21fe55ba02fc193233255bc21d86cf094d00b6008802b265221cc2928141005a00c60398063034644ca016c01110e600ac9948141017e005c29280bb07a60764a2a94c50a220f4414e81f708e200c41b7805f0346025c1e59133014608748d2825d0c96194431f828b00b206842c880dd005a0dc4030402d832e4e6401680ad0f9e1f548ba87ef2792056480340318056500c0388067002221cc01593290282005c29280bb07a60764a2a94c50a2200c4155816302e20a94051821329ea082c06784d5091253ec24f40cf819e466406b84a30e4643842d492a31e7208a4090805681af12a4a6784f3094e1c8c2d48f3900ad033e21d80c9093e1c8c25480571e720e8c067405784521d9c22382c915c900c6008887300564ca429280bb07a600c421d8297094e1b3c15740318a4a00ac0089455265202ec43983d3002e014c0338071009e0dc40a081d90a220a740fb84710062068402b84a30e9e43842c885a92546035c06ec83b0dce048206bd08120163e341ad803322ee056202bc0570e9e16a40ef4057894e13cca67864b0ca218fc34891990bc616ea018c0570062128a02bd455298a02ec288803100ad033e1d484068063515430182af05ee00c202bc4a709e6533c325865105161c5ca3f82ae809f531405d851107a207dc02084d5093e13cc02784250d2e192c22486b3050a1aec20589dd069a))))) (q (q (q (ReplayFast.packedGroup 6 0x32c09d81cf03264e64104836f02d204949d391610cd2000c7e34375862e095c9d482f525ee001a1b0c01106c20dd41bdcd49015605f21bac01109fe146c29787db10c242fc0d886f91a890d865c184ff0a3614bc43090bf03621be45bf435f8a32146c69043579a7a2dd21a8c51905920d1a1a7cb8316fe1be45ae42e985fe14bc8a8886105d21ff45bd434b85061a0ca234349861e56621a3ccf10fb62dba16dc68305b50cee0ca82548653346c68f848b187d0c963428d208643347c04d8d1485f3199c131849885ef146c9cf87a285e7130c210869a85231454048410d821a0a443d5417d89fe05f2171c4cb083d02ce06380b285c31914a4d42db8bb61b12163c519284d0a9617f8301171d099627f8324842f141c36341c189e607020a8c151042d08561348214843712ac2e6421185ea08420f5c2ff0ba9075e3af87ec81cf12b407341d38022027a00ec4ab0039070627481c0839b12cc9c441bf8436075a0d6c31705c5062616f82c91975013602681bb0312139c3cc8641035a0e9ca6f402586020cbc12e8024837706243cd41b1993e4d6c5ae417d8fb64d6c31684df1e6d003e0df800f02fa06c40f581bb1ad2359c190851b0a020974132825f0a5e2c245c38861217e541ca8b82d50c2e1b74a058c548377146400881bb0a5e14045c783ef1b1506ee42f886b21761f2c98d801f172106c60be800f03d605f40df800f002206c40d581d2836314640dd850106020b7c0d841bb8a320c342928b8f05fe097c00f81bb22a220543a2815d09b635c48808661086a13249a3841283630c348a8825f03562e320bec1bf001e00440e6817d058e2cec6088c0f0a361f6a0bec4ff036205f4152852f0a36059a0becda902fa2e6a0e6c011001e06fc0e682c7167652bc60742c78a32094c3ed820684a70b245ef41cd8022003c0df81cd04a60b7c0d5937317310a9643587cb28e1094e0d581bc839b073418082ff044b0b245b6420785922cd20e6c30d09fe14648a8825f05be0b240d58b6a837f29e40078011037e07346048b3905fe09c4ab682df18024e3460341cd861a07342e1851b170e09a417f915103a613f49c68d60839b0c345c8825f044a00ba0dfc01114f2003c27f81bf039a2cec2a08c10839b06fc27f801114f2003c10382d5039a1504a8a8b32839b003c53c8011037e081c27f854100220734007420789fe1464297886110722d140558634837f13fc0088a79001e06c40df851b0a5e21ac3e5801f05aa2d3c16f9515173106fe5ce80ab0dea18ba0d8c4ff0a320c94297886b0f96071400fc30d003d05f617f825f2ad9007e12f8c04801f007c008800f02f9007e0d5800f003e34143b18d1f0a62218485f935b00222dd200fc00f2a32146400f8be51a22343c297885f10c242ec85f931b26ea344c61e8011037e2dcc2a98d06803f003c008801f036106fe3c38525086a143427c94792296457a00fd519003e14643ed81b596fe0b445ae401f8a3235145c084c50a5621943ee80ab04c23f12007ca79001e007c5f24097897a158a00fcd0500222dcc8658d12801f004453c85130f0a149427f8253012e4e340da9515270a50a42a786170dba007c0078be71a422dd468a8c3f037e146c0f38261097a0c0c10390f90a55003e27f8519001e2fa410584bd0b19003e00784bd16ee1534696400f8a3213fc28987850a56217c43091011072212c9d380a50b5603c4084800f079e13e421484511e8e34b204bc01114f2025a129c01114f21a442118253054a2f9a129c28904a62fd45f78663042e4132129c28904a6085482642a59a36160469042538cce19d46a1424fa73e4c6a121cc912a2a0b0c61e423b85be0b245b5423385be3752116c4ff038a0bfc0558c0522a2205c26f88390dea0f82112cb91180a206c4238531097a4e346b942199b0a02446c54217842a2fbc13a8b36842b09b41308b7c84172cdc0558be4837f34140558b7482fb05f40df85c30361070e3328d1a837f347c0df8be6836306bc5f940978386082c10980970362234c13088470ab22f92109d57517e9082eac3827104d22d0c5a28b39166a1ca427f95ae8387070c105851b012e234c42385310a5e15643b184db06762f92105c137023a2e0c91c8d12841334746908c930ec64e820e1c1c309b613fc0e9802f067607ae1648bd083a70b7c6b241c3ab0e070c28c90af22a2217c17f90bb038a4c6c0e6d2d3022507161648b6e8387070c2aa82df1b4d070e5ce8b6317321ca4a3b41af97ce2cdc0d78be4837f34149b98b74837b0b7c6d241bb85be361a0d8cb750b862cda0d7c5190fb505f66a48bf517064dcc68941679b522e74a578d6882a309ec13482711681011e0be804b008e16aa057c1672672089201fc163286a00fc0ed806b002a02bc0a8403f807e549c3d2414b897e06f40a54199a6e218140cc41a982664c5a0d1c4ff09fa35ba0cec4e523bd0666a928006832714c49cb80d8808710d402180690119010e021803f08cd01a6034806d265905be7a181af203105660d790268037006c0d881bb1ff9006e00d900c82a3058ca6990d481ab416c7af80d51f75052e0d48f3a828f08842c3821c828317a41fb413d877e13fc8b083db014a185c1dc4137898a351a098c52326f104be38585e50ef9049e30b945c820f14641df841481af168422240b584d2) (ReplayFast.packedGroup 6 0xb5443090bf1072217c88084ff2a421984001809f28ee1cd4398872d0e4e12cc187851b07c602d416e825d003a256c61b8bb9158a038c3c981e9062e443c0b285f30c2e186c3148c2d035a507c05f81b30ed21cdc09e9121053207c401b810710f248a491880e901ae3f2200ec09f28ee1cd43938c34801713fc001809f273612cc00e89f70a56218443287fd10721f7444b81271a86082c0d8829d04022e0c055942f0c4e09d41f083df0d4e1f2410280df05e643c427083c10786164c0a7803b02be01fc3f38737001603d414980628403144c14e878d1a8613fc04f84b3273614ac432889710c2212c42f884f06e61d6438395910c2e328408882cd15f2058cab794d304020ad48998d2d01e22074215941308a2113c2c885e10d9615d4199803f0dde097445092890d4d06c600e81b08417350c27f84b30a56218c3f28861217e217c4278d4910d24af43118b83189a1e3c36e83551a8e328408882cd15f2058c15a80f1020a04b469690cf010a1c8c104cd030bee1dd2093c01d024e0824a8a83728413007427f8003013e12cc9cd852b10c2049c4258c4d0412351ca14938d0dba53546964209803a0b12093c4ff0006027c259939b003a14ac43187e510c242fc6a48869170606c41b98ca102220b3457c85f3050a50d401f807d0dba04b43c780f1024d06c662680e785863282031c10f0f7100760738003013e13fc2ac885f10c242ec41c930f00c606c4a8a8243069e02ac10484ff26b2007430b8add192906c6001809f0ab2217c85d930f10c242fc07381b080c7000c04f855910c2212c41c80e709fe018c105938d28524e1436e8617045a53545a480ab26b230fa116cb7701564d6468a420b8ab2217c85d930f10c242fc0d8417d84162fcc0be8b3681cf000c04f939b09fe039c2ac885f21764c3c4309101049e326a073c003013e12cc2ac885f21764c3c073857d0459039e001809f0ab2217c85d930f10c242fc41c8ff9096613fc64f8c2701ce0c1464a80e30f26143430b86dd045a07a414083170772324c0d9813d05f60cc421b8a22845b2f341168c9280c7000c04f855910be42ec9878062854b03e40e6426f8e6a214a127cc930f060efc33190df2666104c23c82eb0fc1090eaaa8727193908b627f824e83132e549ad8d9c8093347c9ad8b74801f2d8465e856d0129000e007818926fe000c0248189045a54540b0422d8006004402482a5045a35c412141bb83760f8a121c24304de2e446b48d7304e2146439f426f859215045b04243861e0c2c65f422d800601240c4880702c106ee16481ba82c30b540b041bb84e22d820c4c003031201220b3c5010a81034e17f82fd1699012600181670486000c00880d30006003c0b38c910d0a344c189851b2a3234440088b730a5e0cb4ad788610cc21c8c85f95830dba06ec683881f097a21cc02480bf019603340e7836f038a541457441c5810609bc0cb4049859a012457441bb8a4a10d428684c92186127423281030581059e0018d0f05a232420b0c2c91855034e6888b731a1a14a4682404985060dd2001c003001e4dfc024409789fe2e045be8b750c4642bc42f886110ca440441c889702c24e9c06986a28093025c024816705fe13fc138861905be02543058da082cf059c024c00314f2025c02441318c4e350204bc0030262003a001c00309fe025c0dd81c505fe09c430c8ceb0616454428c8da2838b00440e241bb800613fc2a0800309fe025c1648011012a08ac5b140978006004427f809703760af413880ab270a08b430b830b05d2146466542bd800600440e281bb812e000c00884ff05aa15040dd951504ef0b245a341bb89fe000c2a08167802208ea06dc2df16ad025e04b801100060d440b34097800613fc2a08003002208ec2ac8861217e13fc00880970602089204bd5210cc20044ab6825d04ee0b245b68aab2a0e17cc30b8dd705c61b02001c00309fe06ec05580971a86189c06d835f0a5d036e4308839274e348204bc00f0006025c0dd80ab0a261e14292831709fe1564430886510721f74a1782bd064a189c13a93a707c20f7c06d80df0d360ef419880bf00fa13e4a398423086a10ec8c78aeb21e633d2192c6351a350af627f93850c2e4e9c10441bb80222df45c1855910be42ec08fc35716b9025e00180498022196c02480ab02fa350431385608093004432d8b7d23462e02001c4ff001e000c08f938d270a50a4a8a86170dba012404b88610a5e146428d8324812f13fc41c884b01564e9c1f084e1187e025c68a4049802201245ae411f823e0dec27f851b0a5e1f6c4328c9f01561f74196939d0cc22bdc2f9828303760b0c62541bb90e60dd405f81cf01b205a4a88411f80222e045ae8b83002213fc28d852f10c242fc1968661023e2ddc04d8b4910e60b3455685f3050653041ba80cb039e0dbc0b482b503c61b74044878f083e551208fc4350992508c024c2c31691000e1b984ff0022003c1b0834f0f1a1a5c28d852f10c2219441c87dd015650bc02492a500be21cc15e86f915aa06ec05f80cb019a04ec0e78193273208241b78169023e04949d391611f8e187c00141bb8506144c1a583750cfe06ea15ec00f06c213fc008834f0a3614bc430883910ca1f74a17804900be21cc95280ab0f1a1a5c64e8af5065a0c4c14186612b5e530415e8375017e)) (q (ReplayFast.packedGroup 6 0xb0c0b08c908193058461e40b38106099c0cb40ab8a02541a048cd0d01222dca017c00b015602cc0018d7b0192344c01780b3001603a468940c99b0a344c25985171b161b7c430886b217e1f2c10c839f05ba2e446048b0f04fe108c13d9050816702ac059800b0006027c25980af197232441878161019213f46598add0e2614c443587cb299a56645b040c9801602bc1158cb0815f12cc28d83130e6a02bc26c94168167002c28d800301be13642808d79096602ca055c00b019202ac2808d8b0f8e4e346c48d13059632fa064c0c9015613f427d800b01a64d5c9c6868c81a702ac06981a305be558a069c0c90016000c055809f0966034c43380f505ae50440888c2a81eb31741618cba81a7136426b8c9104862fe2064c003001602ac2808d790966136426b80b3997a02be987811104dd02ae00580ab015e344c16a8c61005f545401740ab815e002c05580d32a2a02cc06440d381560c3c28d800b1ff2034c06484b3037502be00580af01be0b2465f40e985aa318206fc0af0016000c06f809f0966020422388610e6a42fc65e830f0a36002c180832f0e12541c12e86dd0c2e0b7456c940b0375037e00580c90966111c39a82d518550326001809e816712cc22387270e6a32ea057c00b1a2602ae0058003013e020442f90bb261e3242031c4c507b900fe8af867d283a4bfc18d87870d9e1b5c2e582fb03ea521401f403799260d4c64740178dda5352005c0030016005c01b8063013e29e40598539044a09cc30c4097803e0892031c4ff14f2018c40b881b217e211c16380810311018e8af8661283a29e427f80630102218485f80af05924d6ca388b3480c70cfc031830105920c745b2825f17ad018e5d4801f183900de27f8003006e206c4238081013d00de001800b002e018c04b8a79013e145c055803705aa019c0f4831b0f0e0b2416e8c3715c653440b2827f039e0122055ca790156094c059c517006d02ae53c94710592025405586671991025e53c84ff283a457c0e58661013e145c259852d10d61f2c04b80af84a60b24055c87d1991025e45d82c928e20b740a08ab48103145c2e74063801629e400b800b09fe000c03181c90a2e12cc296886110d642fc3e5935b05be007c61282710c3250746e8406380c608ec00b40638016000c031915f25fe16bc07a406389fe018c00b800b283a020408982df002d020625985170a5a21ac3e582df28e20482031c0030391012618d814d24c9005e00584ff0006005c04f8517096614ac42f8861220220e485f8a7909fe01241df8063010202ac9ad813107c10206a31809680c750748af80b302f900fe6339264802f005c53c800a802f002c0e98517096613fc295885f2202213c43287dd01be018c18d8787015e07a4033803f193e0b3457b827f22be005ca68822f281a43542f681be807f000c00584ff03a612cc28b852b10be440442788650fba037c0318423015e1d6418d878722be198400b829d29a208bc2b281710e16402401f932b017e4994085853f255201d497f872302ae1204867909313ba3d6c218808107b100fe27f81d30966145c2958865112e346c6498623059a1a843e48aeb0b7a097401f40178d0e198403381e903a6145c293831b0f0e000c194932b017e499433b80e9022e005c14d80750caa1b64128933904fe05eca1e40af89fe12cc28b852b10c242fc41c80af17ce2fbc5f983bf159a085c95e878105ce02945dd929f28f210ac5f440af89fe14ac432889710be4404a31860f1a3e032468d40638a4e0c6c3c3941d0396457c2a285470c8a19848e087231176018c5e68111059a120455b8429050a02ba031c0630c1e2bac64994e5058630fa06fc00b01be4bfc8af85af000603d60f2875327ba1b5c03340dfa83a037c06ec0dd17e1037e27f81d30966145c295885f220203d406f810785a2324a031c2cd00c6324a07acd1d01bf518c30740638106167a00ec7870e0e503ca61863d0671002e001800b003a027c28b806302fe0b7c1648cef2a2a0d1a06bc02505aa2f2a031c00b0006027c28b801d00c605fc2be803705be0b24677951519e1018e04f941910d61f2c42f910105922f84a388cf11ff202544078cca80770bfc17e8b5a804b007c16a8b5a803b002c27f8003003a156404f94770a8221ac39387350f960b7401d8b6b121a2aac06f8b3500c6156416e8861217e13fca9086610006027ca3b87350e621cb439384b3053a0c3c28d87830602454c56680370e121e5412e85f30dba186c31494c11bae00942e2875b0e6e1e8408b88a310f2223c37981290cf6107c21583bf06e20e4c94f8ecd01ae39aa06fd47100c754545b6403b8ab20b7427f95210cc2027ca3b87350e4e00ec03187850a264d5c4cf8ae1062e059488794d1039d018e28d84ff00c6037c04a80370456332206fc861217e15f455a8bdf050a17cc38486dd007d018e676899f0afa00da01dc55910d61f2c27f809f28ee1cd4132858128e202547fc8cc8806f0c045668538803b007400582d509fe000c04f94770e6a30cc1158c2c803b002c2ac82d510c220e4001809f09fe51dc3938541003a3fe45ab9429271a4e1436e8b510c2e073407885ab014a4d645a7401d80160b5427f8003013e51dc39a8541168e002c16a84ff0006027ca3b8735003a0c0461b401d8d2e002c2ac886b0f96) (q (ReplayFast.packedGroup 6 0x4d84059886110ca2be442587dd02fa09741098db3017a074a0bec64709fa056c53b80a51a0616ac20e80f105da101a0bdc7c902c3199c690410d801e00d42d988670b86347468a84fd0df2324a01ac00f006a05ec0b0817d100e555c00883150a36170c68f8d1516ea12f435783072072217c43080e3100a42fc30b95830dba068a029c0a50152029c934802900a604320d1c72326522dd413081e7192606b405f81a30eea4e2cab741ad857608d20d1d329100e144400380b103130f2c204840b24d2107417a8489055d05f60e480af0b86324a0b0c03502f605840e488072aae170c0be41618b8602bc0b0817d8b02346a0bdc5c30ec6347c280851b0a5a217c85d884c82c3140464f4035801e35243c08501006a05840bd81c903a6201c5c18213194234b40f38307062212f41af811d0a5a065c42f8085100a340c11a841d09963b6c15b417b9a9212cc0bd864b01760474a8680b30ecd05ee280808110ca1f7443090bf109612cc2888b8304260c1c3ca86171a4204740ad8a77014a340ca3c8139083a34b40788407085654b20b0cd491a8605840088807170634b40b2c4bd052105866a18d490a0207249cd84b30102125c42f886110c62e0c427884b0fca5314a2a80f11a5a073421586dd089e328408882cd219e11dc0968af90e460ddc10440359a92003c6a38137006a00441af81611a4100d66a480351a864e6c690811d01661d9c09881619706084c183815b06820294a3c8d2c806b1404ac4829110c22e0c42594c503a6515407880351a59056e06393988257490401a40d7a50a03fc075922a803b0c6c383801d0f32457c31d812a807f056c01f404f9b52199c6e940258592335200fc01f004a013a00fc01f004a0b7c06b41418a4a1e142db8f7b0c9a222206bcc6b10fa170c330915f1915007e00f80d72806003a093c4d11e82422a00fc00f01ae009416f814102c2007c40d8847024e13f46c8854b0b8636d401f8dbc82c32e642a585c3176600fc5db4127a15e049a0a0c71315ba51e4a8f8617014a18bc5cc854b1765048612e931c81af009406b81d304d20c3409040d784d20c3406b81c90243454c16f812081af09a418680030a4a035c2809471075a206c36e8847215e044c093c8370a61044e21a810528f2060c020943881af09a406b830d02260b7c5da8da51b760bfc28c84fd22a1044e001932910e6149421a810528f2060c05880b7008206dc7bd943907921c0438a805906ca4eb43a5823281af035c0e48269061a454c16f80af19d9035e2e182690006035c41b832f0379035e29285c304d20c3421a810528f2060c02094390dba0eb40de40bd82c60ab499880f10dba073204bc70d020a112a012c113001e009404b81d30ca6435c05e914f0dba2f040e680f12989025e0128097022604f45998127013e506443587cb14f20d2406b412785fe06ac5e585d5177d0096089800f2806025c2a58113027a049c0a0809f283221ac3e58a79004905060d58c6e824f146c2c0860104d613f430b82ff229e2d42089c1130602140404b800f04f655b4093814103a6145c164941922a64f9c43083090c2e0b7485f87090dba2f845dc8787156a058c99894d3052e1efa0a0c127012e044c2b68206824f025c13d81130ada152c186839f22a6206c0e988470a6212f45a7809f100e2e4a089c09704a6152c3fb40978226025c0938c85178a050453c8c868283170c6344127824e04f62d9800e824f0b246744097812e003c09395011791049e00785b304a5025e0078097024e21ac3e582c9003e30dca018b46824f003c04b9419013e06aca808c8d0b8631b204bc5b3012e049c43587cb05920b7400f8ae316da04c60b182850891049e2d9821b024e0b24656945319a5025e2d9809f03a606ac098886b0f96025a098c5b3024e04c42e185191abe1abc12c8dbe826316cc6d4851b0d5e364c12c8d50822714e416481130262072c0d5878d03921c2c2f285470a8a140400780810c8621ac3e5947105ba2ad40b581f90efa51342674131ab0e0b2408983010a020b740988be1156a146c09e8081096621841f180e3217e09c430b87090ba62cd209ec78d0392074c59a8271065e12f44038bd482631404a38881b108e0fe48578cca824f130c29841138a020b245dc94711036211c8578c2c81eb19a4337875c809b47d42a290e8807f457c0268681007d03a62928854808f144c9af8046809b12dc0264035885600d206fc7b50f66486c2d793dd0ea612149d840d386ce12bc2d8911504a902d62df85c906b500fe97f803f0ea50246a1b885e801f00bc53c80c9005e002c00181c9001e02441648d10812300bc293831b0006072400580c9001e044425987870a02020442f8861217e0b2405a809122be507433e86811a0a06bc8e08661018e1c8ca1b40b5801600bc0648003039212cc007811105920b3457482d11a1e058c05a80d324ca319c33b951b00524aa403a81df0cf217dc213882b19e5034e574816303ee140404088630fca218442584b3017e034c0788105025a341c04284230856113c9f6900881a7058c280808110c242fc42584b308961b7438691791a0e185c9299445014a064a05ad41d11765392007c4b30a2e32f464885010dbe0c04430886b217e1f2ca838709016a0b7430b86dd17a22b64a0e800f04fe502a064c00b0192) (ReplayFast.packedGroup 6 0x550415a400b87a2002a02bc5d90d621adc96c805880a7140427e8db6803f140427e8d92803b014c00e801f1776018402b80dc80c3002c5f24057826a06ac04f84b317de14c443187e510be213c04f851714f22fcc24b8b37298a02eca2a80f117d22f340e682cd0dba2adc998816300c2015a09acbf5005e04d45f8958910be42ec107413582822fbc28d8011166e05440c2849717e6143cac8861726a62f9a029c053003a007c5dd80dd11762f3409a82cd156d014e00e801f17762fd40178053029505060a0809e82972fd45f8815917e6219c5f484fd02950566280814b8df22f32029c5b300a607240a0c0af1799014e2d98011166e31f45f38185179a16cc5f98501126e42bc8a395af10c2219433086690cde1c8c3978807217e1f745f485370f2a1b7437486170a86050405f80528283201c5f484bd038a2adc2f9877909962f8c08dc08514ee07f40c940538dba201c5f484bd10e64ca43918bcd0f5e11c42d98bf3126e046ca3982ef05e24b640298725156e17ccab782b102d604cc02c92690b160df208dc873100e14449948115036e02dc0c441078016316a05ac00b187900d636c829a803b00d400e801f016a041a01fc617007d032662482d1184d02d6008809f0966145c53c8c4b0a0214b442f84b322be30fc33092ff184e031c39184c0806b007400f8107006a052c08d80c90a2231245a48289188e131414895891896217c432804722021f7405a8517187e031c333809702b629dc0268617014a07fc61d83bd299e3ffa05ac01f003a312c01a8c49020e027c0a08c41187e031c05a414b819229e46248b492376312c26282610a02052c04f851709620d044308865188242fc3ee87950c2e30fc063815b14ee02945d78c3a829729e46258501098a032461f8519215e04341a08861010a310485f8c3b02631074263847c806b007c00e8107169206ac8af8c3f013e198461384b3006904ae1a98386823709b41308b54820f007400f810682273cbc08d8f26820f30fc2e18c4c81bf0d4c0a9851d0cc21384411947a816b199c28c84bb26c2217c43288052202225c3ff84190f9208dc12586a5082e01942e085c9016a0f14151882d062222142cb8632817b0ecca4340978cce098c3e4407989e601e2048c16b184101e6284851f08d901360638416807f0ef4a2d4035862201e2018c41d034d007601a801f003a00c401f80110636457c97f93dd0b5e07b4281403f80620a240a8852706361e1c8af92ff27ba16bc30985030006024428880df20b500c63c38527007e013404b8031017a04c400740bd896614c443287dd017a51e405281071f8902f605e800e812f12cc28b8d1d1a3e025c007850116ea12c4183885f10c20d0442790bf1a2a560ca3c81050dba324ca1c872b022252fa03cc26103ce146406391b1101a202c26d88470a6901363c38527007e0724048800303a600c40268079017b02f4083c261036902f6063803f2aae146429688650fba22ec288810d02b629dc03e80a5027202f40f085f522fa33fa05ec31b085a52ac6b684092972028c0ef4079820e3472026d3290a4e1e1ca3c81131ef602c438a8880806300fc018804d012e031c2598471117602f41338078817b4e640cb80a500fa51e426880bd085a05bc03c40bd82b201e204bc4b30a2e347468f800f0a025314a2a852d01e204ac68a404d806212cc04b8aa7050e00fc45d804c812f2bac1668c92806300fc293831b0f0e07240e98199050e2a9c0188091009b031c0264091800612a49528105030607047bd404d8a62065c9cc886100fa029485f947902962fb2018cd1d15d60b3c649401d806a007c0488031003a02f4026815d012e22ec0bd825d02c905ee0b181db22be47cc2ae41658a32555c23880270a5a21943ee81630a4e0c6c0868fc500fa02940ef915f0f6e47cc200868e82bb013401880bd0512054425984711176031c9cc8197014a01f4a3c8f7d099e1094824404d80620074293831b0392074c0bd800302ba21cc3a2828902a24ca428888bb009a0ae408a813b036e02dc93481f307961a3c204840b0f6e10941d081e0817b007468f800f0a02059428b808102fa217c431809702c602eca62884f0fca345407880bd00ae324c030c4b311760444a09812d0e4601f4030947a82cb07240e9880702c9024601a801f00620074048817b19262b5406382670966020c0cb417b83a62d7404a8c930ade327a048c01f006a00c4145801d02f606a404882670302068a048c22915e62bdc259826d0cce024415d84a483530a2c68d8aeb010609b4a4541a3917640820becd1b1a3e125c5ba417b806a007c018801d035607220b8caad15e6125c57b41659a36347c5ba81651a2900c601f81ab039222ec09a80311926327c56a84b301061404133810c826b072c38585e50a8e15140d585272a1205ac0fc812f0b8a0abc09a81db03be133c954843f29565134a3a9264806306ac97f87231176072c385803f0392457c018817b02e219140d482e082f71984553817b291e08a4259809082f70b345754031839600c414340918222031c048853480631c2c01894e8827b19d40e14137908e20f43b74035803e00d2086c0c70ba214d2059c13b250900d601a800f0a1e043409e8d47026e219c69680b32806350c87e81510c2e05ea059d51f0c8e1b741af8d21023a)))) (q (q (ReplayFast.packedGroup 6 0x177c98585ad04b501ee18b814500f613bc1c9838d0809046604a80af0592350a08bcd150cc634b2069c51702e20b24035c09515c615b4555400da19207c2001c29d003a0034001806b01a6003c14182812abe11c4a0e87510ae651e418b9329039e006408b84d3012601be259806e822f0a0c140955f2652073c18b841d067a045c058c19d02890066058932905060a049b681a50d5a006208bc33d083a0a0c140955f027e4934a9b80790d620ed2069c00f053a0074006806b05065074001932908e23d04268875101a63fdc09d806e81a7495c045806d02d901ae035800e80730d2c01c825104ae19fc0cf871503f101ae0018471053a0074006941d0ea20c5c25981170ae600c4269804101a605bc09d814d03120d2c0f881a50e2a17a40354117800611c414e801d001a50743a88117027605b491b80d3083a0b6a08bc29d003a0034001857d08e250743a8811706961344259811902da3fdc06980872211046600184b308e2134477d813f00de05ec093406f8d9204cc037411788e213442599329022e04eca448ff6822f11c426884b326520c5c0c4816d012201b47fb4031883a0b6c0d2803108fd03ae33b9257022e01d479c40e58d060cea048cfad05ea07bc586837c80f30c5c99494b30422557c0e781d9064e096a035c16b0b1d00e617a809103f500ce03592ad1f5a4854a93401982662c34a938f9b07650036007829d003a0064066800d28f202cc05b400d853a00740068019047e0334065800308e20c5c2688f411df64ca41c24019801e00340018471053a007418b801922be4bfc120816480330034001851708e20a7400e83170a22006413f87510066219ca3c81050ae600e40a2928509da02dc0c7807902e61164056d09f030a0afc5af8ca9092e32b203cc317028a13b4269807b067a0e4c1b1846d033a1c5487481fb231500e600184b3000611c4006829d003a006404c8751006651e40d08039030a422c220842507ea0c8c83b9537029e0edc412900a8073000c238800d053a007400c8099027e1d440198573020a51e422081a109a60dc419e8199007202b41da910500f102b64128119056a0f2422a40798132041403c409983a254ca03cc37100ab3d6c0928f9900aa3f7c7e88fcd0bae3f6201cc29d0342110423884d306e20cf40cc810b020a51e4288851702f60fa4a48853109f2115442f84290562213c240832700723c9c7a981d71ecd00e60928fdb1fba3f447e6857108c100ce51c932908e213447a08fbb00663fd40b680390266039201ccf8d06fa03440368f5e80673bec28883d1053a00cc099807907d20fb47eb9077007206840c2809d213215c419b88290f861b240af87d080f304fc21f91b5056100ce09c8f2300dd00661e88317051a07dc0f4940328aa02eca6284d11e82028c77d8fbb1f1a402c1119259013200cc32891c5015a006484e406f80de3eea006c00f053a0074006800308e2056c14e801d001a0334001847100f24ca43a881cf250a13447a0881302da427c882845725160afc84b909b0d3a025203cc13b001b0a7400e800308e206042869479020a00343c3852722be4bfc932804900ce1a1c34494a30cb21d4c1bc870100f100360c09479053a0074006800308e20c5c3a880eb250a05240b7807b016e108c84a8ff308f641f203dc18f010e01ea075c181000611c414e801d001a1d442b9810528f20c5c0a680eb0cb207a4887816304a2087c0ea82b281d70a7400e8317000611c4006814d0e7a06043a8857301d611c40a484b32b760c8c19e811925520eda075c29d001a06840c08441000611c42698371067a06641e8801d062e053439e87510ae604140a480eb0325066634c814f1d8903ae14e801d062e1cf4001847109a6046419e8371027e0414a3c850d088206840d183b5255203ac27c846d013a1c5402c85910322066402dd08f20e2423402d9028834751e41f484550ea906667da8fbd1f7e3e6434f924680b715ac02d41938342089c14e9047207a3f3c0a7803920060cd40b5882100b21a4c0c89303204106161b895ba8303003c14e801d0006064c09f8181024f000c2388126830311c47a084d11df603540bdc5111e464aa409c80eb21a105be238818482db11c42688f41030104662f185ef00b10036006813b053a0074066800308e20464a3c9285016e003a08cc15b09a23d0408c8ff482b70c5c0b7915e8233032c066836f1fae00bc08c851124223d7a006c003053a007418b815b24ca05140c98105005e0a7400e82111f5a3cb4006825721c651e4433844107a251540bd817907ea18347b68f271ea605b47994193862e11c4932814909a23d047fa908108f61d4484f4149a20a052412a415b800611c414e801d02b63d0426881890de1056e18b8105029a08441ff873d04a2056c12b4189a652495c06a418588b2134c0c0cff5210211ec84f417b89de11c40bd82f504a2095c7d6806b21c643a46bf845909a63fda0bdc17b29ba54bc1a1819c82f713bc0a0819d227e118c229416fa5fe09340b2c6890a05012617a804882bb06442f181e0829b0bd40a640078796001a0add133033d056658e8b190a522ac20a5c0cd01960c5c0f181e1049205a41c2414984a2439487185b103f505060a483fa80070a7400e809f000604d618b88732652073c51c800681bb15242a2875680c3) (ReplayFast.packedGroup 6 0x31c42f88612202212c0a98017191e0d7416940598586327a00bcc9f002e325202bc13d02c1013628c804c80ab55c410940178a0a005a01ac0ed0069014e1f885c68093142442a403d85420a7c0e64039989e125c62940339a4e00b46a04031800246e45aa8b590a02062a016c369043500ae6268c49187601dc61340039a56000c5bb4007800e3402014c24522bd00966ca8c171a5a152c6dc401b9a9234846a182f91705006667e8cf51a7a323a00acb7d023e2e0a003ccf50a5233f2001cd270a523452000c00f000651540004003801e0a7400e80030002005400d870d050600949948007039e0062012c509087203fc06b802b08d9006614185090e1a0c5c00c8145020a13b40304019862e1c34994828318ce006495a802b29a6035c0148075278e096a00cc31705061424a3c8105042244cc09f846d003201e427986b30805006e14e801d000600043868025237a006c0128003053a007400a8001062e2cfc01c82f52265009614e801d0002000c284870d062e0414994821101220ad497592b5004900ae95a845d056900963a1846c802b003c00180010e1a0414a298425002a0a3415a81d100e1006e05981ce802b000c14e801d00024ca440381050e1a0c5c2e28b3f002a073c17a814d1e5a044a003c70d062e1494264825901ae01040e780071ef5003628580e88003003c00180250b660a7400e8317003617cc1418001008204d499484cf0056023406680e5031e076c0b5800d0ef900ae994831728a2078c0f08191031e0054006c6fb0019000614e801d004a006c14180030002021c04480150df600c200ac5c5078e0052000c2830be60c5c7be945102ba078c0c7800102d2052c51c83b3002a1bec0f8401b853a007401280b90006507418b802b026a4ca40488a39005a024c89b808b06e217c420e806d00921c2c37d81790372006c01e402d853a00740018025017200ac9948091147204d404f941d062e00cc02084cf025e05e41a6802d08d608f4899838500ae06549b5402d899e00b4ac282791e523fda019c29d003a0c5c0018025283a02e401581352652024451c85f1006601263ba801501ba05e4a6e94d3052e06e47cd8756806710742f8870b0df606e435e801907ad00ae14e801d004a02e40018053012600cc14e801d0006009405c9329012216cc0e48317009200ac9c340538062456c37d82972a5d00ae20e84cf005604bc2ec83590b4652ec0fd86fb29b9012602e80d503364e1a019c29d026a0072016cad7015e2c1a015c4cf09663d72012c003004a4bfc14e801d062e45248af831f02ae1c2c0d58527005605aca84877d020203ec26781d929b634ea015c025053a00748af8689062e000c8a487870b664ca4019802b051a0904067402b80064bfc14e801d062e45248af831f02ae1c8c0d58787009200b4a1d802a80670c5c06580cd049a0e12016d2ff24ca52648898f388057072428b822900ba05c4093852d10be213ca09811100d5009614e801d005600940f4827f01764352012c02b000616cc14e801d026a4ca401680250bee17842f684cf069a1ddc3ab82970fd208e4158402580560a7400e9329005a17140e78a39002a063c0018135013e12cc28883170efa1dd42678723251a096c17a82b101e204cc03d810b0a6212cc28b885f109e120426c941310c61f9409681190066045c223802480673f040688f92805b000c2d9829d003a00ac09a809f0966145c28883170e161bec01685f70bc21dac3b8804100b207c41e48295055246d409c80b7031e02b2016c0030e160a7400e802b026a027c2599329062e00b401980cb019a08fc1b78473070900ce37d813503421d64019877b212e3eec3ab950f0b6a064484d90812056104403288cd23b60dc4413403394721bec3859329026a16cc3b684cf00a606440194053862e07ec02c878b0e7a0e1415394da8067133c18b854f07f600cc04c83ab074a02c2019c371062e077c00090c905560bec12085bb071a0e4c02a402d80061bec38585b3053a00740158135013e12cc9948511062e00b406580cd028604ec0e7836f076603bc1be84730e7a0bec27981f102960fec1268249241e0dc4019877b0656425c82d90992102426c039902a80671db41cc85ba805b000c37d829d003a04d4016877b0eae543ca23402d853a007418b80030b66050437d870b0a2204d4267802d03b6078c0c883ab074a1fd2016c29d003a04d4267837109520c5c00185b302821bec385851107a2000486482ab03e21cf409c815d0322029403e839907560e9401684fd2aae014c13d8192805b027c28b852d10ca1f74828805b01b100ae001829d003a0c5c09a9329013e00cc0f480bb298a44cc05180fb043a50f40e7825d0c2e00b40158195024a006c12d805d0cc21f2408c4033a652144414e801d026a000c2d98317051a0244019806f0eea053c0a4825680df0374a6e82f5052e543c12b4033853a0074048828d013e000c18b870b0df600cc3b880bd011e01ba05ec25504a2169c0fd4091819603341b780bc80670a7400e80030e1605e406986fb0dba0a3404f83170122051427880eb006606540f882a90227183408940eb851a0a7400e82510036549c09380f10399034e146809f2a3603ac069414f85ea556ca6e41498b4e1aa4985928d0d161ddc1d483a30a65049e0ac8b10824b)) (q (ReplayFast.packedGroup 6 0x1bd4014402d8586326a014c53110ca225c13a86a30cc60b0c6494027803e000c01780070586327c04a8c95031a13f41528b5d0dba09d43cc86172b1e324a012c6631a3d007e00180e6803b073c51c81b68017002c17b873104fa04a2005c0f50461001e00e82d5003a0b0c5e68027000e170c001802f003a007c00584c305aa006e3b1802119e9002e00f8027000e0074014800b013e149416a800b013e000c01785110b86347c0078d1d0042132467a80432b35002e16a86970b86002c001802f062a146c4e58d1f0a020c1400780e30a5a0db481c8d1d10be219400d86710cd61cb401087dd04c218ac67a85430d36019405480a70f560a3c21980f3021e038200fc0070b86007400f84bd05aa345200fc0070b86146c00e8029003e00942964029806a009e00e80070a36170c01386af0052000c017802d0966027c0e98289007a0b540be402d803a001c2e180270a6100a66c788191a29009e42f90bb0bf60b5468d402590be42ec98d82d50641006e182831510be218485d90bf0f521e9c3c987950ce219ac39686eb0f61001e00e8025060a000c00d80270052027c0e9805505aa1404001802f1a421e740308861000e340a014c01b004e007401283050a02000c017871901020b5442f886110ca27dc690811d1a8e440485f87dd106a00843c987951a061b8c375808500c20d4c0a9838701b222c43368028804f00740128305013614040018d2d0b2a365200dc01d004a0c14280878d0006009c0e9801b0b2a368c2b68b9c804f009400e809b005a0c14280878d000600bc28b8081004e217c690811d1a86006c8808fb127ce02ec01f402d800634b46dc830d04d215b45d1915303a500960198003004a0074016801d05aa000c017958b01420072019c025000600bc019809f03a608541448691007a013c831403d8a4a1e147bd83cb28524e1404e83e70b564d0c22f8069030d00ce012801d000600b400e82d509661e1428b8003005e350c690811d00ae09b429893990f9204dc42f8865014a185c44d91010fba516c277804c804b00740128033006b000ca80802e804b0074001802d003a0a7400180250d2213f425e803503a6011c144803d1a86368c17e8594807b0854001853110ca1f7416a8b831a42015c04b8fc503fe400201ac0f9000600bc0e687c5000600d427e82d51a5900d610a8003010221843fe82d51a5a2e0c07c81cd03ce0c0c36e87990c2e00f41014033800600b616a8d488053220c3398736804f0c342c1400f8a02146c0314007a17e04c2001c003000e507400e40078002009c0018029001e32141808501000e2d54138857f18d1001e0e985170006003c0148c850a02009c003852f10c242fc05581070c2e1f02007c029004e000c00791bb005a14042b68b4f0a32062c1858b46805b009c00180291005003e0038067001e02ec29381e906321e1c97f915f041a1b5c18f8247028d00a6003800f0a7a017a013c003188e00a46258007004e30fc2948b49298a019c9b392fe8053001c01380030a7a0322013c0030169001e00e800385aa000c0d5806e800701bc53c8527013e000c003800f004e4de468d8d410a020c143ce886110ca42fc41a87950c2e00d4198833d025633f2013c06f14f200b40378a79013e145c003800f0006346c6a08bef0a020c143ce84b310be2184880884f217e01b43c9879519fa1b7430b833d289604cc02e40078006027c28b806f14f20a7434b800f004e00a4019817d000e0c1424b879d27ce219430b8835006a0cc419e812b16e100d6014805d0266181ca2584f3084a551a003c06f14f2027c28b8697053a000c0078027005200cc0be8b81096614c44328835006a0cc419e812b000d00d60378a790006027c007802700520a740198b8104ea12cc29888650fba00d444b869700ba185ca33403580de029434d8d010266512a019c31b0a4e1e1ca6281e900ce320407e81cf03b208340a680350f8251ec12e861707d61984ad684a90f91009e53c809f0a2e003c34b80030a1a149c3c3804b02fa054401984970a021e7459b806110be21945b891010fba225c013404b80de29e404f8517001e1a5c001850d0a4e0a74a6280bb01fa00cc28083050a5e4f9c4308617217e516c3c983c90dba01741a18123038e51ec34785a70ef100ce28b87871a3e2fcc259826d018e199c2988197026e217c4328085113644043ee8d01004f0cf40354003813e01bc53c8027000600cca0e802da2be072c330805a800701bc53c95570a2e14b443288970a4e0a7434b800f00a6012c001802d00a1012e18d8787298a02ec0f4912102120b94025825d0446185c328863f0d46071ca3e4053801e144434b8053000600b407c807280a7145c00785112aae14b443288970fba217c880829d0f0e531405d80f100e60c1401693e71a2a2fa430b80c700d6199c20b80530d7d01ceaab85170a5a219444b87dd10c2212c42f91010f0e34ac68f8bf30856113c198806a80e3125c5bb405194f20162026c50b1f8a199c03580a5009a0cf42d583bd00a101be14e805e80db031c06f406b84da199c7e2804d0d4602941de861729f613e2032c07f0186065a010c5f1083a113419e84cd06460ec403680b722ba00846be4061810a130c086405da8b64e3c266959e80b7151c2a281c900b2140400784b30c860b0c6498bcd0a6a) (q (ReplayFast.packedGroup 5 0x149400f80490062002401c401f96ae320c0f58c6a801b005c00c830f0022002c0008003005e007c0128531004e21ac04f87cb001a008c06d4027802e006400f800b000202bc6168c3303d62d1a012c30f0a36002c1b58030803f005c00c800b0002000c017800703a606340578c330c6230da004c1830646002408181d880330004001817f002f00440058001000600bc00b851b003212cc26284c303a6027c6238b49189230ec24b943f0e0a312a00ec017015e002c0008c26802f002c00080168023002c0008003003a004425984bd03a631d46388b5103d6318a008c01d0016000400f830f0a6221ac3e58023004a004413b4025803e0074187853110be42ec43587cb0046218485f800b0002027c057802516aa33345a7402580160004001802f000e07a40c680bb186e0cbc09080aa803f0074001800102fd007600580010032006e25e8c40803300040058c47002e14c442f90bb184e34f461f40178006313200ad5011895002e16a800a801f032c51c400b803e000c0178511000e00943c68501060a00540ee800b095212cc26181c9001e10d400d879d10c242fc3c986dd2b5a11a41a280fd0a4a00740ec400f860a003c04d85010002000c01780071a52542c20e85f11a2a1e7443090bf0f2a185c00b82830d82148464a401796ee05dc576400b800e000c0178015004a0c1400f85010f1a146c288852d10c242fc3c986dd0032009c010804100160724264843521861494ad6810301fa04cc7bd8043039e0f945b3400b802a007c0128007000600bc0ee8019001e0c1407185010a3614b443090bf0f26009c01086e30dd6219441a869700020b0c5ae861d002e068464780371312324c042800a802f000c0178175012600a400b8ae711c602141a9800b80160e2200bc083002d00a60498cf515d6021400b40278002017a00cc09b0059001634b83710009005e0aa8f32802b0094182801f013614043c6851b000600bc00a84b30986074c0e480170a5e217c43090bb217e1e4c3d68018802f01c46934015803e146c012800f000e000c0178001060a038c30b85010a5a218485f87930dba005c013885f21760b0c0018015092e326a013c1e90176088c110827f05b2342c02e8af4802f007c28d80250a0214b4430884b01361e34693849716ee074c1618016804b009401a8058800b001420e84cb0be2421a012c02500b2000c0178001004e027c006805e804f001c001802f031a007c25982c30a6202545ae8c9310be09d433190bb0f921e5c30b914f1939009600f802703a600a46a08c9f2aae00941964029805212f4016c2c3192900a6001801f0a62217c85d8015005a) (ReplayFast.packedGroup 4 0x4003800480030b5400182c90001001e1618006800b000c0024001800230c2003c001193100160008c4480070114000c00b0002000c0178007001207740068005001e004400984c5098600540108c5302ce2d2a00acb5702ce3222009c0050002001c001802f00120774006830f001614c443587cb004609da007c005001a000c0178007001207740058001002612f45a8950102ce003a009c00d000a000c01780070012077400580010022003c197827104ed003e6398b5909fa1502002c00900160004001802f000a003c26284c31892008461d400f800a0034001802f000e00240ee800f062e002c000801d013e2d24298886110ca42fc3ee8015189646ec280958301c61b74a1f8c3b023602fca398115002600aa00ac78d0029001600580010036003428d8003005e001c00481dd00160004008801d013e258c6208b49187e312c8dd95570d5e0d04071886110ca218c624862b0c3a42fc3ee87e52b061b846138313065a505c33780050f3e30ec042811b181a031406080f7085d0046001802f2a020022006c003005e001c00481dd001600045ad8c6f0a32313401d82712a0232342809151061630e2004c007000600bc007800b0002004400b80190a360c3c00684a90966131426181d3013e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35614 : (runProg 6 (evenMask 217) (s35614,get4 s35614 0) p35614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [12] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h64 h72 h76 h78 h79 h80 h91 h94 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35614 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3533,Z7508,(R u1 Z3 1)⟩,⟨Z1116,(R Z4559 u103 103),Z1116,Z1116⟩,⟨Z1969,Z5552,Z1969,Z1969⟩,⟨Z2679,Z6012,Z2679,Z2679⟩⟩,⟨⟨(R u12 (R u8 Z152 8) 12),Z3800,(R (R Z7781 u64 64) u128 128),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1231,(R Z4703 u112 112),Z1231,Z1231⟩,⟨Z2212,(R Z5646 u112 112),Z2212,Z2212⟩,⟨Z2818,Z6412,Z2818,Z2818⟩⟩,⟨⟨(R u78 Z502 78),Z4308,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1504 29),(R Z5377 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),(R Z5715 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2982,Z6668,Z2982,Z2982⟩⟩,⟨⟨Z941,Z4463,Z941,Z941⟩,⟨Z1833,(R Z5462 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R Z5809 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6981 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R (R Z7577 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1145 u94 94),(R Z4603 u112 112),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5577 u112 112),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2746,Z6108,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R (R Z7839 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u28 Z1322 28),Z4730,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2238,(R (R Z5662 u91 91) u96 96),Z2238,Z2238⟩,⟨(R (R Z2861 u40 40) u64 64),Z6476,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4350 u112 112),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5404,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2396 45),(R (R Z5731 u96 96) u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z2998,(R Z6740 u40 40),Z2998,Z2998⟩⟩,⟨⟨Z989,(R (R Z4494 u91 91) u112 112),Z989,Z989⟩,⟨Z1857,(R Z5489 u112 112),Z1857,Z1857⟩,⟨(R u49 Z2589 49),(R Z5832 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3211,(R (R Z7067 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,Z7654,(R u65 Z64 65)⟩,⟨Z1178,(R Z4640 u103 103),Z1178,Z1178⟩,⟨Z2136,(R Z5601 u96 96),Z2136,Z2136⟩,⟨Z2771,Z6193,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z304 8),Z3875,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u28 Z1414 28),Z5338,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2259,(R (R Z5681 u91 91) u103 103),Z2259,Z2259⟩,⟨Z2889,(R (R Z6565 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4390 u103 103),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1753,Z5427,Z1753,Z1753⟩,⟨(R u49 Z2502 49),(R Z5748 u96 96),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3028,(R Z6821 u40 40),Z3028,Z3028⟩⟩,⟨⟨Z1008,(R Z4515 u96 96),Z1008,Z1008⟩,⟨(R u45 Z1879 45),Z5514,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2639,(R Z5853 u112 112),Z2639,Z2639⟩,⟨Z3327,(R (R Z7169 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R (R Z7681 u64 64) u128 128),(R u1 Z102 1)⟩,⟨(R u8 Z1204 8),Z4671,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2180,Z5624,Z2180,Z2180⟩,⟨Z2787,Z6253,Z2787,Z2787⟩⟩,⟨⟨Z429,(R Z4268 u91 91),Z429,Z429⟩,⟨(R u28 (R u12 Z1433 12) 28),(R Z5360 u91 91),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u45 Z2306 45),(R (R Z5699 u91 91) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2952,(R Z6612 u40 40),Z2952,Z2952⟩⟩,⟨⟨Z908,(R Z4424 u91 91),Z908,Z908⟩,⟨Z1800,(R Z5445 u91 91),Z1800,Z1800⟩,⟨(R u113 Z2520 113),(R Z5789 u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u28 Z3061 28),(R (R Z6873 u64 64) u128 128),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z4535 u96 96) u112 112),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1948 u40 40),(R Z5531 u91 91),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2663,Z5926,Z2663,Z2663⟩,⟨Z3401,(R (R Z7319 u64 64) u128 128),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,(R (R (R Z7545 u40 40) u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z1121,Z4568,Z1121,Z1121⟩,⟨Z1974,Z5558,Z1974,Z1974⟩,⟨(R u49 Z2687 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z183,Z3814,(R Z7798 u40 40),Z183⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4708 u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2220,Z5650,Z2220,Z2220⟩,⟨Z2831,Z6424,Z2831,Z2831⟩⟩,⟨⟨(R Z509 u76 76),Z4312,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1553,(R Z5382 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2360 109),(R Z5719 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2986,(R (R Z6688 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z959,(R (R Z4469 u91 91) u96 96),Z959,Z959⟩,⟨(R Z1843 u40 40),Z5475,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2556 113),Z5815,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7015 u40 40) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R (R Z7611 u40 40) u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1154,Z4616,Z1154,Z1154⟩,⟨Z2083,(R Z5588 u91 91),Z2083,Z2083⟩,⟨Z2751,Z6136,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z259 8),Z3850,(R (R Z7848 u64 64) u128 128),(R u8 Z259 8)⟩,⟨Z1343,Z5314,Z1343,Z1343⟩,⟨Z2242,(R Z5668 u91 91),Z2242,Z2242⟩,⟨Z2867,(R (R Z6492 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4362,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5411 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5735 u96 96),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3006,Z6766,Z3006,Z3006⟩⟩,⟨⟨(R u28 Z994 28),(R Z4499 u91 91),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1861,Z5497,Z1861,Z1861⟩,⟨(R u113 Z2603 113),(R Z5837 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3235 u64 64),Z7101,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R Z7660 u40 40),(R u65 Z68 65)⟩,⟨Z1186,(R Z4646 u103 103),Z1186,Z1186⟩,⟨Z2151,(R Z5605 u96 96),Z2151,Z2151⟩,⟨Z2775,Z6205,Z2775,Z2775⟩⟩,⟨⟨(R Z326 u15 15),Z3879,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5342,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2271,(R (R Z5685 u91 91) u103 103),Z2271,Z2271⟩,⟨Z2893,Z6573,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4402 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1760,(R Z5432 u96 96),Z1760,Z1760⟩,⟨(R u113 Z2508 113),(R Z5752 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3037,Z6826,Z3037,Z3037⟩⟩,⟨⟨Z1019,(R Z4520 u96 96),Z1019,Z1019⟩,⟨(R u109 Z1905 109),Z5519,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2645,Z5860,Z2645,Z2645⟩,⟨Z3335,Z7182,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7734,(R u65 Z116 65)⟩,⟨(R u8 Z1209 8),Z4679,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2185,(R Z5628 u103 103),Z2185,Z2185⟩,⟨Z2801,Z6268,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z446 65),Z4273,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1474 29),(R Z5364 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R Z5703 u91 91),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2963,(R (R (R Z6625 u40 40) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z923,(R Z4428 u96 96),Z923,Z923⟩,⟨(R Z1813 u103 103),(R Z5450 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2524 49),(R Z5795 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u28 Z3072 28),(R (R Z6883 u64 64) u128 128),(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4540 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1954,(R Z5535 u96 96),Z1954,Z1954⟩,⟨Z2667,Z5964,Z2667,Z2667⟩,⟨Z3489,Z7341,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7563 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1127,Z4580,Z1127,Z1127⟩,⟨Z1996,(R Z5565 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6061,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3823,(R (R (R Z7814 u40 40) u64 64) u128 128),(R Z191 u76 76)⟩,⟨(R u29 Z1266 29),Z4716,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2225,(R (R Z5654 u91 91) u96 96),Z2225,Z2225⟩,⟨(R Z2837 u103 103),Z6440,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4324 u91 91),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),(R Z5390 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5723 u96 96),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z2990,Z6704,Z2990,Z2990⟩⟩,⟨⟨Z969,(R Z4474 u91 91),Z969,Z969⟩,⟨Z1848,Z5480,Z1848,Z1848⟩,⟨Z2575,(R Z5820 u103 103),Z2575,Z2575⟩,⟨(R Z3180 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R (R Z7629 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1166,(R Z4624 u103 103),Z1166,Z1166⟩,⟨(R u45 Z2095 45),(R (R Z5593 u91 91) u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2757,Z6152,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z282 78),Z3855,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5320,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2248,(R (R Z5672 u91 91) u103 103),Z2248,Z2248⟩,⟨Z2873,Z6541,Z2873,Z2873⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4370,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1712,Z5416,Z1712,Z1712⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5739 u96 96),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3016,Z6794,Z3016,Z3016⟩⟩,⟨⟨(R u28 Z998 28),(R Z4504 u91 91),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1865,(R Z5501 u112 112),Z1865,Z1865⟩,⟨(R u113 Z2613 113),(R Z5843 u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3258 u128 128),Z7113,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3719,(R (R (R Z7666 u40 40) u64 64) u128 128),Z87⟩,⟨Z1195,(R Z4655 u112 112),Z1195,Z1195⟩,⟨Z2159,Z5614,Z2159,Z2159⟩,⟨Z2779,Z6220,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z354 8),Z3884,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u28 (R u12 Z1423 12) 28),Z5349,(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5690 u91 91),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u113 Z2927 113),Z6584,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4410,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z5436,Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R Z5766 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3048 u91 91),Z6842,(R Z3048 u91 91),(R Z3048 u91 91)⟩⟩,⟨⟨Z1027,(R (R Z4524 u96 96) u103 103),Z1027,Z1027⟩,⟨Z1924,(R Z5523 u91 91),Z1924,Z1924⟩,⟨Z2651,Z5869,Z2651,Z2651⟩,⟨Z3373,(R (R Z7256 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R (R (R Z7747 u40 40) u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u8 Z1215 8),Z4684,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2189,Z5634,Z2189,Z2189⟩,⟨Z2805,Z6280,Z2805,Z2805⟩⟩,⟨⟨Z459,Z4280,Z459,Z459⟩,⟨(R u93 Z1490 93),(R (R Z5368 u96 96) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R Z5707 u91 91),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2969,Z6636,Z2969,Z2969⟩⟩,⟨⟨Z927,(R Z4439 u103 103),Z927,Z927⟩,⟨Z1818,(R Z5454 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2528 49),Z5800,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3092,Z6947,Z3092,Z3092⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4546 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1961,(R Z5539 u96 96),Z1961,Z1961⟩,⟨Z2671,Z5989,Z2671,Z2671⟩,⟨Z3496,(R Z7370 u40 40),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,Z7571,(R u65 Z25 65)⟩,⟨Z1137,(R Z4592 u103 103),Z1137,Z1137⟩,⟨(R Z2002 u40 40),(R Z5572 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2737,Z6080,Z2737,Z2737⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R (R Z7826 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),Z4724,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2234,(R (R (R Z5658 u91 91) u96 96) u112 112),Z2234,Z2234⟩,⟨Z2841,Z6460,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z567 12),Z4336,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1594 93),Z5399,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2384 45),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z2994,(R Z6723 u40 40),Z2994,Z2994⟩⟩,⟨⟨(R Z984 u91 91),(R Z4479 u91 91),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1853,(R Z5485 u103 103),Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R Z5824 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7052 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z7646,(R u1 Z44 1)⟩,⟨Z1172,(R (R Z4632 u103 103) u112 112),Z1172,Z1172⟩,⟨(R u109 Z2116 109),(R Z5597 u91 91),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2764,(R (R Z6168 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨(R u28 Z1368 28),Z5330,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2253,(R Z5676 u91 91),Z2253,Z2253⟩,⟨Z2882,Z6552,Z2882,Z2882⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R Z4378 u96 96),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨Z1736,Z5422,Z1736,Z1736⟩,⟨(R u49 Z2493 49),(R (R Z5743 u96 96) u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3022,Z6812,Z3022,Z3022⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4510 u91 91),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1869,(R Z5509 u91 91),Z1869,Z1869⟩,⟨(R u113 Z2617 113),Z5849,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3317,(R (R (R Z7151 u40 40) u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,Z7671,(R u1 Z91 1)⟩,⟨Z1199,Z4664,Z1199,Z1199⟩,⟨Z2174,Z5619,Z2174,Z2174⟩,⟨Z2783,(R (R Z6231 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3958,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5354 u91 91),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u45 Z2298 45),(R Z5695 u91 91),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u113 Z2939 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z904,Z4420,Z904,Z904⟩,⟨Z1788,Z5441,Z1788,Z1788⟩,⟨(R u113 Z2516 113),Z5776,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3052,(R Z6856 u40 40),Z3052,Z3052⟩⟩,⟨⟨(R Z1036 u92 92),(R Z4531 u96 96),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1943,(R (R Z5527 u91 91) u112 112),Z1943,Z1943⟩,⟨Z2659,Z5886,Z2659,Z2659⟩,⟨Z3392,(R (R Z7282 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R (R Z7762 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1219,(R Z4696 u112 112),Z1219,Z1219⟩,⟨Z2203,Z5642,Z2203,Z2203⟩,⟨Z2809,Z6352,Z2809,Z2809⟩⟩,⟨⟨(R u12 Z475 12),(R Z4294 u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1497 93),(R Z5372 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5711 u96 96),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2975,(R (R Z6649 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z932,Z4455,Z932,Z932⟩,⟨Z1826,(R Z5458 u96 96),Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z5805,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3102 u92 92),Z6972,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1107,(R Z4550 u96 96),Z1107,Z1107⟩,⟨Z1965,(R Z5546 u112 112),Z1965,Z1965⟩,⟨Z2675,(R Z6000 u40 40),Z2675,Z2675⟩,⟨Z3505,(R (R Z7394 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R (R Z7511 u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z1117,Z4563,Z1117,Z1117⟩,⟨Z1971,Z5553,Z1971,Z1971⟩,⟨Z2680,Z6016,Z2680,Z2680⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),Z3810,(R (R Z7793 u64 64) u128 128),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1234,(R Z4704 u112 112),Z1234,Z1234⟩,⟨Z2217,Z5647,Z2217,Z2217⟩,⟨Z2820,Z6416,Z2820,Z2820⟩⟩,⟨⟨(R u78 Z503 78),Z4309,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1505 29),Z5379,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R Z5716 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2983,(R (R Z6672 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z954,Z4464,Z954,Z954⟩,⟨Z1834,(R Z5463 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2553 113),(R Z5810 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6994,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R (R Z7596 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1146 u94 94),(R Z4604 u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5581,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2748,Z6120,Z2748,Z2748⟩⟩,⟨⟨(R Z244 u77 77),Z3847,(R (R Z7841 u64 64) u128 128),(R Z244 u77 77)⟩,⟨(R u28 Z1323 28),Z4731,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2239,(R (R Z5664 u91 91) u103 103),Z2239,Z2239⟩,⟨(R (R Z2864 u40 40) u64 64),Z6480,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z4352 u112 112),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5405,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2420 109),(R Z5732 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z2999,Z6742,Z2999,Z2999⟩⟩,⟨⟨Z990,(R (R Z4496 u91 91) u112 112),Z990,Z990⟩,⟨Z1858,Z5493,Z1858,Z1858⟩,⟨(R u49 Z2590 49),(R Z5834 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3232 u64 64),Z7083,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,Z7655,(R u65 Z65 65)⟩,⟨Z1180,(R Z4642 u103 103),Z1180,Z1180⟩,⟨Z2144,(R Z5602 u96 96),Z2144,Z2144⟩,⟨Z2772,Z6196,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z306 8),Z3876,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5339,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u12 Z2260 12),(R (R (R Z5682 u91 91) u103 103) u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2890 u128 128),(R (R Z6567 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4392 u103 103),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1755,Z5428,Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R Z5749 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3030,Z6822,Z3030,Z3030⟩⟩,⟨⟨(R u28 Z1009 28),(R Z4516 u96 96),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u45 Z1880 45),Z5515,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2640,(R Z5856 u112 112),Z2640,Z2640⟩,⟨Z3328,(R (R Z7171 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R (R Z7684 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1205,Z4672,Z1205,Z1205⟩,⟨Z2182,(R Z5625 u103 103),Z2182,Z2182⟩,⟨Z2795,Z6256,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z434 65),(R Z4269 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),(R Z5361 u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),(R (R Z5700 u91 91) u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2953,(R Z6616 u40 40),Z2953,Z2953⟩⟩,⟨⟨Z920,(R Z4425 u96 96),Z920,Z920⟩,⟨Z1801,(R (R Z5446 u91 91) u103 103),Z1801,Z1801⟩,⟨(R u113 Z2521 113),(R Z5790 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u28 Z3062 28),(R (R Z6877 u64 64) u128 128),(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩,⟨⟨(R Z1041 u92 92),(R (R Z4536 u96 96) u112 112),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1950 u40 40),(R Z5532 u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2664,Z5942,Z2664,Z2664⟩,⟨Z3403,Z7320,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R (R Z7551 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1122,Z4573,Z1122,Z1122⟩,⟨Z1975,(R Z5560 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z6033,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3817,(R (R (R Z7802 u40 40) u64 64) u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1252 u72 72) u96 96),Z4709,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z2222,Z5651,Z2222,Z2222⟩,⟨(R Z2834 u103 103),Z6428,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z512,Z4314,Z512,Z512⟩,⟨(R u29 Z1554 29),Z5383,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),(R (R Z5720 u96 96) u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2987,Z6692,Z2987,Z2987⟩⟩,⟨⟨Z960,(R (R Z4470 u91 91) u96 96),Z960,Z960⟩,⟨Z1845,(R Z5476 u112 112),Z1845,Z1845⟩,⟨(R u113 Z2557 113),Z5816,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7019,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R Z7617 u64 64) u128 128),Z35⟩,⟨Z1155,Z4618,Z1155,Z1155⟩,⟨(R u45 Z2084 45),(R Z5589 u91 91),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2752,(R Z6140 u40 40),Z2752,Z2752⟩⟩,⟨⟨(R u8 Z263 8),Z3852,(R (R Z7851 u64 64) u128 128),(R u8 Z263 8)⟩,⟨Z1353,(R Z5315 u91 91),Z1353,Z1353⟩,⟨Z2243,(R Z5669 u91 91),Z2243,Z2243⟩,⟨Z2869,Z6533,Z2869,Z2869⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4364,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5412,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5736 u96 96),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3009,Z6770,Z3009,Z3009⟩⟩,⟨⟨Z995,(R Z4500 u91 91),Z995,Z995⟩,⟨Z1862,Z5498,Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z5839,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3237,(R (R Z7106 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R Z7662 u40 40),(R u65 Z69 65)⟩,⟨Z1187,(R Z4648 u103 103),Z1187,Z1187⟩,⟨Z2156,(R Z5606 u96 96),Z2156,Z2156⟩,⟨Z2776,Z6208,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z340 79),Z3880,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1420 28),(R Z5344 u103 103),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2276,(R (R Z5686 u91 91) u103 103),Z2276,Z2276⟩,⟨(R u49 Z2895 49),Z6576,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4404 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,Z5433,Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z5754,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3042,(R (R Z6828 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z1021,(R (R Z4521 u96 96) u103 103),Z1021,Z1021⟩,⟨(R u109 Z1906 109),Z5520,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2646,Z5861,Z2646,Z2646⟩,⟨Z3339,(R (R Z7187 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,Z7735,(R u65 Z117 65)⟩,⟨Z1210,Z4680,Z1210,Z1210⟩,⟨Z2186,(R Z5629 u103 103),Z2186,Z2186⟩,⟨Z2802,Z6269,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z447 65),Z4275,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1475 29),(R (R Z5365 u96 96) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),(R Z5704 u91 91),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2964,(R (R (R Z6627 u40 40) u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨Z924,Z4431,Z924,Z924⟩,⟨(R Z1814 u103 103),(R Z5451 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2525 49),Z5796,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3080,(R Z6893 u40 40),Z3080,Z3080⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4542 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,(R Z5536 u96 96),Z1956,Z1956⟩,⟨Z2668,Z5968,Z2668,Z2668⟩,⟨Z3491,(R (R Z7342 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R Z7565 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1128,Z4584,Z1128,Z1128⟩,⟨(R Z1998 u40 40),Z5568,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2720 113),Z6068,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3826,(R (R (R Z7816 u40 40) u64 64) u128 128),(R (R Z192 u72 72) u76 76)⟩,⟨(R u29 Z1273 29),Z4718,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2230,(R (R (R Z5655 u91 91) u96 96) u103 103),Z2230,Z2230⟩,⟨(R Z2838 u103 103),Z6444,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4326 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1566 29),(R (R Z5392 u103 103) u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5724 u96 96),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z2991,(R (R Z6708 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z972,(R Z4475 u91 91),Z972,Z972⟩,⟨Z1849,(R Z5481 u103 103),Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R Z5821 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3181 u64 64),(R (R Z7033 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R (R Z7631 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1167,(R Z4627 u103 103),Z1167,Z1167⟩,⟨(R u45 Z2096 45),(R Z5594 u91 91),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2759,Z6156,Z2759,Z2759⟩⟩,⟨⟨Z283,Z3856,Z283,Z283⟩,⟨(R Z1358 u94 94),Z5327,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u12 Z2249 12),(R Z5673 u91 91),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2876,Z6543,Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4373 u91 91),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1723,Z5418,Z1723,Z1723⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5740 u96 96),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3017,(R (R Z6805 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨Z999,(R Z4506 u91 91),Z999,Z999⟩,⟨Z1866,Z5503,Z1866,Z1866⟩,⟨(R u113 Z2614 113),(R Z5846 u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3260 u128 128),(R (R Z7117 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z7667,Z88⟩,⟨Z1196,Z4659,Z1196,Z1196⟩,⟨Z2162,Z5615,Z2162,Z2162⟩,⟨Z2780,Z6224,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z356 8),Z3885,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u28 Z1424 28),Z5351,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5691 u91 91),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u113 Z2928 113),Z6588,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,Z4414,Z883,Z883⟩,⟨Z1770,Z5437,Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R Z5767 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3049 u91 91),(R (R Z6847 u64 64) u128 128),(R Z3049 u91 91),(R Z3049 u91 91)⟩⟩,⟨⟨Z1028,(R Z4527 u96 96),Z1028,Z1028⟩,⟨Z1930,(R (R Z5524 u91 91) u103 103),Z1930,Z1930⟩,⟨Z2652,Z5871,Z2652,Z2652⟩,⟨Z3375,(R (R Z7264 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,Z7748,(R u65 Z127 65)⟩,⟨Z1216,Z4687,Z1216,Z1216⟩,⟨Z2197,Z5636,Z2197,Z2197⟩,⟨Z2806,Z6284,Z2806,Z2806⟩⟩,⟨⟨(R u12 Z462 12),(R Z4284 u103 103),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1492 93),(R Z5369 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R Z5708 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2970,Z6640,Z2970,Z2970⟩⟩,⟨⟨Z929,Z4447,Z929,Z929⟩,⟨Z1820,(R Z5455 u96 96),Z1820,Z1820⟩,⟨(R u49 Z2529 49),Z5801,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3099 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4547 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1962,(R Z5540 u96 96),Z1962,Z1962⟩,⟨Z2672,Z5992,Z2672,Z2672⟩,⟨Z3498,(R (R (R Z7376 u40 40) u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,Z7572,(R u65 Z26 65)⟩,⟨Z1140,Z4595,Z1140,Z1140⟩,⟨Z2003,Z5573,Z2003,Z2003⟩,⟨Z2742,Z6088,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R (R Z7829 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R Z1304 u91 91),Z4726,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2235,(R (R Z5659 u91 91) u96 96),Z2235,Z2235⟩,⟨Z2844,(R Z6464 u40 40),Z2844,Z2844⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4338 u103 103),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5400,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2385 45),(R (R Z5728 u96 96) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2995,(R (R Z6730 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨Z985,(R Z4487 u91 91),Z985,Z985⟩,⟨Z1854,(R Z5486 u103 103),Z1854,Z1854⟩,⟨(R u49 Z2586 49),(R Z5825 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7055,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,Z7647,(R u1 Z45 1)⟩,⟨Z1173,(R Z4634 u103 103),Z1173,Z1173⟩,⟨(R u109 Z2121 109),(R Z5598 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2768,Z6172,Z2768,Z2768⟩⟩,⟨⟨(R u78 Z293 78),Z3868,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u28 Z1369 28),Z5334,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2254,(R Z5677 u91 91),Z2254,Z2254⟩,⟨Z2885,Z6556,Z2885,Z2885⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4379 u96 96),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1737,(R Z5423 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2496 49),(R (R Z5744 u96 96) u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3023,(R (R Z6817 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4511 u91 91),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1870,(R Z5510 u96 96),Z1870,Z1870⟩,⟨Z2626,Z5850,Z2626,Z2626⟩,⟨Z3318,(R (R Z7157 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R (R Z7672 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1200,Z4667,Z1200,Z1200⟩,⟨Z2176,Z5621,Z2176,Z2176⟩,⟨Z2784,(R (R Z6232 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4254,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u28 (R u12 Z1429 12) 28),(R Z5357 u91 91),(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u45 Z2299 45),(R Z5696 u91 91),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2942,(R Z6601 u40 40),Z2942,Z2942⟩⟩,⟨⟨Z905,(R Z4421 u91 91),Z905,Z905⟩,⟨Z1789,Z5442,Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z5783,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3054,(R (R (R Z6862 u40 40) u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4532 u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1945 u40 40),(R Z5528 u91 91),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2660,Z5890,Z2660,Z2660⟩,⟨Z3393,(R (R Z7286 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R Z7769 u40 40),Z139⟩,⟨(R u8 Z1221 8),(R Z4697 u112 112),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2209,(R Z5643 u112 112),Z2209,Z2209⟩,⟨Z2810,Z6380,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z491 78),Z4297,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R Z5374 u103 103),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨Z2329,(R (R Z5712 u96 96) u112 112),Z2329,Z2329⟩,⟨Z2976,(R (R Z6652 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z933,Z4456,Z933,Z933⟩,⟨Z1827,(R (R Z5459 u96 96) u112 112),Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z5806,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6974 u40 40),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z1108,(R Z4551 u96 96),Z1108,Z1108⟩,⟨Z1966,Z5547,Z1966,Z1966⟩,⟨Z2676,Z6001,Z2676,Z2676⟩,⟨Z3506,(R (R Z7397 u64 64) u128 128),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R (R Z7530 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z1118,Z4564,Z1118,Z1118⟩,⟨Z1972,(R Z5554 u112 112),Z1972,Z1972⟩,⟨Z2681,Z6020,Z2681,Z2681⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3811,(R (R Z7795 u64 64) u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1240,(R Z4706 u112 112),Z1240,Z1240⟩,⟨Z2218,Z5648,Z2218,Z2218⟩,⟨Z2822,(R Z6420 u40 40),Z2822,Z2822⟩⟩,⟨⟨(R u78 Z504 78),Z4310,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1507 29),Z5380,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),(R (R Z5717 u96 96) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2984,Z6676,Z2984,Z2984⟩⟩,⟨⟨Z957,Z4466,Z957,Z957⟩,⟨Z1838,Z5464,Z1838,Z1838⟩,⟨(R u113 Z2554 113),Z5813,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7008 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R (R Z7604 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1147 u94 94),Z4608,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z5584,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2749,Z6124,Z2749,Z2749⟩⟩,⟨⟨Z247,Z3848,(R (R Z7842 u64 64) u128 128),Z247⟩,⟨Z1341,Z4732,Z1341,Z1341⟩,⟨Z2240,(R Z5666 u91 91),Z2240,Z2240⟩,⟨(R (R Z2865 u40 40) u64 64),Z6484,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4354,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5408 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z5733 u96 96) u112 112),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3000,(R (R Z6747 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R u28 Z991 28),(R Z4497 u91 91),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1859,Z5495,Z1859,Z1859⟩,⟨(R u49 Z2591 49),(R Z5835 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3233 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,Z7657,(R u65 Z66 65)⟩,⟨Z1181,(R Z4643 u103 103),Z1181,Z1181⟩,⟨Z2145,(R (R Z5603 u96 96) u112 112),Z2145,Z2145⟩,⟨Z2773,Z6200,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z307 8),Z3877,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u28 Z1417 28),(R Z5340 u91 91),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u12 Z2261 12),(R (R Z5683 u91 91) u103 103),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2891 u128 128),(R (R Z6568 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4396,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1756,Z5430,Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z5750 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3031,Z6823,Z3031,Z3031⟩⟩,⟨⟨Z1016,(R Z4518 u96 96),Z1016,Z1016⟩,⟨(R u45 Z1885 45),Z5517,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2642,Z5857,Z2642,Z2642⟩,⟨Z3331,(R (R Z7172 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R (R Z7686 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1206,(R Z4675 u112 112),Z1206,Z1206⟩,⟨Z2183,(R Z5626 u103 103),Z2183,Z2183⟩,⟨Z2796,Z6260,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),(R Z4270 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),(R Z5362 u91 91),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R (R Z5701 u91 91) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2958,(R Z6620 u40 40),Z2958,Z2958⟩⟩,⟨⟨Z921,(R Z4426 u96 96),Z921,Z921⟩,⟨Z1811,(R Z5448 u91 91),Z1811,Z1811⟩,⟨Z2522,(R Z5793 u103 103),Z2522,Z2522⟩,⟨Z3066,(R (R Z6880 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨Z1042,(R Z4538 u96 96),Z1042,Z1042⟩,⟨Z1951,(R Z5533 u96 96),Z1951,Z1951⟩,⟨Z2665,Z5956,Z2665,Z2665⟩,⟨Z3434,Z7323,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R (R Z7556 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1124,Z4576,Z1124,Z1124⟩,⟨Z1976,(R (R Z5561 u103 103) u112 112),Z1976,Z1976⟩,⟨(R u113 Z2713 113),Z6036,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3818,(R (R (R Z7807 u40 40) u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1253 u72 72) u96 96),Z4712,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2223,Z5652,Z2223,Z2223⟩,⟨Z2835,Z6432,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z515 12),(R Z4321 u91 91),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1555 29),(R Z5385 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5721 u96 96),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z2988,Z6696,Z2988,Z2988⟩⟩,⟨⟨Z962,(R (R Z4471 u91 91) u96 96),Z962,Z962⟩,⟨Z1846,Z5478,Z1846,Z1846⟩,⟨(R u113 Z2558 113),(R Z5817 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3158,(R (R Z7021 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R (R Z7622 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1158,Z4620,Z1158,Z1158⟩,⟨(R u45 Z2089 45),(R (R Z5590 u91 91) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2754,Z6144,Z2754,Z2754⟩⟩,⟨⟨(R Z272 u14 14),Z3853,(R (R Z7852 u64 64) u128 128),(R Z272 u14 14)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5316 u96 96),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u12 Z2246 12),(R Z5670 u91 91),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2870,Z6536,Z2870,Z2870⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4366,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5414,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5737 u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3011,Z6777,Z3011,Z3011⟩⟩,⟨⟨Z996,(R Z4502 u91 91),Z996,Z996⟩,⟨Z1863,(R Z5499 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z5840,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3254,(R Z7110 u40 40),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R Z7663 u40 40),(R u65 Z70 65)⟩,⟨Z1190,Z4651,Z1190,Z1190⟩,⟨Z2157,(R Z5607 u96 96),Z2157,Z2157⟩,⟨Z2777,Z6212,Z2777,Z2777⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5345,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2282,(R (R Z5688 u91 91) u112 112),Z2282,Z2282⟩,⟨(R u49 Z2907 49),Z6577,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4406,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,Z5434,Z1762,Z1762⟩,⟨(R u113 Z2510 113),(R Z5762 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3046,Z6839,Z3046,Z3046⟩⟩,⟨⟨Z1022,(R (R Z4522 u96 96) u103 103),Z1022,Z1022⟩,⟨(R u109 Z1917 109),(R (R Z5521 u91 91) u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2649,(R Z5863 u112 112),Z2649,Z2649⟩,⟨Z3341,(R (R Z7226 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R (R Z7740 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u8 Z1211 8),Z4681,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2187,(R Z5630 u103 103),Z2187,Z2187⟩,⟨Z2803,Z6272,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z452 65),Z4276,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1483 29),(R Z5366 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),(R Z5705 u91 91),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2965,(R (R (R Z6628 u40 40) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z925,Z4435,Z925,Z925⟩,⟨Z1815,(R Z5452 u91 91),Z1815,Z1815⟩,⟨(R u49 Z2526 49),(R Z5797 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3081,Z6910,Z3081,Z3081⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4543 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,(R (R Z5537 u96 96) u112 112),Z1957,Z1957⟩,⟨Z2669,Z5980,Z2669,Z2669⟩,⟨Z3493,(R (R Z7361 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,Z7568,(R u65 Z23 65)⟩,⟨Z1133,Z4588,Z1133,Z1133⟩,⟨(R Z1999 u40 40),Z5570,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2731,Z6073,Z2731,Z2731⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3827,(R (R (R Z7817 u40 40) u64 64) u128 128),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),Z4720,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2231,(R (R Z5656 u91 91) u96 96),Z2231,Z2231⟩,⟨(R Z2839 u103 103),(R (R Z6448 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4327 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1568 29),Z5397,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,(R (R Z5725 u96 96) u103 103),Z2382,Z2382⟩,⟨Z2992,(R (R Z6712 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z981,(R Z4476 u91 91),Z981,Z981⟩,⟨Z1850,(R Z5482 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2577 49),(R Z5822 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3182 u64 64),(R (R Z7035 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,Z7643,(R u1 Z42 1)⟩,⟨Z1169,(R Z4628 u103 103),Z1169,Z1169⟩,⟨(R u109 Z2110 109),(R Z5595 u91 91),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2762,Z6160,Z2762,Z2762⟩⟩,⟨⟨(R u78 Z290 78),Z3857,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5328 u91 91),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u12 Z2251 12),(R Z5674 u91 91),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2878,Z6544,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4374 u91 91),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1734,(R Z5419 u91 91),Z1734,Z1734⟩,⟨(R u49 Z2490 49),(R Z5741 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3018,Z6806,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z1000 28),(R Z4507 u91 91),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1867,Z5506,Z1867,Z1867⟩,⟨(R u113 Z2615 113),Z5847,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R Z3261 u128 128),(R (R Z7136 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,Z7668,(R u1 Z89 1)⟩,⟨Z1197,Z4660,Z1197,Z1197⟩,⟨Z2165,(R Z5617 u103 103),Z2165,Z2165⟩,⟨Z2781,Z6228,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z359 8),Z3886,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5352 u91 91) u96 96),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5692 u91 91),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u113 Z2933 113),Z6592,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z894,Z4416,Z894,Z894⟩,⟨Z1782,Z5439,Z1782,Z1782⟩,⟨(R u113 Z2514 113),Z5771,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3050 u91 91),(R Z6848 u40 40),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z1031,(R Z4528 u96 96),Z1031,Z1031⟩,⟨Z1931,(R Z5525 u91 91),Z1931,Z1931⟩,⟨Z2653,Z5872,Z2653,Z2653⟩,⟨Z3378,(R (R (R Z7271 u40 40) u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,Z7751,(R u65 Z128 65)⟩,⟨(R u8 Z1217 8),Z4690,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2198,Z5637,Z2198,Z2198⟩,⟨Z2807,Z6288,Z2807,Z2807⟩⟩,⟨⟨(R u12 Z463 12),Z4287,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 Z1493 93),(R Z5370 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R (R Z5709 u96 96) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2972,Z6644,Z2972,Z2972⟩⟩,⟨⟨Z930,(R Z4450 u112 112),Z930,Z930⟩,⟨Z1821,(R (R Z5456 u96 96) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2530 49),(R Z5802 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6959,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z1091,(R Z4548 u96 96),Z1091,Z1091⟩,⟨Z1963,(R Z5541 u96 96),Z1963,Z1963⟩,⟨Z2673,Z5993,Z2673,Z2673⟩,⟨Z3500,(R (R Z7382 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z7573,(R u65 Z27 65)⟩,⟨(R Z1142 u94 94),Z4596,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2068,Z5575,Z2068,Z2068⟩,⟨Z2743,(R (R Z6100 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R (R Z7831 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1307,Z4727,Z1307,Z1307⟩,⟨Z2236,(R (R Z5660 u91 91) u96 96),Z2236,Z2236⟩,⟨Z2847,Z6468,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z569 12),Z4343,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5401,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2393 45),(R (R Z5729 u96 96) u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z2996,Z6735,Z2996,Z2996⟩⟩,⟨⟨(R Z986 u91 91),(R Z4491 u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1855,(R Z5487 u103 103),Z1855,Z1855⟩,⟨(R u49 Z2587 49),(R Z5826 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7056,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R (R Z7651 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1175,(R Z4636 u103 103),Z1175,Z1175⟩,⟨(R u109 Z2122 109),(R Z5599 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2769,Z6184,Z2769,Z2769⟩⟩,⟨⟨(R Z296 u72 72),Z3873,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u28 Z1370 28),(R Z5335 u112 112),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u12 Z2255 12),(R Z5678 u91 91),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2887 u128 128),Z6560,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4380 u96 96),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1749,Z5425,Z1749,Z1749⟩,⟨(R u49 Z2497 49),(R (R Z5745 u96 96) u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3024,Z6819,Z3024,Z3024⟩⟩,⟨⟨(R u28 Z1006 28),(R Z4512 u91 91),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1871,Z5512,Z1871,Z1871⟩,⟨Z2628,Z5851,Z2628,Z2628⟩,⟨Z3325,(R (R Z7162 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z7676,(R u1 Z100 1)⟩,⟨Z1201,Z4668,Z1201,Z1201⟩,⟨Z2177,Z5622,Z2177,Z2177⟩,⟨Z2785,Z6244,Z2785,Z2785⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4258,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z5358 u91 91) u112 112),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u45 Z2302 45),(R Z5697 u91 91),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2946,(R Z6604 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z906,(R Z4422 u91 91),Z906,Z906⟩,⟨Z1791,(R (R Z5443 u91 91) u96 96),Z1791,Z1791⟩,⟨(R u113 Z2518 113),Z5785,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3055,Z6863,Z3055,Z3055⟩⟩,⟨⟨Z1038,(R (R Z4533 u96 96) u112 112),Z1038,Z1038⟩,⟨(R Z1946 u40 40),(R Z5529 u91 91),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2661,Z5902,Z2661,Z2661⟩,⟨Z3395,(R (R Z7291 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3795,(R (R (R Z7775 u40 40) u64 64) u128 128),Z141⟩,⟨Z1223,(R Z4699 u112 112),Z1223,Z1223⟩,⟨Z2210,(R Z5644 u112 112),Z2210,Z2210⟩,⟨Z2815,(R (R Z6400 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z492 78),Z4300,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1501 29),Z5375,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),(R Z5713 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2978,Z6656,Z2978,Z2978⟩⟩,⟨⟨Z934,Z4458,Z934,Z934⟩,⟨Z1828,(R Z5460 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R Z5807 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6977,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z1111,(R Z4552 u96 96),Z1111,Z1111⟩,⟨Z1967,Z5549,Z1967,Z1967⟩,⟨Z2677,Z6004,Z2677,Z2677⟩,⟨Z3528,(R (R Z7500 u64 64) u128 128),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3538,(R (R Z7538 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1119,Z4567,Z1119,Z1119⟩,⟨Z1973,Z5556,Z1973,Z1973⟩,⟨(R u49 Z2682 49),Z6024,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z177,Z3813,(R Z7797 u40 40),Z177⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z4707 u112 112),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2219,Z5649,Z2219,Z2219⟩,⟨Z2828,Z6421,Z2828,Z2828⟩⟩,⟨⟨Z505,Z4311,Z505,Z505⟩,⟨(R u29 Z1509 29),Z5381,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R Z5718 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2985,Z6680,Z2985,Z2985⟩⟩,⟨⟨Z958,Z4468,Z958,Z958⟩,⟨(R Z1840 u40 40),(R Z5473 u103 103),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2555 113),Z5814,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7009 u40 40),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7605 u40 40),(R u65 Z32 65)⟩,⟨Z1148,Z4612,Z1148,Z1148⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z5587 u91 91) u96 96),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2750,Z6132,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z250 8),Z3849,(R (R Z7847 u64 64) u128 128),(R u8 Z250 8)⟩,⟨Z1342,Z5313,Z1342,Z1342⟩,⟨Z2241,(R (R Z5667 u91 91) u112 112),Z2241,Z2241⟩,⟨(R (R Z2866 u40 40) u64 64),Z6488,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4356,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5409 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z5734 u96 96),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3005,(R (R Z6763 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨Z992,(R Z4498 u91 91),Z992,Z992⟩,⟨Z1860,Z5496,Z1860,Z1860⟩,⟨(R u113 Z2602 113),(R Z5836 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3234 u64 64),Z7095,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3686,(R (R Z7659 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1184,(R Z4644 u103 103),Z1184,Z1184⟩,⟨Z2150,(R Z5604 u96 96),Z2150,Z2150⟩,⟨Z2774,(R Z6204 u40 40),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z310 8),Z3878,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u28 Z1418 28),(R Z5341 u96 96),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2270,(R (R Z5684 u91 91) u103 103),Z2270,Z2270⟩,⟨(R Z2892 u128 128),(R Z6572 u40 40),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4399,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1759,(R Z5431 u91 91),Z1759,Z1759⟩,⟨(R u113 Z2507 113),(R Z5751 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3033,Z6824,Z3033,Z3033⟩⟩,⟨⟨Z1018,(R Z4519 u96 96),Z1018,Z1018⟩,⟨(R u45 Z1886 45),Z5518,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2644,Z5859,Z2644,Z2644⟩,⟨Z3333,Z7174,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R (R Z7687 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u8 Z1207 8),Z4677,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2184,(R (R Z5627 u103 103) u112 112),Z2184,Z2184⟩,⟨Z2797,(R Z6264 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),(R Z4272 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1471 29),(R Z5363 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),(R Z5702 u91 91),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2959,(R Z6624 u40 40),Z2959,Z2959⟩⟩,⟨⟨Z922,(R Z4427 u96 96),Z922,Z922⟩,⟨(R Z1812 u103 103),(R (R Z5449 u91 91) u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2523 49),(R Z5794 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u28 Z3067 28),(R (R Z6882 u64 64) u128 128),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4539 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1953,(R (R Z5534 u96 96) u103 103),Z1953,Z1953⟩,⟨Z2666,Z5960,Z2666,Z2666⟩,⟨Z3488,(R (R Z7331 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R (R Z7560 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1125,Z4578,Z1125,Z1125⟩,⟨Z1989,(R Z5564 u103 103),Z1989,Z1989⟩,⟨(R u113 Z2714 113),Z6040,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3821,(R (R (R Z7811 u40 40) u64 64) u128 128),(R Z190 u72 72)⟩,⟨(R u29 Z1260 29),Z4714,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2224,(R (R Z5653 u91 91) u96 96),Z2224,Z2224⟩,⟨(R Z2836 u103 103),Z6436,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4322 u91 91),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1557 29),Z5389,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),(R Z5722 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2989,(R (R Z6700 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z968,(R (R Z4472 u91 91) u96 96),Z968,Z968⟩,⟨Z1847,Z5479,Z1847,Z1847⟩,⟨Z2574,(R Z5819 u103 103),Z2574,Z2574⟩,⟨(R Z3179 u64 64),(R (R Z7026 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R (R Z7626 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1161,(R Z4623 u103 103),Z1161,Z1161⟩,⟨(R u45 Z2090 45),(R Z5592 u91 91),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2756,Z6148,Z2756,Z2756⟩⟩,⟨⟨(R u78 Z281 78),Z3854,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5317,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2247,(R Z5671 u91 91),Z2247,Z2247⟩,⟨Z2872,(R Z6540 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4368,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5415,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5738 u96 96) u112 112),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3012,(R (R Z6778 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u28 Z997 28),(R Z4503 u91 91),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1864,(R Z5500 u112 112),Z1864,Z1864⟩,⟨(R u113 Z2612 113),Z5842,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3255,Z7112,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7664 u40 40),(R u65 Z71 65)⟩,⟨Z1193,Z4652,Z1193,Z1193⟩,⟨Z2158,Z5613,Z2158,Z2158⟩,⟨Z2778,Z6216,Z2778,Z2778⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3882,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u28 Z1422 28),Z5346,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z5689 u91 91),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨(R u113 Z2921 113),Z6580,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4408,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,(R Z5435 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2511 113),(R Z5764 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3047 u91 91),(R Z6840 u40 40),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z1025,(R (R Z4523 u96 96) u103 103),Z1025,Z1025⟩,⟨(R Z1920 u103 103),(R Z5522 u91 91),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2650,(R Z5865 u112 112),Z2650,Z2650⟩,⟨Z3372,(R (R Z7237 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R Z7741 u40 40),(R u65 Z125 65)⟩,⟨(R u8 Z1213 8),Z4683,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2188,(R Z5631 u103 103),Z2188,Z2188⟩,⟨Z2804,Z6276,Z2804,Z2804⟩⟩,⟨⟨(R Z455 u77 77),Z4278,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1489 93),(R Z5367 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R Z5706 u91 91),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2968,Z6632,Z2968,Z2968⟩⟩,⟨⟨Z926,(R Z4438 u103 103),Z926,Z926⟩,⟨(R Z1817 u103 103),(R Z5453 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2527 49),Z5799,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3086,(R (R Z6931 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4544 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,(R Z5538 u96 96),Z1960,Z1960⟩,⟨Z2670,Z5984,Z2670,Z2670⟩,⟨Z3495,(R (R Z7369 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R Z7570 u40 40),(R u65 Z24 65)⟩,⟨Z1134,(R Z4591 u103 103),Z1134,Z1134⟩,⟨(R Z2001 u40 40),Z5571,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2734,Z6076,Z2734,Z2734⟩⟩,⟨⟨Z194,Z3829,(R (R Z7822 u64 64) u128 128),Z194⟩,⟨(R u93 Z1287 93),Z4723,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,(R (R Z5657 u91 91) u96 96),Z2232,Z2232⟩,⟨Z2840,Z6456,Z2840,Z2840⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4328 u96 96),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5398 u112 112),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2383 45),(R (R Z5726 u96 96) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2993,Z6719,Z2993,Z2993⟩⟩,⟨⟨(R Z983 u91 91),(R Z4478 u91 91),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1851,(R (R Z5483 u103 103) u112 112),Z1851,Z1851⟩,⟨(R u49 Z2578 49),(R (R Z5823 u103 103) u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3183,(R Z7045 u40 40),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R Z7644 u40 40),(R u1 Z43 1)⟩,⟨Z1171,(R (R Z4630 u103 103) u112 112),Z1171,Z1171⟩,⟨(R u109 Z2115 109),(R Z5596 u91 91),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2763,Z6164,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z291 78),Z3861,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u28 Z1362 28),(R Z5329 u96 96),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u12 Z2252 12),(R (R Z5675 u91 91) u112 112),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2879,Z6548,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4377 u96 96),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1735,(R Z5420 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2492 49),(R Z5742 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3021,Z6809,Z3021,Z3021⟩⟩,⟨⟨Z1002,(R Z4508 u91 91),Z1002,Z1002⟩,⟨Z1868,Z5507,Z1868,Z1868⟩,⟨(R u113 Z2616 113),Z5848,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3263,(R Z7145 u40 40),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,Z7670,(R u1 Z90 1)⟩,⟨Z1198,Z4663,Z1198,Z1198⟩,⟨Z2171,Z5618,Z2171,Z2171⟩,⟨Z2782,(R (R Z6229 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u8 Z365 8),(R Z3930 u96 96),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u28 Z1426 28),(R Z5353 u91 91),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u45 Z2297 45),(R Z5694 u91 91),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2934 113),Z6596,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z895,Z4418,Z895,Z895⟩,⟨Z1787,Z5440,Z1787,Z1787⟩,⟨(R u113 Z2515 113),Z5775,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3051 u91 91),(R (R Z6855 u64 64) u128 128),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z1034,(R Z4529 u96 96),Z1034,Z1034⟩,⟨Z1941,(R Z5526 u91 91),Z1941,Z1941⟩,⟨Z2654,Z5878,Z2654,Z2654⟩,⟨Z3384,(R (R Z7277 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R (R Z7753 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R u8 Z1218 8),(R Z4694 u112 112),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2199,(R Z5638 u112 112),Z2199,Z2199⟩,⟨Z2808,(R (R Z6292 u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u12 Z474 12),Z4291,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1495 93),(R Z5371 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z5710 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2973,Z6648,Z2973,Z2973⟩⟩,⟨⟨Z931,(R Z4451 u112 112),Z931,Z931⟩,⟨Z1822,(R Z5457 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z5804,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z6970 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z1095,(R Z4549 u96 96),Z1095,Z1095⟩,⟨Z1964,(R Z5543 u103 103),Z1964,Z1964⟩,⟨Z2674,Z5996,Z2674,Z2674⟩,⟨Z3503,(R (R Z7387 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,Z7576,(R u65 Z28 65)⟩,⟨(R Z1143 u94 94),Z4599,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5576,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2744,Z6104,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R (R Z7832 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u28 Z1321 28),Z4728,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2237,(R (R Z5661 u91 91) u96 96),Z2237,Z2237⟩,⟨Z2853,Z6472,Z2853,Z2853⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4347,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1659,(R Z5403 u112 112),Z1659,Z1659⟩,⟨(R u45 Z2394 45),(R (R Z5730 u96 96) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z2997,Z6736,Z2997,Z2997⟩⟩,⟨⟨(R Z988 u91 91),(R Z4492 u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1856,Z5488,Z1856,Z1856⟩,⟨(R u49 Z2588 49),(R Z5827 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3209 u94 94),Z7059,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R Z7652 u40 40),(R u65 Z63 65)⟩,⟨Z1177,(R Z4638 u103 103),Z1177,Z1177⟩,⟨Z2133,(R (R Z5600 u96 96) u103 103),Z2133,Z2133⟩,⟨Z2770,Z6188,Z2770,Z2770⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1380,Z5337,Z1380,Z1380⟩,⟨(R u12 Z2258 12),(R Z5679 u91 91),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z2888 u128 128),Z6564,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4384,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1750,(R Z5426 u112 112),Z1750,Z1750⟩,⟨(R u49 Z2500 49),(R (R Z5746 u96 96) u112 112),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3026,Z6820,Z3026,Z3026⟩⟩,⟨⟨(R u28 Z1007 28),(R Z4514 u96 96),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u45 Z1873 45),(R Z5513 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2633,Z5852,Z2633,Z2633⟩,⟨Z3326,(R (R Z7166 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R (R Z7677 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1203,Z4670,Z1203,Z1203⟩,⟨Z2178,Z5623,Z2178,Z2178⟩,⟨Z2786,Z6248,Z2786,Z2786⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4266 u91 91),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u28 (R u12 Z1432 12) 28),(R Z5359 u91 91),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u45 Z2303 45),(R (R Z5698 u91 91) u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2947,(R Z6608 u40 40),Z2947,Z2947⟩⟩,⟨⟨Z907,(R Z4423 u91 91),Z907,Z907⟩,⟨Z1799,(R Z5444 u91 91),Z1799,Z1799⟩,⟨(R u113 Z2519 113),Z5788,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u28 Z3056 28),(R (R Z6868 u64 64) u128 128),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z4534 u96 96) u112 112),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1947 u40 40),(R Z5530 u91 91),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2662,Z5906,Z2662,Z2662⟩,⟨Z3399,(R (R Z7292 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3799,Z7776,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1228,(R Z4702 u112 112),Z1228,Z1228⟩,⟨Z2211,(R Z5645 u112 112),Z2211,Z2211⟩,⟨Z2817,Z6404,Z2817,Z2817⟩⟩,⟨⟨Z495,Z4306,Z495,Z495⟩,⟨(R u29 Z1502 29),Z5376,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),(R Z5714 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2979,Z6660,Z2979,Z2979⟩⟩,⟨⟨Z936,Z4459,Z936,Z936⟩,⟨Z1832,(R Z5461 u96 96),Z1832,Z1832⟩,⟨(R u113 Z2551 113),(R Z5808 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3105,Z6979,Z3105,Z3105⟩⟩,⟨⟨Z1114,Z4556,Z1114,Z1114⟩,⟨Z1968,Z5550,Z1968,Z1968⟩,⟨Z2678,Z6008,Z2678,Z2678⟩,⟨Z3531,Z7505,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35614 ok35614)
