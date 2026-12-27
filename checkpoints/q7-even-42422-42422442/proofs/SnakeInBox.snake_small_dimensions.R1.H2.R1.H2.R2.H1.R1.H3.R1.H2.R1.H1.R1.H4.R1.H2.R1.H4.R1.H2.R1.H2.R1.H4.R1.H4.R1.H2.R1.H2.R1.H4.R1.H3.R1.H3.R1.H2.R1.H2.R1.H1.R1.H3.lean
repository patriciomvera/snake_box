import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s14924 : Store4 := (node (node (node (node (node (lf 57349) (lf 1107986125593821334) (lf 16577880275) (lf 963880284305670216)) (node (lf 900812293645844612) (lf 127557845983368) (lf 3326247) (lf 85222217875478)) (node (lf 2080563219) (lf 1728667) (lf 918829992434565166) (lf 738667310071709708)) (node (lf 1324083581831888902) (lf 16577781927) (lf 105565331374110) (lf 891802891542118436))) (node (node (lf 7158066364012550996100) (lf 12953559221) (lf 16577650871) (lf 1135039061183922252)) (node (lf 112711552868493) (lf 13624729743) (lf 3227975) (lf 1062940781927301158)) (node (lf 1269907) (lf 14832803997) (lf 131955087138892) (lf 127557845483532)) (node (lf 127554691563656) (lf 15906726091) (lf 112162267005004) (lf 118758396526630))) (node (node (lf 738671712145571973) (lf 12819292319) (lf 3219847) (lf 698136016963354636)) (node (lf 10671497359) (lf 14430134419) (lf 3162467) (lf 14496784464)) (node (lf 12953313425) (lf 1876163) (lf 6420241635954756255760) (lf 127552878936078)) (node (lf 1062944631225090188) (lf 139104396091565) (lf 1080976072298299436) (lf 127556637032518))) (node (node (lf 13355835527) (lf 13490512007) (lf 3375389) (lf 85221681004558)) (node (lf 9731956877) (lf 135804250415255) (lf 98966986424336) (lf 8707754990291166740488)) (node (lf 1368227) (lf 15638241445) (lf 131954281414672) (lf 82468741185558)) (node (lf 1369121227842879504) (lf 16175194287) (lf 1135017069340753992) (lf 1369121227842879504)))) (node (node (node (lf 1138821) (lf 1548459) (lf 134706483601589) (lf 954875284074168396)) (node (lf 9597722763) (lf 1679437) (lf 3211569) (lf 747687708499165220)) (node (lf 963857191810515078) (lf 6510321741) (lf 12886392995) (lf 1107975677682155532)) (node (lf 100617059377319) (lf 132506789388457) (lf 1135012669817847838) (lf 118758262308900))) (node (node (lf 73733) (lf 12685058221) (lf 139104597410012) (lf 698136016694919176)) (node (lf 7527046286980976582794) (lf 15973564558) (lf 3211601) (lf 14496784432)) (node (lf 10478164998020038606868) (lf 6510338135) (lf 756690508969115664) (lf 6125057700878335901710)) (node (lf 15772016811) (lf 1071986469458493610) (lf 16107700392) (lf 127557845696550))) (node (node (lf 2617319431) (lf 12953567420) (lf 3178761) (lf 85221546786828)) (node (lf 9346855575561) (lf 134705007239381) (lf 3162479) (lf 15571026075)) (node (lf 15100780689) (lf 1990891) (lf 7379481334988652527632) (lf 972859992816402452)) (node (lf 26941189316623) (lf 9298240007368016167116) (lf 105565331505198) (lf 1062977068696698950))) (node (node (lf 1122313) (lf 1646665) (lf 3408159) (lf 1062934733740933134)) (node (lf 1204243) (lf 123709622509781) (lf 783715955829489692) (lf 1062924286098538504)) (node (lf 1315106069256880132) (lf 1892455) (lf 1080987065535692816) (lf 747687701318516772)) (node (lf 16308936883) (lf 1958119) (lf 138554572701820) (lf 16308936883)))) (node (node (node (lf 1138823) (lf 1564827) (lf 134705544077493) (lf 131955623985236)) (node (lf 24740957921293) (lf 7315496973) (lf 3547567) (lf 127554355945508)) (node (lf 1543675913) (lf 6241820701) (lf 123158390112352) (lf 134149814222860)) (node (lf 92919941079177) (lf 1080992019110461608) (lf 783720904437121068) (lf 134151425097764))) (node (node (lf 172037) (lf 16980091053) (lf 2015470) (lf 891797947497889800)) (node (lf 25840603766799) (lf 53331750395921) (lf 3539285) (lf 16375832624)) (node (lf 1302559) (lf 1585320401457348688) (lf 756691608480759824) (lf 972867688995258382)) (node (lf 59926672416805) (lf 139104396091627) (lf 900818893063913516) (lf 14496170032))) (node (node (lf 4764852231) (lf 5704884297) (lf 3326217) (lf 127553751842828)) (node (lf 44531361898505) (lf 1098999269854716052) (lf 3187075) (lf 972859992011096072)) (node (lf 123155906789520) (lf 1990819) (lf 131953476108304) (lf 1044943975133790228)) (node (lf 91277957943850287122169870) (lf 1957999) (lf 1080973873409228846) (lf 130856380121168))) (node (node (lf 110512261111943) (lf 5436416009) (lf 3178789) (lf 891797948303196180)) (node (lf 46731190509587) (lf 123159866687700) (lf 12886278307) (lf 1062977064535949320)) (node (lf 99517145063557) (lf 16040927463) (lf 900825489059938332) (lf 1044926384021225508)) (node (lf 1098981675319574676) (lf 132507192107241) (lf 117660630564950) (lf 1098981675319574676)))) (node (node (node (lf 1204363) (lf 855787295240175770) (lf 16577880279) (lf 131956429291616)) (node (lf 81000834017446539126980612) (lf 1062970472097464460) (lf 3293509) (lf 891803996086911014)) (node (lf 237595) (lf 15101305037) (lf 918844280247222307) (lf 8707754992490189996044)) (node (lf 92919873962120) (lf 1080992018976014504) (lf 131952939434028) (lf 134155989188644))) (node (node (lf 11074084997) (lf 12953575599) (lf 16510730430) (lf 1062934733338279944)) (node (lf 9961448981879765196810) (lf 5839167571) (lf 3318163) (lf 1062958374113345606)) (node (lf 855771350710796430) (lf 876645) (lf 783718703803252752) (lf 78070694674446)) (node (lf 130304812884133) (lf 139104127639725) (lf 918839888643194924) (lf 16375218224))) (node (node (lf 11208302727) (lf 1630279) (lf 3162383) (lf 135250333237260)) (node (lf 44533509398541) (lf 1540282755446259734) (lf 3383707) (lf 891787497708060680)) (node (lf 123158188490896) (lf 7315693605) (lf 900825488254631952) (lf 7305649325995941199894)) (node (lf 1071952929991475342) (lf 16175194343) (lf 16107700404) (lf 134156257165392))) (node (node (lf 110512261177481) (lf 128107668906121) (lf 3162407) (lf 1062934734143586324)) (node (lf 117110136348821) (lf 1810643) (lf 98967590559788) (lf 972859992279531532)) (node (lf 125906229436549) (lf 16577847527) (lf 1080973872201269276) (lf 118758262046756)) (node (lf 135802505322647) (lf 16175186152) (lf 131954818596936) (lf 135802505322647))))) (node (node (node (node (lf 90119) (lf 1107989974220062870) (lf 1108019665060905138) (lf 1008916280579457096)) (node (lf 900812294115631238) (lf 1679563) (lf 3359023) (lf 85222218137622)) (node (lf 5838725143) (lf 1663131) (lf 918841538044854318) (lf 972867688861040652)) (node (lf 10847144907794593103878) (lf 15503777959) (lf 131953610440734) (lf 972886382169604132))) (node (node (lf 1089541) (lf 12953559213) (lf 1112522164304265398) (lf 1135039061720793172)) (node (lf 112711552835717) (lf 16040648847) (lf 3293511) (lf 1071947981182058534)) (node (lf 1269899) (lf 16980353229) (lf 131956429054048) (lf 1062968268711362572)) (node (lf 3154485291) (lf 15906726059) (lf 12886393000) (lf 127554489548838))) (node (node (lf 1105927) (lf 1564855) (lf 3293443) (lf 698140415009931276)) (node (lf 11745239183) (lf 1744981) (lf 3195245) (lf 15570526288)) (node (lf 15100797073) (lf 1876131) (lf 7379472327789397770256) (lf 1062927584633421838)) (node (lf 1062952877763674252) (lf 132507057627309) (lf 1135039059036438572) (lf 1062958370958999622))) (node (node (lf 11208417415) (lf 15503909063) (lf 3391773) (lf 891797947900542990)) (node (lf 9731956873) (lf 135804116164807) (lf 918841536031588368) (lf 1098987169856929800)) (node (lf 1400995) (lf 16443613413) (lf 7527172381168909221904) (lf 118757322522646)) (node (lf 167129056133136) (lf 1958123) (lf 131955087016012) (lf 167129056133136)))) (node (node (node (lf 1204357) (lf 1548443) (lf 139104664461525) (lf 963882483328925772)) (node (lf 11476770955) (lf 7315529805) (lf 3244337) (lf 90170355744804)) (node (lf 963870386419851410) (lf 8389402717) (lf 109964049014856) (lf 747674509326467084)) (node (lf 8486285992611741450374) (lf 128108474212521) (lf 1080973872335487006) (lf 127554355331108))) (node (node (lf 1409392645) (lf 12685058205) (lf 139104597409980) (lf 738675560167014408)) (node (lf 7527046286980775231620) (lf 15973531790) (lf 3244369) (lf 15570526256)) (node (lf 10478164998020038606860) (lf 6510338079) (lf 7379400270195359711248) (lf 738668407435853838)) (node (lf 8633859947400709554314) (lf 1941613) (lf 918844286421270600) (lf 108857020432432))) (node (node (lf 4764803079) (lf 1630403) (lf 3211529) (lf 891797947766325260)) (node (lf 26939175854093) (lf 134704738771093) (lf 3342703) (lf 129757942603884)) (node (lf 15101075613) (lf 1925315) (lf 1080959577744588816) (lf 7305649324896429572116)) (node (lf 61026184060967) (lf 9298240007368016167084) (lf 131953610571822) (lf 134155989467206))) (node (node (lf 4899086345) (lf 5436416071) (lf 3440927) (lf 1071941932995690510)) (node (lf 1543675923) (lf 123709622509769) (lf 105564056289308) (lf 134149546049544)) (node (lf 10773348923200854310916) (lf 7449927751) (lf 1135039057157390352) (lf 7305658340891777351716)) (node (lf 134702322458773) (lf 16040911023) (lf 109964049170504) (lf 134702322458773)))) (node (node (node (lf 1204359) (lf 1466539) (lf 1135041812513980628) (lf 1135023667215827028)) (node (lf 42333143965709) (lf 129757137707210) (lf 3178821) (lf 1062939682415673380)) (node (lf 188437) (lf 6241755165) (lf 16107700387) (lf 891789697402585100)) (node (lf 128104447402149) (lf 8855486620552901755048) (lf 105564660367404) (lf 135250936725540))) (node (node (lf 303109) (lf 16980091037) (lf 16510730430) (lf 85221278613512)) (node (lf 81604190059559036492267526) (lf 1513254010118275088) (lf 3359063) (lf 16510050352)) (node (lf 10551960982613777399830) (lf 15101305049) (lf 7379409277394614468624) (lf 1044925283033186318)) (node (lf 59926672416781) (lf 132507057873101) (lf 918833291573428268) (lf 15569911856))) (node (node (lf 4765048839) (lf 1459212463857270788) (lf 3195149) (lf 1062934733606715404)) (node (lf 44533509398543) (lf 1761367) (lf 3219847) (lf 1044917586049024008)) (node (lf 123158188507292) (lf 8929278100447367282850) (lf 900819990696493072) (lf 127553281589268)) (node (lf 131403384938639) (lf 1648378493627318318) (lf 1080976072432517166) (lf 16376332368))) (node (node (lf 92918464454789) (lf 128107668906183) (lf 3195173) (lf 85222083919892)) (node (lf 5704491029) (lf 119311374647496) (lf 112163273637964) (lf 134155988959240)) (node (lf 125906229469349) (lf 16577798375) (lf 131954281512988) (lf 1107976778804412452)) (node (lf 1098977826827436180) (lf 132507124990184) (lf 123158188703840) (lf 1098977826827436180)))) (node (node (node (lf 1335435) (lf 1548349) (lf 16577880247) (lf 138554572800124)) (node (lf 112709673787531) (lf 1062970472097464460) (lf 3342661) (lf 91269867634726)) (node (lf 253979) (lf 16980386013) (lf 918844288233209928) (lf 118756651696140)) (node (lf 127554691580068) (lf 1925227) (lf 105564794585134) (lf 135255500816420))) (node (node (lf 10000375941) (lf 12953575583) (lf 1024097) (lf 1071941932593037320)) (node (lf 9961448981879765196806) (lf 16309199059) (lf 3375457) (lf 1071965573368102982)) (node (lf 10671595665) (lf 13060808272824844976162) (lf 105564391735312) (lf 972886380693209102)) (node (lf 130303739076749) (lf 132507057823949) (lf 131954281644076) (lf 15571025968))) (node (node (lf 13355786375) (lf 1468229558448218118) (lf 3211535) (lf 698140415144149006)) (node (lf 44533509398537) (lf 135804250415315) (lf 107213659176976) (lf 74772159791112)) (node (lf 303139) (lf 827429) (lf 918839886764146704) (lf 738672807629848598)) (node (lf 1071961176664260750) (lf 16175194343) (lf 138551351476348) (lf 1071961176664260750))) (node (node (lf 756683911430455428) (lf 127557845983430) (lf 3211559) (lf 1071941933398343700)) (node (lf 117110136283269) (lf 1810635) (lf 105564660326444) (lf 6125057699778824273932)) (node (lf 8412490009117514285188) (lf 16040911047) (lf 1135039057962696732) (lf 127554355068964)) (node (lf 135801968320663) (lf 16175169768) (lf 131955758121046) (lf 135801968320663))))) (node (node (node (node (lf 9518673074317735018500) (lf 1564861) (lf 139104664576213) (lf 131954818678856)) (node (lf 900812294115631236) (lf 1925323) (lf 3506479) (lf 1062934734277804054)) (node (lf 118209782210711) (lf 120960373571738) (lf 123157383241824) (lf 1044925282898968588)) (node (lf 1324114368157466630) (lf 132506789404841) (lf 900825489194156062) (lf 1044943976207532068))) (node (node (lf 872488965) (lf 12953559197) (lf 1024123) (lf 1135039061855010902)) (node (lf 6346382602072256233604) (lf 15973564614) (lf 3342663) (lf 108862053597232)) (node (lf 1286173) (lf 14832738461) (lf 131956429316192) (lf 6051198666989325418510)) (node (lf 11745468587) (lf 16040943819) (lf 109963377967176) (lf 1062940778772955174))) (node (node (lf 1006706695) (lf 1564847) (lf 3326211) (lf 738675560435449868)) (node (lf 6420178585566483398790) (lf 1531274456545771540) (lf 3244397) (lf 129752774836304)) (node (lf 15101075615) (lf 1925351) (lf 7527046280379342618640) (lf 1071934784022380558)) (node (lf 1062952877763625100) (lf 139104127590573) (lf 105565197287470) (lf 134153706799174))) (node (node (lf 13355901063) (lf 14430036103) (lf 3522845) (lf 85221681266702)) (node (lf 9731940489) (lf 135804116066455) (lf 131952335257616) (lf 118756383260680)) (node (lf 1466531) (lf 15906676901) (lf 7896107262643771342864) (lf 1044943975268007958)) (node (lf 167129056116752) (lf 16040943791) (lf 131955758104662) (lf 167129056116752)))) (node (node (node (lf 1335429) (lf 1564851) (lf 139104664461493) (lf 131955087114316)) (node (lf 1155085) (lf 5436448781) (lf 3309873) (lf 891802896575283236)) (node (lf 963870385950048390) (lf 6510321693) (lf 112163072270412) (lf 891789696731316236)) (node (lf 8486322021408760414342) (lf 132506789159081) (lf 1080976071358775326) (lf 1062939679261327396))) (node (node (lf 2483134469) (lf 16980091061) (lf 139104597278908) (lf 747682759421771784)) (node (lf 7527046286980976582788) (lf 53331750395977) (lf 3375445) (lf 129752774836272)) (node (lf 10537312397) (lf 6376054815) (lf 7526974222785304559632) (lf 7305649321597894688782)) (node (lf 1417261) (lf 68726792233005) (lf 131954818482248) (lf 118760543928368))) (node (node (lf 1543626759) (lf 1663171) (lf 3227913) (lf 85221547048972)) (node (lf 44531361898509) (lf 1098997070630109332) (lf 3482023) (lf 130857454231662)) (node (lf 15101075601) (lf 1925283) (lf 900818891184865296) (lf 738671708118220820)) (node (lf 61026184060943) (lf 8855504637150434525356) (lf 131954281660462) (lf 15571026000))) (node (node (lf 9740205138888510980100) (lf 4899528713) (lf 3473695) (lf 747682760227078164)) (node (lf 10134659219) (lf 123709622493385) (lf 918841536836894748) (lf 127557845450760)) (node (lf 99517413531813) (lf 7449927719) (lf 7527046286976412385308) (lf 747687703466000420)) (node (lf 846776247694688404) (lf 16040911023) (lf 112163072426060) (lf 846776247694688404)))) (node (node (node (lf 1335431) (lf 1466523) (lf 1135041812513980596) (lf 131955758202966)) (node (lf 42334217707533) (lf 120960038027404) (lf 3195205) (lf 1071946881670430756)) (node (lf 188425) (lf 8389369885) (lf 16107724992) (lf 972886380558991372)) (node (lf 128104447402121) (lf 1049465172316979368) (lf 918828893258481708) (lf 127557845680164))) (node (node (lf 9463472261) (lf 4228243487) (lf 2015422) (lf 118757658787848)) (node (lf 9961376916589078724614) (lf 1513262256791027728) (lf 3408215) (lf 108862053679174)) (node (lf 10551960982613777399822) (lf 15101296856) (lf 1080950781651435536) (lf 1098968478561632270)) (node (lf 59926403915789) (lf 132507057873069) (lf 131953476337708) (lf 129749620490288))) (node (node (lf 9597689991) (lf 1459221259950292996) (lf 3244301) (lf 1071941932861472780)) (node (lf 26939175837705) (lf 1540282755446358038) (lf 3416479) (lf 738665111048454152)) (node (lf 1008911880251736208) (lf 1876069) (lf 918834389206007824) (lf 6125057705276382412822)) (node (lf 855780147877691534) (lf 16175194347) (lf 1135039059170656302) (lf 129757942218832))) (node (node (lf 110510650499205) (lf 119310502125705) (lf 3227941) (lf 118757658886164)) (node (lf 99516339626131) (lf 123159866687688) (lf 783720904101576748) (lf 6051171644292049518604)) (node (lf 99517413499013) (lf 15638257863) (lf 1135012669683630108) (lf 891802890870849572)) (node (lf 9002857884217955877012) (lf 132507124990184) (lf 16107700406) (lf 9002857884217955877012)))) (node (node (node (lf 1597579) (lf 4094009373) (lf 16577781975) (lf 1080981571735568456)) (node (lf 112709673787525) (lf 129757137707148) (lf 3162439) (lf 118758397141030)) (node (lf 1286299) (lf 14832804045) (lf 963880277192015907) (lf 127552744718348)) (node (lf 1044928033423917192) (lf 7449976939) (lf 900815594260594734) (lf 91264834207782))) (node (node (lf 11074117765) (lf 1581247) (lf 3187075) (lf 134150821576712)) (node (lf 9731956875) (lf 14295916691) (lf 3408225) (lf 134153707413574)) (node (lf 12953313437) (lf 1892581) (lf 918826692624613392) (lf 1044943974731137038)) (node (lf 846771849111306380) (lf 132507057823917) (lf 1135012670757371948) (lf 134156257165360))) (node (node (lf 10134610055) (lf 12027736550504451858438) (lf 3244303) (lf 738675560569667598)) (node (lf 10035389090457605750796) (lf 135804250415303) (lf 783715955024183312) (lf 972886380290555912)) (node (lf 319523) (lf 15906709733) (lf 963875883037933584) (lf 972867689532129302)) (node (lf 1071961176664227982) (lf 1974511) (lf 918844287226576968) (lf 1071961176664227982))) (node (node (lf 900799099506311300) (lf 118760746303624) (lf 3227943) (lf 738675561106538518)) (node (lf 954848892909928580) (lf 1810587) (lf 918828892922937388) (lf 738667307924226060)) (node (lf 8412526040113556504708) (lf 16040911015) (lf 131952670916638) (lf 1071946878650023972)) (node (lf 855784546461073558) (lf 1990771) (lf 131956429209696) (lf 855784546461073558))))) (node (node (node (node (lf 1106053) (lf 1548467) (lf 139104664576181) (lf 1135017070146060360)) (node (lf 1006739467) (lf 1663115) (lf 3178801) (lf 1071941933532561430)) (node (lf 819742003734659206) (lf 6510321749) (lf 138550546030716) (lf 1098968478427414540)) (node (lf 10847144907794593103878) (lf 132506789388489) (lf 131954281529374) (lf 8707755005684329529380))) (node (node (lf 2483101701) (lf 16980123837) (lf 14020088513050138345532) (lf 698134917183275016)) (node (lf 7526974222789667537028) (lf 13557612686) (lf 3178833) (lf 10402529328)) (node (lf 10478164980977407000588) (lf 16980353181) (lf 138554572824700) (lf 6051207674188580175886)) (node (lf 15772000427) (lf 16040943787) (lf 16107618472) (lf 1071947978161913894))) (node (node (lf 1543577607) (lf 1564831) (lf 3449251) (lf 747682759690207244)) (node (lf 1187857) (lf 134704738771155) (lf 3309933) (lf 130852286480464)) (node (lf 12953297041) (lf 1892547) (lf 1080958478232944656) (lf 127557845499918)) (node (lf 1433647) (lf 139104127393965) (lf 131953476354094) (lf 127557845958726))) (node (node (lf 13356032135) (lf 8486466154191170060422) (lf 3359007) (lf 127553751859214)) (node (lf 79724123619464) (lf 972895731106496662) (lf 131954482741264) (lf 127552476282888)) (node (lf 10773348923200854310916) (lf 16443547813) (lf 1080981567977472016) (lf 127553415806998)) (node (lf 12282405043) (lf 16040943791) (lf 131956429193312) (lf 12282405043)))) (node (node (node (lf 1597573) (lf 1564843) (lf 139104664330421) (lf 1135019269169315916)) (node (lf 24740957888523) (lf 59928820162573) (lf 3350935) (lf 118758262923300)) (node (lf 963870386419851398) (lf 8389369941) (lf 123158188548192) (lf 76971183046668)) (node (lf 8486322024707295297670) (lf 1080992019110461640) (lf 1135039058096914462) (lf 1071946878650286116))) (node (node (lf 106501) (lf 12684992669) (lf 139104060407996) (lf 85221278351368)) (node (lf 1171471) (lf 44535388905489) (lf 3391829) (lf 130852286480432)) (node (lf 8117414155484147122316) (lf 1843297) (lf 1080949682139791376) (lf 738668409583337486)) (node (lf 26941055082509) (lf 13429720636300764741676) (lf 7527055302971760164908) (lf 1062958370958917680))) (node (node (lf 2617368583) (lf 1728707) (lf 3293449) (lf 118757658820620)) (node (lf 26939175854089) (lf 1098999269653364884) (lf 3252619) (lf 972858892499451912)) (node (lf 105563720745104) (lf 1990851) (lf 918833289694380048) (lf 1044925283435839508)) (node (lf 61026049777679) (lf 9298226494919463764140) (lf 1135012670891589678) (lf 129756868477008))) (node (node (lf 92918464454791) (lf 44535120453641) (lf 3490079) (lf 85222083657748)) (node (lf 1220629) (lf 1008925627905638600) (lf 12080971939) (lf 134154915217416)) (node (lf 95119098552453) (lf 6912794663) (lf 131953476206620) (lf 972868789983297572)) (node (lf 1098981675319574692) (lf 1958063) (lf 116561118937172) (lf 1098981675319574692)))) (node (node (node (lf 1597575) (lf 1400987) (lf 1103514964915290292) (lf 1135024766727454806)) (node (lf 42334217805837) (lf 129756131049612) (lf 3227973) (lf 91269867372582)) (node (lf 172041) (lf 15101305045) (lf 138551351337084) (lf 1044943974596919308)) (node (lf 128104447385737) (lf 1080992019110232232) (lf 954857690277511212) (lf 1062977066414997540))) (node (node (lf 10000343173) (lf 12953575607) (lf 1949886) (lf 127553751810056)) (node (lf 9961448974183116652550) (lf 1728595) (lf 3424599) (lf 127556637646918)) (node (lf 10671546511) (lf 843877) (lf 774711504548495376) (lf 747675608838094862)) (node (lf 130303739125925) (lf 139104127639757) (lf 131953610555436) (lf 130849266335792))) (node (node (lf 10134560903) (lf 1459221260487196676) (lf 3293453) (lf 134150821609484)) (node (lf 44531361882121) (lf 1540278906820018198) (lf 3539325) (lf 972868788104249352)) (node (lf 123158188507280) (lf 893029) (lf 131953610326032) (lf 738672805482364950)) (node (lf 1071961176664260774) (lf 16175194347) (lf 12886393012) (lf 16376463440))) (node (node (lf 110512261111941) (lf 128106595147913) (lf 3309861) (lf 127553751908372)) (node (lf 99516339626117) (lf 778323) (lf 878297596391964716) (lf 639588118269378572)) (node (lf 125906229502117) (lf 15638257831) (lf 7527172387765978988572) (lf 90165322580004)) (node (lf 1098981675319459988) (lf 16175186156) (lf 138551351492732) (lf 1098981675319459988)))) (node (node (node (lf 1335443) (lf 8389107741) (lf 16577781943) (lf 1080981572004003916)) (node (lf 112710479126669) (lf 16040681671) (lf 3211591) (lf 127554490163238)) (node (lf 1302683) (lf 16980353237) (lf 131954818703432) (lf 1062926485121794060)) (node (lf 127554691580040) (lf 16040960235) (lf 12886376616) (lf 972886382303821862))) (node (node (lf 11074183301) (lf 12819292335) (lf 3195139) (lf 135250333204488)) (node (lf 9731956871) (lf 16309215443) (lf 3514795) (lf 135253219041350)) (node (lf 15100797085) (lf 1990885) (lf 963862688898400272) (lf 118756785913870)) (node (lf 1062952877763674276) (lf 139104396091597) (lf 7527172396562072010796) (lf 118760544010310))) (node (node (lf 11208351879) (lf 14430052551) (lf 3457297) (lf 747682759824424974)) (node (lf 79724190736521) (lf 119311441649815) (lf 878297594512916496) (lf 1044943974328483848)) (node (lf 1351843) (lf 16443580645) (lf 1008911879311720464) (lf 1044925283570057238)) (node (lf 26941189365777) (lf 16175194287) (lf 131954818580552) (lf 26941189365777))) (node (node (lf 7379454313395251101828) (lf 127556839325832) (lf 3309863) (lf 747682760361295894)) (node (lf 1237015) (lf 1728715) (lf 918841537910636588) (lf 7305649320498383061004)) (node (lf 1368103) (lf 16577781959) (lf 131953476223006) (lf 134151424835620)) (node (lf 1107989974220161190) (lf 16577896691) (lf 138554572718204) (lf 1107989974220161190))))))
set_option maxRecDepth 524288 in
private def p14924 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10c3c080590eda0614240848f0996015439781c906de005400b802b04d21e2c1c7887506a60e6c1e983d50f1d0b4616887808987134c2614499832a020222cc4d108b112360d98357052221ea243c2830609117623c81e0825b04b43c4444f82ba121a096c12d0f01100601b8080830f0f4c240848f099504b63c582cd025a0b4436a876d0eee0dbc029815d005609a40c3872f0392060c23e84cf08ba123405b8087089d061e16886d5005609a40c380e304b907e60298184830f0b4436a8187005609a43c5879306e60b841c782f305ea0c5c0fc83ff08020b3a0fcc42303f210dc07183df1001061e09682d10daa1db43bb836f005609a43ad81130e9a09740638186891b032c227c18f0e010b46136802a831b030c042412d831a04b43c9418d8eb61e2c0158269022a1b540ca82d0825b1e2c1bb8161005607ec0c6819504da1b52015c02b025a0184397805b0daa019c3b680430eee057406781c910be113c25c847f030104b6015812d0f1510fe0ae8862859b0d7c3c8412d859a1e2402c80550e5e015c3ad8007002609e4089874d091a10fc3bb80cb0e0204b444180fc891b1264042443f80b21db402b80550e5e01bc3bb8553039215242a681e710750b363c086d50f12010c434806300ba1db439781170e9a2174064870111062162076c35d073e0fc41e64083866e096a015c78b01da1b54015808310fa031c3ad82770599097601b807c810700ac07686d50f161e040638083091a1d6c06381950eda1ddc21f825d00f9127e029885a887f0dbc029815d018e002401a870101961cbc09b80c5105e071c21f84a281070974041448d818e1e2413c82cd859a01f2015c78b10de00aa0c3c15d01ca038c380872f010e07240278187108e02da168c081059b00dc089874c81d30b3417c82d0805703b436a878b0f0203a412e8085010200dc01a874d0e02044c3ad80e30eee1cbc246802b0ed912361bb848d06aa0e52074c1950eda1ddc074825d84f21e22074c0e900fa00dc24f855281d309743ad80e501d21c0212ec36f00a6061424080e501c6123c380872f094a021c425810304b9156605b8845094110fe42a818681d300ac071872e80570dbc029815d0392021c0c1884b08f6120409884d3091e10fc252825d05a620e4084874d01d200ac002449f8a9a15640f3822103d912663b680e30eee1cbc0e485a50b3a08fe41d823f04260752246c02f06ee05840c581c7072a0d743c6829104aa126425c848d0eee06cc0f04495892a134c029849e910b00d4072807a890f060c0f18479890e11e20c7c03501ca01f2076c18f01da1dda441c2cb0f2103b63c480d50e02033c39780c7022a045c3ad874d026e00ec09680ed10320424174815091030c5c19a487f822a1d6c43ec8430f1121ee1ce83ae90f304b4053484386ea092c139884290b7061442d8480900b092c1b98273100921de1b5825a90eb0ffc3c8486190c211e2439c3370939127e24f882e90e30dbc24e418f8f16063c437c86b0f1121b62318468905320a424a486b86ea092c139826705ba1e4a0c7c7810f161e4c432876d009600a4036844f097212340c78869822a1d6a433c0290939063e1bb816103f6063c0e381e30eed2196025885d8052217403648638392060a0c2c15d06de0612430c4d10892217e014806c90bb114442dc48f094a20ba42cc12d0076206242bc42306f2205242ac4b908fd214e0e5818290a312e4227484f80ae0202101c37f00b6099a100c201041a080a426c35f0729212e0ae81c903062126059884788fa2116267845c90870b7c13341f7800e04220f9c1f7040e07ca420c3dd08611fc612287f0821f090c21a410b821e004c085483f85060a9a0e8c3190539068e0d181d0907b07ec0cd483b847e07f241cc0ed0211059e0ad802d036a059a41bc0f903e120d61cf83ce8113022406243818702063a419c123023a029a418c2bb08051276025849c905f0dbc12d482d82c20df41a9482b887a1122239c06d08e620a6269844a8917133c245448789a2121a24ec25b00da12742688448904f0314153482586a61004182416b82b61f9c0b5482389a21272410c2fd06060a5240fc15b02cd207602b807c9037115423a440f881e10b240cc0ed01f902b61238436815302a400480ac81bb0ac406e440b884210d2202c40b080a0d4a40bc23d086a0de4113831b085e0e7c4054815847a10da409c2d51023111c235480f864610ba406c28507c610dc10783a8901710b421783ff06c60d4a042c085000e020a220c005088210fa404c36103260e4a403c2430865201616e82669007079c0ff4801826e031400c81088fff0c7418244c989a21322335c66b06091ff625c84988ff7134c23947f986321366141829488cf136423347f7870206323fac22104911fce14182a889b3136425d47f187de10da3f7c1610706063a3f6c49708ab133c22a44c5899e13123f5c3ff08251fa62698494800300041ab83af04aa131426784968967136425944b788c612f2223c447096d1f9e24c84b908ed06960d281d687330dcc1c74397872e0cf41cc47e582c6059410c446389aa118a3f1c24d049e0c12162c2b905891f8615c82d48fbf046418a8128898311c421ec4d108f10cee21e84c10675120e26c8482897f1364233446f897e11ba3eec3a9042e0c123edc2850549) (q (ReplayFast.packedGroup 6 0x14c0e584ce8167074c266403180621cc4018849f016500c62408059005600c40ca88850eda1204018819500b222141bb818b038e02cc13c826900560a1c0288703010e0a3401780b6850f120401880b304ee065402c88850dfe00ac146826905561dd424b823f0f0d00c622d80510056120405982690ef6034c2538705006a0394018828b0f2e1a4412c82ab084e0e7c3cc879b06c60ffc3f1882c806300ac1348051094e1c1412c84a500620a1c3a74237846e0922253c02f051a129615984a9094e1fa441180828943014438081cd0ab10a1e14382a6835306a41a9428785060a1c43c43a786060a9a0d5c3450791022e1d3808b0355120605984810e62127e13c8732890302cc240876f04f21dc2240c45b00a202cc134836f0daa1294240843f0166127c13c8778893f02cc134845b0daa1294240836f00a210fc3bd449786ae021c01781b301321fb412a445b8166116c3c282790f05116e13a82770f2904c609882b5865e054a11fc37106ba0fc41c8420386320cd20f1c28305250716121821881730c6c21440b5884e0cd2059c0b3016a016405c8727038a020401b81130e4907160ca8732817302d402c81c5032a0ddc0c58397072a0d741f083f6816f02e405b41c5805602cc0f1875f0ef6034c101879505ea05340a186010206161205ac0b5038a096c396872903c6127a05ac1c5016600ac0f1823f00a2116c24f876901a6080c07286fb010e1d6c01780b50566040408184a90a3a110211fc25b0eb21dac3ba823f01a60724026818108fa211405b808701ca1bfa0e2c1c503c61e1424f8770838b078c059805b09561d7c1fc861d020617e40e2858a840715940818553038a14ca0f1c1e300561ccc12d85ac83c702cc01581e300b21244101819508020ad413581130e95080e0f180590922125a0f1c203005612840f180d304d61dd2250c26b0ed5078e01580b304061284026826b0eea07240f144a18eb21d543ab805106de034c0e4844e892f1cbc015420380b6080c247879a89270dcc1ca423f8ed61dd406981c90aa608fc2a4445b80a21d54269875688b30cdc12a42b584d61d6212dc05b091d0716120813881771a3418240b38056015c0e2800b004600d415a8497021204c43958085018e02cc05d86f5051a096c1bb884d0e69096e39486d503f70df425040bb80a21bf405a81fb06ee062c0e380bb08b621143f484a104b60cdc38482ef851a095205ac0510df61d6c04380b50173116c42287e90942020e041825481671cac04280c7038a002c02b81090262125c15a848f006a008c015872d0dfe021c146814301660ddc0c581c705de094c249845901710bbe16182ef0f0502ce39686ff0eea1dac06980b28e570ad40ca81c500e6015c24b848f006a00ac395849f0e521db43ad883f0ac51cae39686ff019a1dda24bc057056a123c0e28035001600ac25c8109092e1e2c04244978b5a065424b40b3810e013c0e480b28b5b09ac39644978eda1e221f7c49706fb114c15942b587de02140638057038a002c15a802b006a1dcc155883f0e560df40c583e10b591bf602886d50942211405a80bb010e072437e472b8eee16ac24f875a856b00ac0e2800b006a0fbc3b9805704ce124425583690212021409880c705520a0c399872b0b560ad43ad477380ae1ccc382872f019a021c133849106d21dc40278109026202d43bd8845039211f40c1476d81a6033437e475b851a1bea397c26b0f091cae39587690efa1bf4027872e89570dec13342b5809e07240c188470175078e0f18479030102ce3b680b2838b015c04080570eb60fbc0ca807d01ca07143c680c7091e0aac1b88781084e00ac3bb82f5065e050c1538109049a0a1400f82f309560e2415a8353094e0b3c21e83ff03f21dca0e2c0c7091e1ddc0e287310ef2134c3b7478f80a2134a267c4cf0da90fbe3c782ab03361e6c1f783808f1f015c248819a8f1b20e43c5c14305e91d6e02b875b091e0654015807d018e063c3c4c26b0eed1e0617f82a68eef1dd4396876b0dfe07240278087016e1db6422847d03011d6e015826b00ae066c24887848e9b0fc41c7472f810e073c05b88470305134e36a836f0392133e2528481030513361be818a897309ac3c144ab871e0bcc17a835f062e0b3a248c38304cd123e1ba8266884f0bec1534135809210fa094c8171029046608c81288237046c09a4425884a109a0b4c15b02d104ae08c812a824f04640934133823604ca0c0c15d0301060e0ae818288cb12442324445891e1112228c48f08a1001625c8004894712e425144578972115a22fc4cd08bd114e26784aa8887134c229400588860012222c44500091c0602888768407092c101416786b2059a36ac053105d16961bb88088357058c0d5418b82c2062a097c11d025d05f60af817c82f7057c0bd42678496099a09cc11f027107ee03181fa825b0dfc096440b8486102a2cec0670fdd071602880530e5107060e082090389135607182aa8903123c24041fb82c207ec3fb44d185060a92257c4d5095d132e064806c8703018c0b081fb07010e6e0ae885285a30c6424342cd87ba0fda0c2c065108504b6125806505ca099a015c7890f1600ac096805b10d504b601586d5025a1b543c5887f005504b6032886880571e2c01583730f2500ae3bb87930f160b3409682d10daa) (ReplayFast.packedGroup 6 0x1cd419dc1ed0b6505c60b884d30046193406d873506ae09c40f2c3ef04a9068615186b682e30c0c17e829902e206cc105821703861cd41fd85c082e305c41ac848108ea122c06a8187836607920b8c0010366134c1058217038606840c3817105fa0c0c14d87350b65061e06a81b300d2082c10b81c306060bf42cc82990056061c2e0838d054616fc137868c83c320a403641a18416085c0e181b3041608441248592830f082c10b81c306060bf414c80e700560a3c2a24001830e134c000820b042e070c0e381a106060bf414d81e10676189c06c8632867700e432280d9005507861ab8023023a06c440f847508ee13143fe81e10caa18ec14880370ada1b2c12b41e186ae0e741d741a180460cec0d08627007213f4322835703c2207c3fd848886770c0c17e86550c7606cc14d82910b2a01cc2a24001830e071c2698023000213f419d8359103e11d424582df03c1000610b818709a6082c0e1830305fa0a6c00082df81b603543264001807e071c011800108f20b7c1fe81a18366068216fc06d08961fa41ab873504a900061b680470096048408f848d0002042416f81170ce10b7e023800105be045c33a4001873a190c0d982910001123608b867a86db000c1b683fd84e219321b6c1b303c21224221873501310cee27e86450d2a03540d0c1e10912130c246418789a6082c10b81c3030e13f439785af06760ff431580d503420db434441a1830e16bc1fe833b0c56035410582170386134c27e85210342193c226848b03c9193e06a802306060bf4180864f00da012c02380bb0cfa0614347464f822a1a3c33e818504da1a322ccc28f00551486290859887fb0cec10582170386134c0c3872f073a13f4399433b8b5e082c10b81c309a6061c39784fd05fa0c0c18087dd004619143138359103e11c421e833b0c8e01241cd433b873a19141ac8023103e11c40ad800d001e19441bb864f06760ff41a9835f0cad193e1b586590c96201432745af8416085c0e184d3030e1cbc27e85af0c8a0d641ce80230e62207a2d7c2fd0606134c14d820b042e070c0c3872f073a13f42d7873386b2059c398c475098a0ebe39a83ae8b5f048c08f82910b5e16540e68073018a1972397c4fd0d2a0d6432a816708ee1ff432a80230606047417e829b052215b412a8257098e18ec01b86cb81e619ea263c2710d8d061e269820b042e070c18182fd0536061c23cc655052206cc2ca81710b65061e17e83030536134c01c80230416085c0e1839d08f2131c31381870c8e062c1bb8650898f06cc1488357091a16bc2e084c703961ff412a85210c5a19ae138869a8a43062c1bb83f488f305c4335852086db072c1b6804903c211e40c1466b83660a442d94521873a00e431381870e62191a0c3c1cb06da01240c3818289a7134c27fc211086d13f627e872f0ca513f60d781b30d2513b627681cd03921a8a276c30305fa0c0432f81cb0cd5134e105821703860c0c17e84d30d5a192427682990d1606d427e828f0d4d13b632486ad0416085c0e183030242047417e812302be1d3c010829b04960a441ab802f0d4a13fc276809109c6148428d825500f2126c31784510e95148613686ab032e18ba269c20b042e070c181812105fa048c39986cb0a421d540af874f00420a6c125875b0c8e1904325804f09a609b432881970c4d1d6e0d9875e8eab0844105821703861ccc29081d50d960c0c17e87550eb51d7e14884fc8eb7191c3208645039206c427b475585321d523acc24b054d1d3e09081230e9d1486365820b042e070c18182fd053214843aac1b30ea91486290864503621d5639a84fc8a430a8c325864d0242048c08f815f00421cd413584f30a42146c1f0838d018a01e413f474f82f6057c1a0802089fb048409184fd09fe0082365c12102461b2c010820b042e070c0af86930ca606bc18182fd05361d3c27e46cb8416085c0e187330ca60c0c17e829b0d961d5434946cb8d42092c35c836f005e0d040bd86cb032e18e406a875784da1272399c30302420bf4091816100420d0414d87330ca61d54349817b03261b2a3aac1af09fe1d3e14686c48e97012c036473385fa0c0c14d873305fa0c0c14d81b109fe1cd6148828b0c991cce1a0873303660a4427f47338c8a05ec398c1930ca113de090812309ee13d4010472f83621912207c31f045a103a1ddc09702550ece1d983bb06a50e961d283048e5b101c20683528e570c34394c21d012204aa392c6e704da1f021efc23308590776193872483b3077410781d8848b0f7c12247278486108a122c245086d1216096849103fd11be23784848e4b08cc21747098836107c1dac3bd076a0d4a382c16d03d912c623284b08e0705b40f7426384c60d4a236c3c30142070a22fc20f037d03761638304812b025405881df0236037422f846c8e030d6c240425b84ee096a37ec36f03051bee24080d508e51bd619b81828167017c059416986b605a230ec48b03c1132e01280450995180614482548b5b0a3415942a185420c121cdc36d0735161603682b308a611322b2c2890ab30d6c12a42ef86b60bba2a9c36b004a035c24e454986da012406881cf00da20ac0c145338706062a28ec32f02b1127e23d84978ff605a2240c02d035e207a22dc05901010a761b0817a852f00d403e4287852e0bec14e40b786de))) (q (ReplayFast.packedGroup 6 0xdbc0298123023e03140e384ce81e3048c090815f007200841258303023e036407180c5054a0f8427340838496000c020864b01b20a3427180e304961a6410b821103aa198c0e4850280ff000c090812300fe1ad4125808302be00e4010408381061a6c32680030082085c1058211037a00ac0d780e303aa19940e4859100e613da041c07f0d6a193402080990cca032c0414099842e0844091811f018a0a8c0eb407f8d36193400180410606048c08f825900a60dbc04c80c70196199406282a507da0f840e3807f0056060c23d847f0ff6128c24086d50d860d54134838e80ff0dbc0298039030611fc25186d504d203c403f409981320964001830301c60a9a04cc69b00060484091811f010603140e3809902be00e401084db01e3065c361409986de014c32680410056060c23d87fb0e01020e34d864d0006010410b81210416084409181d50cca072426f84dd004200e40de802b035e150201fc259075d000e001863302221ad4025802900820b7c326803f06060a94153808310e21a6c04c83570055020e08880030d6a09b4319400380020104088803f06ba0c0c10b820b00060a2404182df00520a9415383f101da06f42288099051a192c43886468107000c1468626800700040208111007e0c0c17e80830c4e18c406c8295075e03b40d680028133064c059400384d600bc15984a70952000c2218098810709c402082df0222020c325804b00521292047c06d08961fa443982548107010401282ef0082044401f80010606085c10582fd0602020c0de80bb0aa603c2041c08f004a010416f8111007e0c0c17e8295010607ec0c98699009216120fdc1230242057c2ca84f3004205d42d0408380820b7c0fd804105be012c012808309520aca041c7e90105023e02080010222023c01f40f182ce1a52047c1ad06060bf414a80ed054900fe1818121023a0bf409186510c6e1b0c35b802505be09bc025828d08a606bc348815f052a09fc2bb85190a36023c010803f0cee03c4225806c81e31fa422080f104a5114e32886370d861adc16f828d04de0c0c09082fd0246114c348815f052a09fc2df851b004205d42ee4453809609bc012835790e61bea088c04106ae18dc08881230242092c0b080210046194436182ef0d2200fc1fec1170ced0bbe13882ee86af0444000821704160d7427f839f07e208fc0c981bd06ad061613886c0826b04543214111826a044431a816f900a18fa088c04105be04d4000835d04960c0c10b812104160bf409181110c8e01240b78295005201b4224843d0736061432a416f87fa044609a837504960444134804106060bf414a816f098e19ac024839b08f61fec22982710e0200aa229c1210246057c010803f04e2045c339416f80020d7410b81210416048c1cf83f1079a0e4c0de816f02be0082088c04105be04d4000835d04960c0c10b812104160bf40918295022206161cf83f1079a06f40af802102de08fa088c025022201240368449089a10f4229839b0b5a1b1a088c47502460484125815f004200fc33681110cfe061434e4475804a11d434d868905df1c043f382ee88eb0094024806d089611243fd843d07361c0434a41358082194431b86c30d3e1224366804901aa0094146827100da112c22487e9087a095419b813508e9122602480d5004a0e6c23f885104e201b21cec6470d461a641ce865e88f3206c04c44758546199a228c26904da1adc1f7c371071d0ebe18182a4873b021c06584a086d30e7c416404180821aaa06bc0e30189032606b86a680831924181812105fa048c02080c90042092c35286a7052a0a34135851b0d5209e431780d70096129a064c20b042e057c0de834d00020d74181821105fa0a5406483cc86af20841e640c987e210da023c345079d010635480230c92085c108804106d20dc41bb837503ae1a94023862f007200dc13c86a710420a3413583570b55011e06487568083008c0008649042e082c0208037007e18bc0de868b02ce1abc35380d704e2154c17786a5093606142288681008e01b20b3c35d06060bf41f8839f052a0f32020c00106ba19240b383f1073e0a6c13c86a71042010414683cd02ea05bc2d041678cde1924357839d007218bc35382710aa6059c352439d808209e4000835d0c921a9c410828d072a0d5e10b820b04220854091811f00e606540eb81ed018a1984066854e85370d743a640c98246047c06380c9018a19820f2c3770729059e0c281110d01000600086490d5a134c0b381b503ca1a2a0b3c00109a6059c0f2c039007e18bc08b866e82cf0bf4181829b00021924356829106ae134c011820b042e070c0f2862f0d160a441ab816708ee1ff412a836d84e21a9a0f2c68b004600dc337811d103e11dc3fe81e504ad05ae0b5825486b303641468544853302bc1d340018002134c14c86390072082c10b81c30ca613f436282fd06060a6c146833a85330004269865300460a64349803f022e19e214cc70108ee1ff414c82ef0d890a6613886c483cb03cc2b64171810e032c04c40018416085c0e184d3000205c41ac81b300460c0c17e836d053218cc14780d90a8a039c0d9828f01b20d5c1ce826903c90e762df82a304d618c21b6c35905fa0c0c14d81b305220cee01b80390416085419d43598606082c17e82150c4e00e401b829b09fa) (q (ReplayFast.packedGroup 6 0xe7c1f881db0792028c1e5403b822e025c0038003000200ec33a8375000e08444028273053610e204bc09704e21b0a04bc6ab05661a7c0b486b7012e0a541b78110812f0acc34f8049012e1aac034800105321a440cf817a82d30acc34f8049012e1aac0148001023a048c0b4800700c20a5414c866700da1a44225844903761fa421e80ab087e0a2422c41698496025c090812302d21a4416fc15f007a00820b4c2b30d3e1aac0248029052a01b422587fb02d10ace04b86ab05be092c159807e85bf00a4000811d02461adc02582df0d2206ec01e80ab052a0a2404742df80960a64159c03b07f90a661ad8029023a048c14a806d030e112c0d687e90c0202aa14ac0db0d8509de067866484a7011412980e10cc5094e091811f0096012402286990cc6074c062423f835a02aa0ebc8670d490446011849c812f13fc00181d700be025c02081110d6e194434f802510e1044608886c283f7082c17e81db9016084421a41d7874e025e034800300ce067c355800300c2019c04b82110006018410b806703aa010403480e70a71070e1ce869682f700f41b281bb02f5068606f8002831b001c01a80028317039400140d78606015406b400180021b12054c2170416047409180a7015200f40df4167892a156203fc121024605840338020800301fc349835b00660bf4181829302ce19a400086530316031c0c6863904e2011403684970895063610b820b023a048c01a81bf0155062e03f80010ca6085c10580c3837e030a0c3c35b006611cc40f416780fe00043298217041606fc07080c38606047417e8293015101fe00086530606048417e812302be00f403f86a102ce061c0108293049620cc35c80c70186037c4328638818700043298123007a0c0c090818702be030a0c3c0010ca600f417e8303052620cc0c3829901c219a20c3c04302ce01fc35080010ca600f4181811d05fa048c02d80610c7219a40688293005202ac0d686ad039201b430e844c82cf06340c3805b02cd061e0008653007a057c09081230042092c0b3c26b0d7101fe181807f00be062a03fc0010ca600f40af83030242048c010824b054e0004329803d05fa0c0c14980e1106500060b38639030e19a4046800100ba01fa0c6c2710c71059e0c38669011a059a0c3c1870c7202bc181808d054e016c0004187815e0c0c04681870006062e03382a6830f09c402286a1099611240c381c90d59061e21e818082cf0154000411184de0682078c6a70d8e0e6c34d40d780b60a9a06ac303055101fe08a868480ef0104001862f00ee18a4030805f0c6218b403f81f908fa122c31381870c710336238843d03f101fe00180770c520184318805f0c5a0dbc020804300fe18b4317863b0396113a03fc637019209a403f40cb839611741cd40c986ba02ce1b8874c80ff18cc00180770c52018431886270082010c25340778c5e000c03b863100ce18b40e48211015e085c0ea86270082082c03f81c30c7206cc073854080ff18dc057830300fe0fc4154407f80ee18c400182610c6e0d7403b863106ea0e3a03bc0af022101d608e811f02a101ce1ae8392808301cc020807505be189a03ac0730082036406a863280e70104001805500e6190406c866480e7032c069864c8083000c32480410cc20334353404180aa032431740038006000403a807700821b0c0ca823e80830c0c17e800300ea058414a8041042e0484105812300fe02cc0ca8191037a01cc34886b7051a00bc0d7835b103e09ac3f382548167000403a830305fa000c0b0829500ee08fc059804100fe085c090820b02460a341d3824b004200e40de8691035e0cea03fc077000201fc11f865081871d64010407f800601d40ca865080ef01dc3288041000601d403b807f03221b0c1058217037a0c0c17e8295054a06440b08121024601ce125802100e60acc1ac407f80ee1b0c001807502c20c0c090812300fe00e406b407f8082000c03a807700fe0c0c17e8295042e082c10881bd075e14cc0ed865101860d6206bc02104960a9203fc1ad00fe00e43a7407f8566194203bc303000601d410b8211032a0ddc0c581db054a09dc0c640758006085c1088123023e01dc03a81d701ad01d603b80750416085c07881bd00fe0104091811f03f60264062864b02ce0f8406c854683f701dc071800282cf0c0c17e83010c9606bc05d40778416085c07881bd0082000403b84ed02ce025e33381c90d3d020e34481c90cb901de03b8211042e075410580f1037a047404184f509d2025c4108500810701fc020807701b2084410b81d500ea082c07881bd00060004181812105fa048c14a8083004207ec12982b3835e1a42129c54100e616420fdc30301da0aa203bc217041603c40de800106060bf4154829504a501d61818259054e07ec12c820b042e03c40de807f00060104000830305fa0acc1d7829504d6036408e82ef00ea038c2b1852b012e150a03ac07700ea14a429e80970a6d0bbe090812300420364091811f01c603141f084e48567191c410826b016e1954129c0ed0ca107ee088834b0416085c07881bd00020d0418182fd052a0f34001821103f60f840eb41fb8246047c06b41118606096415340f180060c0c090812302be00e4010824b054e01fc091812106060bf414a815f000600e40108083008203c4323826b01c6) (ReplayFast.packedGroup 6 0x10da0b4c41303e103de241846081eb03d407b802082cf0c741494135845620da06bc2130412085c06b412383d2100a088c5230a4a0d4a078c285075102de20f80b681b70bfc15240d78fca06a410c40d587ba090c384843881a707a410c40d1867e0cf421140cb82ee0702064c0f9025d02ee1f58352816f106c1a940b380da055a051c32d023502661eb83db06a5025611a8094812f08a4381404f809e10fa044c21d0111018e10f806280af015c41c408f864e0f7a033c0670921022618983ba81070c3c079821f02310116189804480ff204c0994077865a040c0994071848e10d2036c3dd015901a6109820702da06fa031c3150255017e11e82430bd500fe01f82a880970f1c4074049865e055a022c093025500fe0448061054900f621d86068053091c09c40278242048c16f4025804a009c31a8029007a01540d0403d8052062c02d83a6805306340008121023a048c025826900d2000c41980a500be0a240d6803d00520584010824b008a01b40ca803f09b500a60c68123023a01a400180a5035a0004419828900be012c134811f00c6022404c81c700520122031c06900060634000805f009609a4419803d0246047405281ad0512085c090821103aa00fc031808309ba137c0104063809609a40c6806900c6000a01fc029007d01a60258269031a009c000830100b60164038805500ae0b9c034804100be018c01840698422085c0ea811f0a7214c429f81030d0219fc0e4865a80c7048c08e80a5035a20cc14480288097063406b807c808b009c364402986b60112013c029004e016c13a80628053009c012802904e618da014c025004e000431b802900c205ba014c30301920aa2013c027004a18dc01483030096018e0c780028053009c181826900521aac35b806300d21a7c153806d860606840e982a480d3018c091811f00a61e3c33381a101460312031c05900aa1a7c3c7866680bf047409181bb0149012e02a82a680930c0c17e830101761a240298168808b00cc0b5403d8d1600cc0cf402984fe009e0008303004e0fc41524027804a00a413c862f008a009c1b88001073e009413c863d00ee0d741c8819902be06ec01e817d079601243964045804a00a413c800106ba0c0c022863d054a0ffc1cf882d0093082c108805e808b09e4012863e805300a4000835d07de0eba01fc02b01a6197201dc03306b6207a014c00107e20eba013c6310c6618ec316826b016d00960008097004a09a41ae80b3075e025c0008303004e000c03080690551009e125803b00fe009c0308110804f00940008097042203540348185100a10d2012c303008a0a94022803f0002025c012802900c61a34068803b0d6a036c013804304a500a6068803f008a1ad406d8001012e0d7410582110d320124025815f005201b4224843d07361aec35f86bd073e0fc41b883ff06a6017e12485148097011401f86990092034435a80db004a00ec3468027804e01b422587e9023a048c0c381db0ab10116012803b049601fc0258111049600ec03f805f0092011432f405f849600ec06881d7024604840258021004a057c125803b00fe0344014806d089611243f4843d00be023c144855904aa020c37a408f8076092c03f815f00be00a40368449087a034408e8123015606b40c380830301017e08e81230d12017c0ed81868097009404b8001049600ec03f80d1023a048c021806103ae01a4276804b037602ac144802900da112c22487e9087a132412a833703061a8c19c83d280d30dd41ae83f104c20e3a025c1d700d2012c43080f080d304740918695004e061c03681ad089602ac3f4856480970474091804b035a02ac144805f07360df423e405f8d12009c0f085588097032c0c38688804b012c068803f000601044108043002a005c000809706ba192c012806d089210f41d3805f0d320e6c35d839f07e20dc40fc83c8809700ec01f80030082012c410801700d201fc032806101ce04d410a821103fa0a342aa404b8d6a019408a8682807f00a4025803e80c7064c0bd404b80c609640688001012e0d741cf83f103860f241e58289035a06ec050808f107e074c02580db02ce1a6a025c04b030d074e091811f03a6017c06241d781b609da047c04b0056036c04741c38076018c00081c304b20c0c0eb41c3823a048c05383c70149018e00080970006005c00a806306e2070c0fcc39f03f5070e000809700c60d741cf83f110420f22031c04b008201b4224843d000603440fc81c300c612741b581150d0d070e12c81c309da1bf20fcc0410006017c438849d06d61a8a0ebc0e1054d067e000811d0246029c0528289035a06ec345835b02d5034604b80d106e61aca068c097033e0c0c35980d1054a005400b800106ba0e7c1a983ff0d61034614a8029033e1a9411f804b060603440368449087a07e434b82a7033e1a9411f80d105321abc1b581d68533048c08f81d301c20312068c6a70d4a012c181811f018e03443308089054a071c0e981690d2d0a56353819f0d4a08fc0258041094e192211fc26f0d4d067e1b6819f00c21984125803b00fe1a5c04b80010d5209cc06486af00521524353419f812e067c35441db851208fa0cfc8050d65028e0e38168807700ec00380030002025c1d78371014505a61b784ce8223038404c40a3801a003c1ae820b05fa)))) (q (q (ReplayFast.packedGroup 6 0x144a006c01b09f601ec04e801502c2007c0b2800d0212041c210824303fd0036006801504d201f4071815f0286143c038812d0a12041417a8267055a20fc286407b83fa142200dc23d001a058c00a8165003601ec11383410432009400183ab101e02aa03dc0d9014a01ec11084f880f7036403d80a582c600540b28219023a0294001407b844a088406c807b014a0d0c1a8815f082a076c0da81b30efd0296006801b01ca02920edc70703621c4206cc249013a0884277407b804a1f9403d822109c2141c0a6843b0a0901ee01287e5044213bc04e80c7001a005403d827703b60894110815f04f2036401581af09f109e6006801b018e02941a68343002a01f41c6827907961c8a0edc3450442076c04e84ee83b7076c06382a883b70d341a183cb001a031c00a81db04ed0d16110834306a210543de4341823a08cc3f241fd82c2059412181fc85f70ec421b8205041e10bc17d83a8867302dc4034333883a10c2053c011000e029a18dc35f0fd50c4e103843485cf107420c81f682fb0cac0be42c184be0b9a159c31b086a081c21b4211820608420dcc3e907c607da0dbc1b703720862154c00d002a01ea103c379085e0e7c10342a786560c4c1984293850a0f8c15440f1838a108a007c00f01e103d600780f4849f003c15940bb801e02ea0eac00f03a907c600781f08133003c04c41d7801e075a06bc00f01ad02de00780b681ab003c06a424d801e0da2125c00f076908e600783b2846f003c3964209801e1012094c00f0251081e007880a83ef003c1a941a58bd216d41d685e28137084c10481ec8043003c04d8020804f003c0138002826f002c0fb411984720692079c0ef023101e60da81af0f69014e036814e801f0a4c0074017844208da007c00f01e6005c0888514803b038400140178876149a007c00f002e0ccc0294017849a092c1538017003a038419980030fc5003e03c80c7001e092c13d827d068e0d0428a8391032a092c126824f003a08f403882a7049204dc10382e703fa0b0203cc00f068e0d04125827d04f60e4403c84e6801f003c28f4117822e1d220edc38d00f9065e233833082e308140b540f381e61442093c09f0191044611381da81e70d2c1a38341069e08540884097864a027c097406980d2025a00ec24b002e093400e87f1104d0336079812680a70934127811f060900ee3d78775036a1c32019c31b0669003e007835504d20d1c1a0838f001e09ac01d87cf06720d9c1aa81950f42014c0cb835700660d6c1ac83f1068a127c1cd403b801e0ce41b38355032a09ac3d0819706ae0d6406681b10075003e19c824b06ce003c3cf81950f8d003e125836b0f060ce43df87ad001e03940b8828d0e290dae12583670672065c3e3400f801e09a400b807d06710d9e19c8269002e003c040435984d61ec21abc24b097200aa1aac26b0f990d1613587d0867708840ed433984960ce436e826b0dc90ce6138824b04da1efa0b8c0e501c61c540b8873a866f079c11487048527092c12683dd0549099e072871b005606bc3d8425385da0cd20bdc17b07ed08761258292809f0dbc02784c1007507e614187fe82e300b40d7817103f2115c19b8477090107e6027817108aa11f207ec22104a5004e00980fc8387088c0fc4127824e12dc1984133838621b4099406580ca1212095c21d025505f6058817c841b019413340f186a6069c07841ef841a08140f742c982be0ce2064c22b019107a60f482c88673058c0df430786120c1c304430186021ed20ccc1b1035e1c7a04ec15f0331008604e8020808f0cf40234321882207ba164c4091061037616480dc833305840cc40018e6a0002189c467026507160f381c485c70b8c150430185221c3a16fc59b05be164a177c2fb05490b7e0ef853a82d3063c0b442c1869e0d1c2114263848e098a159c31f101a10a42178405040a0fa421b429b846a01da0c3c11d064e061a059c0b3053308940ed405d847a10d2004c055001201f200cc01900b909ce123811d046609ca062c23d0446092200cc0190026031214ac7e31049098e08f87e504c50a4e1bf882483f7091c08f87e5085e0ee40fd404b8462012a13bc15f02c2066a0ddc3bf085102ce0dd80b300da179a0e0c3610381087e046828683530c5410f81a900c503f600380fc82f305e40f940bb87ce02ea13ac3450795068611081a084e71f94193811d03ba07ec1cf80ac84c70c8c40783b703f509861c683f884ab0b0418241f185520aac1428262831f07b41b381f08167063c30c818f016508ee14283ce831f063c11581da82a3092411d815084a707bc106824880bb0174083418f831e06ec11fc23b0fe906a623281a8842b08f40b54211857201fe196807e83ab0f8c0ea41fb80e202b41bc818683f3117c12441e181e60b120d0c239049105d611481750341076e11e824883af10dc21a83e3016d07561f4872c83a708a420683c50855011610f80448387087c3ef40f1876a03c41a941bb818e05420d6c1e703f906a626b842482ef08a40bb835f03dd020e18a808301e606a2004c009018906a625882c4834300d40de419f87ba0fe2064c3210191064e1218421031902ce06380b2831f031c0ac418d87ba10e20c5c22d0309061e3f1880a830b0efc4074181848610da0bec2350235028e0588235014505be121816b87ba) (q (ReplayFast.packedGroup 6 0xefc1ff8417021a0fea0cdc3db050607340af8166830f08b4131418584e600a207fc32501fd05e61bc801a82a304440a840a5877e08740c280a5040a0f64219837307e505460a8817900da054a0bcc22f02a3044430c412d845a07dc217824d100502fe1918283025a0954010c0bf004104b61918283107e0954132802180421362091c46f0345047e216842f06c6042207fc09f09b103b606881da81a707e409140cd845a07c2060c04703f902b605b810e8113002c05e81868053002c014860d00da08e2014c1110396002e006800b04e605e2005c00b02f2054400680bd061200f42b986150b760ca4044846108c612cc25e83310562158406080ad00e21fc41498029070203fc3f0861103aa03b41e68365033616a2005c17902a2003405e803d0ae61854194812d063e1844005856105620332005c12d063e02b40388379048e08c408f85d903a6034c0de8213018204242158029036e002c40c81f482f3054405e82c882a3003409e800d02a20cbc0a0822682a3003409e800d017a00f40a8822306520c240bc824b0112118c25e8331056205041294223828202ca0a8c32f001a05041118150801b02f411c800d020a07740478363021217d2070c2350fe2173a006c0bd04720b24127800d0562051c129400d807a03840064239865e08e40888152847302f411c82b4849710ec2bd40e182060c2407082a68473069c00b830a81c308d43f88306817b01b419780bd042a055a05ec239045e1fc401e82390496099c194822b028e0bd4173810307ba08d403b846b088e0b6412c82ab05de02f405f80e084cf051c21d822f0c2d092e11c822f028e0aca11cc32f042a054a0c6c1030b01035621d8574801b051c006400f848603540c683dd07ea107c20d81c1001d033604980cc807b1fc401e41cb842a061a09cc445093500f601e81110271061e21d862082f310ec2e14139827205d6205830a8273085401e40cb877a032a00ac139002a1ce40e5873681f7104407d817882731edc3d381c90e8904be164861881eb0a5412540a9818e02a201ec13905f205d407a8139055a00f207ac25f02720b241ee87db108207e41c3819e81c303d4070812e825308b4094842c827304e40c381b9881617d209cc06d02ea091c13380710c1a158415686050182097c09c81b905820b84086827a82eb05d420585c882eb05d4205843b0bed05d620585ed02ea0c24205823506560cc425d84bf023617d41ee823882eb05d40c38586847302bc155859d002a08e20c3c32f07ba08742188437066608140c3815282eb05d403682c884731d143db82ab039216743d3417582ea03040368071015a00a417285d9045a109c0fb417584e614720acc32f059208e40ac409b807200dc04d8174861710ec2ff420f8712006a0d3c43b0bd1041e10781a7020d0a560628294860f10ec2ea42fd8876188a054c02500820eac05440cd861a03320e0c35d0381033e3d986e7019e1d02160c25f084d006600c82c083570cf40d542fb814e0a5a0cbc32b032e05f217cc43b0c1d0bd621d8588852b0a54036804885cf10ec2e742b38876176a14ac561052a012c1644295865e0a54164831f025a055a154c3e906650a56133830705520b243f881d30372161c1598294859310ec30d42b38656065a154c40b0bad06e60568071083206e214ac5cd02fa161a13cc5ef0bda09442f5427790820f7416e84d084d30c2c186857484ab048412a426785621832129c43b0ad5093e21d858e84970cbc0598249001a089e1138150801b092411e824901660c9c113800c8493185402980b30c2a08be0ee83b104660f74420822f030d08e61398156824b04940a740b3816608542fd80170bc902ce05980530c2902ce059814b0c2a05ac12185f0816702cc11c80f180da1852069c0d301e108e60ab80b3847202cc1124239842a08de21d8624845f0dcc1fc42258aba08542b340a5863e02942144123857e048a10ec3d505f50416193810484330be419a401d817e0072104c4b30959081e1ba82aa83df0fa4106406180c2123a0ccc1ef035901e60cc807883ff0c7c08241fd86ba0e520ddc23d044e0c8c0064191832206ea06cc3630742006a006c00d01b104160068104820f003408341fb801a0ce20dcc00d037107e600682e683ef003410341f1801a0aca010c00d0041003e006800e83b7003414a40f5801a03d20c3c00d030d0756006824e837f003410e40bb801a02ea0dec00d03a905c600681f08133003404c4109801a042205bc00d016d035600680d482c70034125415f801a08e2094c00d046d02960068208813b0034094401b83ee003600d80a5001a057c04e851282bf144c28b81bf02e213ac052800d02c6057c16481bd075602340d441bf814a003408e822f03b61422052c4f10037058c0af801b044606fc1d58025014900b6043802c83b7090c3f241d787ba1fca0e7c3f9073e0fea0e6c2bb03f104361af835d0851002e0058007021906ee01c845a80f301e4387416585fa0cd20b0c31704a5035e10780d6801f0264007412d846207ea084c24303ad041e1738434820b089c11e80d98626205204ec231013902960b18165047a0862016c02d08f2207a04ec3c105910256195809480fb2104393816a80f70c8c0dd401f85d2220200ac1cf039a1e72006c27700360034285838d0036) (ReplayFast.packedGroup 6 0x54e10180a482a30ba4052414d85da02920a5c2eb0149052618b80a4827f04fc052414786ea032a06fc0a50632136406f883e8287050c0524145829202920a0c335014904b63fc80a481970e5c034838e814b032c052412180b2133202bc1f300ae0662065c121042a032a07bc41101ed005e00b803080e30e542498070824b0e5c0348398807b156c01e852d0062085403681248257004c12e4129848e002a022c8110089049e093812c81fb165402f859681731f2405887d4802f005c062406987120d7c1ae83610252050409580bd017200ac3ec81b100d102e605c80fd038606943ec414186be04a43dc413d852204ee0da85b8826704dc40e41318dca02fc3df412f8db602fc3d5412d8f8602fc374412b87120292094c389014a0d741af80b9071602f409580c5002e00c4094861a82570e2c1c4835d014a02f40628017006205341c4838b06ba029409580bd018a005c0188149051a06a42b9412b814a02f414580c482530534052412781620354370411f823e1f1405f86ea82471f5406a86f0823f035408f40778b7601dc062401b83ce043400d4121848605ac052411f8dc602c437540ad815a0f540c0410784b2018a01ec14b00790416175825f016903fe1f882aa803702dc00d40f787fe05e200bc2af002d03561388016819b09bc00b40bf84da005a058c26b002d02460ef80b0811f0d24047400b819a002a034c09500d216ea035c06b002d0036048800c8143028403140a387060ddc031404980920a0400b409d8b0e040c30a409182260454367408d86e2081a01dc03b011a1bfc0d88718811b06bc0d9878680c709fc06a801680bf094400b404585b20bdc16b403d81ee00f200bc05f01ee027400b80f7020a005c05f81070146178403180910b6201142ee808d01ee07441e185de802f005c07f40a381ee027408d80a3042a162a051c461097e03dc10a87f10ba2053405180308237051407b411782da03f2084c14d01ed02fe05f805f80be181205fc14b014a085405f4105829a1532051c0a3020a02ca02fc05f02d5041e2b8823d02d615e2082c40b01ff17ac10a85f881ef0854052c0a5001604bc07ac017012903ce1c2820e81db04dc42740d58e4a09c413586de81a708243f040c5812a0cec3064031812a158406285350062052c297809d0ad608843f8854b046a155c20581e7044a0cb4081813301de0422062c1450061030e19e8274817b0c640f140b1846a02c409180a280eb1d9c0898752804f000c0138217041600941d580c2803b01d400e81d681430a8c1fc4095817a02542bf81450bb102562ec80bd012a05342a84095814215bc05e809d102a17a41e883150fe2171c04a80c50b69025605882350e5203dc04a400b80160542065c00b0be502fe0058602817b002c2f340a5801617f2050c00b0bce052c2ec409f8822079c0b9810d03e6086c079404b87f60f6c1ca40498dda09c43e6403d8016157a018c569001700c4005803d0bb1002e01e809f00160854024857e80171fc4005809f042a04ec050804b0bc60ac418481968143002c09d817d08d2118c10a809f0b6a1cac082856e801708540058550813f08540d3407186ee0802024c1bb030900c610a806d00160122014c0e30061002e3f8809f014200a40058071034d00a60dd80288143002c2ec8071842a01c404f813080e3027c050832f005201c40a940a180da0bd204fc1470fe2002c04f8233064e047c2eb409f8fe2051c00582b2812f0c440f04071831601c2047c33f01a501d618e8074811301e40154077875a186a03ac121057a121a00dc1e9003500f63f8800a804321240c1401d863a0082006c1170da1002e01e8017001a04ec052803d011e085411e808905a6002c11a807708d6111c0818329012e0c7403a8283102a0fa41f1843501a20b640ed8259003a0e9a03ac23d01120cbc03a8283102a0fa41f180ed0869025e11a821105f9023e01e81bb020a00a2005c00b042a093a005c1bb017a002c2c6407b87ba0aaa01ec03d001a04ec052807b017e02f203dc07b017a10ec0c582350422184a03dc127017900f6164803d009601ea01ec0a5007a0ad4044832f01fe055a01ec0a5065e054c116800d014a04741938587011e07742068407007a090c0e283a3025a07ea01ec2d3081e023c024822d021600f403dc00b0c1900f604b809f03d60b4c19782f1020600f437c875d035e16ea01ec32f05e21d8a006c07b042a029401e8289001900f603d803d046e06ec30f403d80f6085401e81bb02e902560ef81a280f701ec005809500f6182a04ac03d00f701ec04a843b0316185a03dc129012a04ec09e80a1031608d4195826901aa01ec0eb8841055202bc20c815f023611a4231821f0255028611480f508da02840658106827b0c9408e81d707ba210417184d082530254052812783160bd205fc32f024e054a04ac13b014a185404a803d065e02fc0974095865e05542c3832f025e077419382950b76158404a860d076e0aa4094413b827a04ec10a85c6827b04ec2e24127824e055a09dc0a5027a085409d800d0ba504f62e680bd03160b9a09dc1bb060d029609d80a5005201b42ec81bb034d04ee052813d04e60aca084c18f02110296052813b02820cbc014806d030e04ba086c1730641029611f806d02b101ee21d85bc80e301c4191807b014a))) (q (ReplayFast.packedGroup 6 0x15cc04186108007043c121801302b2003c00140138292004c092401d8002025200dc00101e900561f1801a800308540b780230002091403685f10b9206342c080450535004e0a68140802308442c4400d81a6025a002c3ff10ad000e0318003000a00940318003000a04cc00e800d0492040c2c3400d800a04141798063002a00740898013059605b2002c003000a01b408d8063027e0bec00b871d018a00c40498572800b000c00280628007018c06f816d020a0bcc16580130226007408282f3028605b4008810b0006025401683fa8007041416382cb00c601bc072800302120524207833708220c1411d80b907f601da002c12d00420a5a000c001000a096410a800d027e0096122800900f50036002805280030964083800109a20fc405e4001820e0964017801100d2000417f802901320a92000c107000a0964006811d0606009c15280a707e20004020803c801b041c12c802f00220bcc0a48305050a03cc00683ff1081003612c811e800b00cc12c8063017e0b340198259001a009400280b1006a18cc1c2814907e200dc06d82ce806f009400680dd01b20ffc21840358066096400680250596047a019c3dd04b21352017c27d026100b6056810f06ca20f2015c12502ea10c2014c2bf05760bca012c2f30019008e10a83dd02de09842d1402180aa20fa00ec01d0ecd001e08a80070ec900760588764802b04dc084881c8027004c3a9401185e600160a88005003a053404280150022046c0a48023004208540318025041a00ac0d54025804a02cc01486d28057019c10681ef050613640618119007d00a6081857c8047008c0a68005010a00540318149075600a417f82a1017a0eac1fd8085002e033c1d583fb006100a600a83ab07f6008c0a68005010a0374379802580d600c2011c015000a0c0c01283ab07f6059c0548030803b07fc00840158022053410a8396802300440a68005010a054400a80670146213408f4015829a00441cb8005010a00542cf85a303ce008c0a78241003a200c249824502ee0b7c0974023829a0e5c064813501f208ac42681ed06e205ea00ec14d000a021400a859f0b46079c00883970482200c249824502ee0b7c0194015829a00441cb815106ea0e5419f807c80230534002808502a2018c2cf85a30486003e0f3806700ca06b2003c0cd0ecd00160a68005000e01240304007803a0e5a002c14d000a02c40a88007001e00e4014815b006e008c0a680610022039407180ed000a0b0c00a801306b61cf438b8765051a021c02680eb0272095a00ac1090b46001c007814d02a203b4084807101f6167a007c10900be001c03080e50212005400785a2802b0544003814d00c20014015801506ba067a015c01101ca04241fd829d005200ac016802f03620a2c2dc402f81621c62016c1af051a16e2015c02b005a0a3c09d402b81621c3200ac015106a012a00ac3f901820fda003c00700c100160308005000f05340a88109028a001c0a8814d108205bc01d4005829a0544030800507ee00541228120800b05340a880ed000a100403a802b06ba0792015c14d000a02040a880610022039407180ed0056103c01787410f82014401a87b2805f05341ae83950136011a002c06102a2053402c8005002b004407280e302120fec1fb8371072a0d840e08029011216e41808015027a1c4c37b804f0e1500563e18743009e1e92002c059008605340a880610022039407180ed018e016c3d987610e721c3c3ce87ab07e2021c017836f002a001202dc14d02a203b407180e500c20044021805901fe00d606387670e821c743e087a306de021c0e4802f0009004602d8034800f0fec1d58025039e0fe40a480630142167c14f84ab06f6039c008800701560ef40b181bf03d1018608485a880bf103c2cf404987f60fe41d58025033500ee0688492806b096c25583f8806702c406a86d8805b02c43d7402b8212167a010c12702460dd416680ca802702c43a8400d805a004c006802b01c6051c010402d8092004c0718746802700b43dd802b020a016c0ab810902c2004c0e4817f015e00342e681d90956057c00f805e805b003406580af011900ae0068049028e04c2009c01300561e841c1800d01961f32015c0c701aa00ac01987a90f7606443ca802d01ca1c82019c00d028e004a016c35b035e00b2015c00d00921b5c05180ca802700ac0988105001a02c43cf85a506ee0654009839300e600d401b835f03820a1c01d8032805704c4082800d0f4216941bb8195002600ac1c98073006a00dc03c835f03820a1c019c0e901f9008639d80b10e7d00160028101004100160ae800508fe060a009c0590931003600680e500c2023a006c19f028a04c41ba81550066123c10680130019023e05a813080c3067c03080e70066096a030c19f01c604c4030803380660dd41ca835d059900ce1c481090066064c2eb808f01e60f540b880e302c900ce0198155063621020bac371019505b63eb80b10f9500b6146802c81db02140a180ec816b038c05a4131826205b405886dc82db0354098416b82e601a40ce41658fa60354377405f8c22017c06241058f9a02c43e3402b805602c43c140a5820a029205ec0bd014902d605a80a482c30864052415f85a2029200fc01f014905660b080a4806700cc052415782ca02920aac8810149) (q (ReplayFast.packedGroup 3 0x102c011801f042a09e4000827702a5000600080030016042402e8111000a02cc40a83d1012a00c42d38117034216dc2e5811b0122160a005c003000217d2001c01d0006000400d82430016161c0f38181021e106c2d4800d002a106c20f800f0486002c30d8615013a15cc2e683150022082c009401588360f9405d818901ee05cc02b816a8027052411a829b00fe11a415b8463074a027c05b4011883e0052007c1e7023a08ac07c80c9038a043419b80d7011500362c3800f0c22185404e82b9061e0cb416a800d096a15cc257822b058a03bc0b4400f8c2e184c07080108007006c000801d025204fc00180f10c36) (ReplayFast.packedGroup 2 0x2102c0018005021217d2002c001003e000c000840b000a002c0e3829900ba00340a582dd05c20b6c01580070236003c0af883f001218da007c01700c604ac03a400d8816046c0b08153001a0064052400d8056005c3e6400b812a06842e54005800606e400040038002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14924 : (runProg 6 (evenMask 217) (s14924,get4 s14924 0) p14924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h12 h28 h34 h56 h60 h64 h76 h80 h88 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u64 (R u60 (R u28 Z3059 28) 60) 64)
  have u58 := (R u64 (R u60 (R u28 Z3065 28) 60) 64)
  have u52 := (R u64 (R u60 (R u28 Z3070 28) 60) 64)
  have u44 := (R u64 (R u60 (R u28 Z3071 28) 60) 64)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s14924 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1410 u92 92),(R u113 Z2933 113),(R Z5711 u32 32)⟩,⟨(R Z191 u76 76),(R (R Z1870 u98 98) u104 104),Z3506,(R Z6246 u88 88)⟩,⟨(R u12 Z513 12),(R u109 Z2324 109),Z4386,(R Z6951 u104 104)⟩,⟨(R (R Z957 u20 20) u27 27),(R u113 Z2616 113),(R (R Z5247 u27 27) u32 32),(R Z7531 u104 104)⟩⟩,⟨⟨(R u65 Z34 65),(R u93 Z1527 93),(R u127 Z3044 127),(R Z5812 u56 56)⟩,⟨Z289,(R u103 Z2016 103),Z3645,Z6430⟩,⟨(R u109 (R u93 Z663 93) 109),(R u109 Z2362 109),(R Z4608 u56 56),(R (R Z7016 u44 44) u52 52)⟩,⟨(R (R Z1041 u88 88) u92 92),(R u113 Z2713 113),(R (R Z5343 u20 20) u26 26),(R (R Z7605 u44 44) u104 104)⟩⟩,⟨⟨(R Z87 u98 98),(R u93 Z1591 93),Z3320,Z6030⟩,⟨(R u103 Z335 103),(R u109 Z2122 109),Z3765,(R (R Z6602 u44 44) u104 104)⟩,⟨(R u80 Z811 80),(R u113 Z2509 113),Z4799,(R (R Z7146 u52 52) u104 104)⟩,⟨(R Z1144 u88 88),Z2775,(R Z5477 u56 56),(R (R Z7770 u52 52) u104 104)⟩⟩,⟨⟨(R u65 Z127 65),(R u103 Z1798 103),Z3451,(R Z6122 u88 88)⟩,⟨(R u80 Z381 80),Z2225,(R Z3998 u26 26),Z6851⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2552 113),(R (R Z4855 u32 32) u56 56),(R (R Z7335 u88 88) u104 104)⟩,⟨(R (R Z1224 u20 20) u56 56),(R u103 Z2823 103),(R Z5615 u26 26),(R (R Z1224 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u93 Z1486 93),Z2982,(R Z5718 u32 32)⟩,⟨(R u65 Z221 65),Z1924,Z3546,Z6350⟩,⟨(R Z560 u76 76),(R u45 Z2331 45),(R (R Z4470 u27 27) u32 32),(R Z6957 u59 59)⟩,⟨Z967,Z2667,(R Z5266 u32 32),(R (R Z7539 u44 44) u104 104)⟩⟩,⟨⟨(R u34 (R u1 Z39 1) 34),(R u93 Z1531 93),(R (R Z3205 u125 125) u128 128),Z5958⟩,⟨Z297,(R (R (R u103 Z2027 103) u104 104) u111 111),Z3690,(R (R Z6466 u44 44) u88 88)⟩,⟨(R Z694 u16 16),(R u45 Z2383 45),(R Z4752 u20 20),Z7082⟩,⟨(R u93 Z1083 93),(R Z2731 u125 125),(R (R (R Z5369 u20 20) u32 32) u56 56),(R (R Z7612 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1654 u88 88) u92 92) u128 128),Z3351,(R Z6054 u88 88)⟩,⟨Z354,Z2174,Z3818,(R (R Z6630 u44 44) u52 52)⟩,⟨(R u80 Z818 80),(R u113 Z2515 113),Z4816,(R Z7181 u44 44)⟩,⟨Z1154,Z2781,(R (R Z5521 u27 27) u32 32),(R Z7782 u52 52)⟩⟩,⟨⟨Z141,Z1818,Z3462,Z6150⟩,⟨Z406,Z2269,Z4134,(R Z6858 u104 104)⟩,⟨(R (R Z907 u20 20) u26 26),Z2575,(R Z4894 u56 56),(R Z7489 u88 88)⟩,⟨(R u93 Z1287 93),(R u127 (R u103 Z2830 103) 127),(R (R Z5648 u26 26) u56 56),(R u93 Z1287 93)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u93 Z1491 93),Z2992,(R (R Z5734 u32 32) u56 56)⟩,⟨Z261,(R u34 Z1943 34),Z3620,(R Z6378 u52 52)⟩,⟨(R u12 Z567 12),(R u45 Z2336 45),(R Z4536 u32 32),(R (R Z6979 u58 58) u88 88)⟩,⟨Z1018,(R Z2676 u124 124),(R Z5313 u20 20),(R (R Z7543 u58 58) u104 104)⟩⟩,⟨⟨(R u34 (R u1 Z44 1) 34),(R u93 Z1535 93),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z5994⟩,⟨Z308,Z2045,Z3715,(R (R Z6482 u58 58) u88 88)⟩,⟨Z724,(R (R Z2457 u16 16) u44 44),(R Z4768 u20 20),(R Z7088 u44 44)⟩,⟨Z1108,Z2762,(R Z5433 u26 26),(R (R (R Z7660 u44 44) u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z101 1),(R u34 Z1723 34),Z3359,(R Z6078 u52 52)⟩,⟨Z360,(R Z2188 u98 98),Z3866,(R Z6772 u44 44)⟩,⟨(R u80 (R Z825 u76 76) 80),(R u113 Z2519 113),(R (R Z4834 u26 26) u56 56),(R Z7259 u52 52)⟩,⟨Z1172,Z2787,(R Z5547 u56 56),(R (R Z7799 u44 44) u104 104)⟩⟩,⟨⟨Z177,(R u34 Z1831 34),Z3488,Z6198⟩,⟨Z466,(R (R Z2291 u76 76) u124 124),(R (R Z4270 u20 20) u32 32),(R Z6869 u52 52)⟩,⟨Z923,(R u113 Z2602 113),(R Z5138 u32 32),(R Z7495 u52 52)⟩,⟨(R Z1356 u92 92),Z2867,(R (R Z5657 u27 27) u32 32),(R Z1356 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u93 Z1499 93) u125 125),(R u127 Z3037 127),(R (R Z5743 u32 32) u56 56)⟩,⟨Z270,(R Z1974 u104 104),Z3639,Z6414⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 Z2357 109),Z4553,Z7004⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z2680 u124 124),(R (R Z5323 u20 20) u56 56),(R (R Z7554 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z64 65),(R u93 Z1581 93),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z6010⟩,⟨(R Z324 u39 39),(R u45 Z2084 45),Z3756,Z6582⟩,⟨(R Z776 u111 111),(R u49 Z2491 49),(R Z4785 u20 20),(R (R Z7110 u88 88) u104 104)⟩,⟨Z1139,Z2769,(R Z5455 u32 32),(R (R (R Z7664 u58 58) u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z117 65),Z1765,Z3382,(R Z6094 u59 59)⟩,⟨Z369,(R (R Z2214 u44 44) u59 59),Z3881,(R Z6820 u88 88)⟩,⟨(R u80 (R Z829 u76 76) 80),(R u49 Z2529 49),(R Z4849 u32 32),Z7311⟩,⟨(R Z1197 u88 88),(R u127 Z2818 127),(R (R (R Z5604 u26 26) u32 32) u56 56),(R (R Z7809 u58 58) u104 104)⟩⟩,⟨⟨Z186,Z1864,Z3498,Z6214⟩,⟨Z504,(R u109 Z2314 109),(R Z4318 u26 26),(R Z6925 u44 44)⟩,⟨Z929,(R u113 Z2612 113),(R Z5153 u56 56),(R (R Z7505 u44 44) u88 88)⟩,⟨Z1405,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R Z5668 u27 27) u56 56),Z1405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z1411 u92 92),(R Z2942 u125 125),(R Z5712 u32 32)⟩,⟨(R Z192 u76 76),(R u109 (R u103 Z1899 103) 109),Z3536,(R Z6262 u104 104)⟩,⟨(R u12 Z519 12),(R u109 Z2326 109),Z4388,(R Z6952 u44 44)⟩,⟨(R Z959 u20 20),(R u113 Z2617 113),(R (R Z5254 u27 27) u56 56),(R Z7532 u44 44)⟩⟩,⟨⟨Z35,(R u93 Z1528 93),(R Z3049 u124 124),(R Z5848 u56 56)⟩,⟨Z292,(R u103 Z2022 103),Z3649,Z6434⟩,⟨(R u109 (R u93 Z664 93) 109),(R u109 Z2363 109),(R Z4694 u56 56),(R Z7017 u44 44)⟩,⟨(R u29 Z1044 29),(R u113 Z2714 113),(R (R (R Z5352 u20 20) u27 27) u32 32),(R (R Z7606 u52 52) u104 104)⟩⟩,⟨⟨Z88,(R u127 (R u93 Z1592 93) 127),Z3325,Z6038⟩,⟨(R u103 Z336 103),Z2136,Z3811,(R (R Z6606 u52 52) u104 104)⟩,⟨(R u80 Z812 80),(R u113 Z2510 113),Z4803,(R Z7147 u104 104)⟩,⟨(R Z1145 u88 88),Z2776,(R Z5504 u56 56),(R Z7771 u104 104)⟩⟩,⟨⟨(R u65 Z128 65),(R u103 Z1808 103),Z3452,Z6134⟩,⟨(R u80 Z384 80),Z2229,Z4016,(R Z6853 u58 58)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2553 113),Z4859,(R (R Z7336 u44 44) u88 88)⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),(R u127 (R u103 Z2827 103) 127),(R (R Z5621 u26 26) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u93 Z1487 93),Z2989,(R Z5719 u32 32)⟩,⟨(R u65 Z226 65),(R u34 Z1936 34),Z3547,(R Z6354 u88 88)⟩,⟨(R Z561 u76 76),(R u45 Z2332 45),(R Z4514 u32 32),(R Z6963 u104 104)⟩,⟨Z985,Z2670,(R Z5273 u56 56),(R (R Z7540 u52 52) u104 104)⟩⟩,⟨⟨(R u1 Z40 1),(R u93 Z1532 93),(R (R Z3206 u125 125) u128 128),Z5974⟩,⟨Z298,(R (R (R u103 Z2028 103) u104 104) u111 111),Z3691,(R (R Z6470 u52 52) u88 88)⟩,⟨(R Z695 u16 16),(R u45 Z2386 45),Z4758,(R Z7083 u88 88)⟩,⟨Z1091,Z2734,(R Z5373 u20 20),(R (R Z7652 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z92 1),(R u113 (R u65 Z1701 65) 113),Z3352,Z6066⟩,⟨Z356,Z2178,Z3825,(R Z6654 u52 52)⟩,⟨(R u80 Z819 80),(R u113 Z2516 113),(R Z4822 u56 56),Z7206⟩,⟨Z1155,Z2782,(R (R Z5528 u27 27) u56 56),(R (R Z7784 u52 52) u58 58)⟩⟩,⟨⟨(R u12 Z159 12),(R u34 Z1819 34),Z3463,Z6154⟩,⟨(R u1 Z408 1),Z2273,(R Z4146 u32 32),(R (R Z6860 u58 58) u104 104)⟩,⟨(R Z908 u26 26),(R u49 Z2587 49),(R Z4899 u56 56),Z7492⟩,⟨Z1353,(R u127 Z2831 127),(R (R Z5653 u27 27) u32 32),Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u93 Z1493 93),(R Z2993 u124 124),(R Z5736 u32 32)⟩,⟨Z262,(R (R Z1971 u98 98) u104 104),Z3632,Z6382⟩,⟨(R u28 (R u12 Z568 12) 28),(R u45 Z2338 45),(R (R Z4538 u32 32) u56 56),(R Z7001 u104 104)⟩,⟨Z1019,Z2677,(R (R Z5316 u20 20) u32 32),(R (R Z7544 u59 59) u104 104)⟩⟩,⟨⟨(R u34 (R u1 Z45 1) 34),(R u93 Z1536 93),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z5998 u104 104)⟩,⟨Z321,(R (R Z2053 u39 39) u56 56),Z3716,(R (R Z6486 u59 59) u88 88)⟩,⟨(R Z747 u16 16),(R u80 Z2474 80),Z4774,(R Z7089 u52 52)⟩,⟨Z1111,Z2763,(R Z5434 u26 26),(R (R (R Z7661 u52 52) u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z104 1),(R u34 (R Z1734 u33 33) 34),Z3373,Z6082⟩,⟨Z363,Z2189,Z3868,(R Z6773 u52 52)⟩,⟨(R u80 (R Z826 u76 76) 80),(R u113 Z2521 113),(R Z4839 u27 27),(R (R Z7266 u52 52) u104 104)⟩,⟨Z1193,(R (R Z2810 u39 39) u56 56),(R Z5555 u56 56),(R (R (R Z7800 u44 44) u58 58) u104 104)⟩⟩,⟨⟨Z179,Z1852,Z3489,(R Z6202 u104 104)⟩,⟨(R u12 Z472 12),(R (R Z2292 u76 76) u124 124),(R Z4280 u20 20),(R (R Z6871 u52 52) u58 58)⟩,⟨Z924,(R u113 Z2603 113),(R (R Z5144 u32 32) u56 56),(R Z7499 u59 59)⟩,⟨(R Z1357 u92 92),(R (R Z2887 u104 104) u128 128),(R (R Z5658 u27 27) u32 32),(R Z1357 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1500,(R u127 Z3038 127),(R (R Z5748 u32 32) u56 56)⟩,⟨Z277,(R Z1975 u98 98),Z3641,(R Z6418 u104 104)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2358 109),Z4556,(R (R Z7009 u44 44) u104 104)⟩,⟨(R (R Z1037 u88 88) u92 92),Z2681,(R (R Z5329 u20 20) u32 32),(R (R Z7555 u52 52) u59 59)⟩⟩,⟨⟨(R u65 Z66 65),(R u93 Z1582 93),(R u64 (R u60 Z3276 60) 64),Z6014⟩,⟨(R Z325 u39 39),(R u109 Z2115 109),Z3758,Z6586⟩,⟨(R u80 Z805 80),(R u49 (R Z2505 u33 33) 49),(R (R Z4788 u20 20) u32 32),(R Z7138 u44 44)⟩,⟨Z1140,Z2772,(R (R Z5460 u32 32) u56 56),(R (R (R Z7667 u44 44) u52 52) u88 88)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1788 u33 33) u39 39),Z3384,Z6106⟩,⟨Z372,Z2218,(R Z3988 u20 20),(R (R Z6821 u88 88) u104 104)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u49 (R u34 Z2532 34) 49),(R Z4850 u32 32),(R Z7312 u104 104)⟩,⟨(R Z1198 u88 88),(R u103 Z2819 103),(R (R Z5606 u26 26) u32 32),(R Z1198 u88 88)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z1865 u98 98) u104 104),Z3500,Z6218⟩,⟨Z505,(R u109 Z2315 109),(R Z4326 u32 32),Z6946⟩,⟨Z932,(R u113 Z2613 113),(R Z5188 u56 56),(R (R Z7506 u52 52) u88 88)⟩,⟨Z1406,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R Z5694 u27 27) u56 56),Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u93 Z1484 93),Z2978,(R (R Z5713 u32 32) u56 56)⟩,⟨(R Z193 u76 76),(R u109 (R u103 Z1911 103) 109),Z3542,Z6274⟩,⟨Z557,(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z4450 u26 26),(R Z6953 u52 52)⟩,⟨(R (R Z960 u20 20) u27 27),Z2661,(R Z5258 u32 32),(R Z7533 u52 52)⟩⟩,⟨⟨(R u1 Z36 1),(R u93 Z1529 93),(R u45 (R u29 Z3115 29) 45),(R Z5858 u56 56)⟩,⟨Z294,(R (R (R u103 Z2024 103) u104 104) u111 111),Z3651,(R Z6458 u88 88)⟩,⟨Z671,(R u109 Z2364 109),(R Z4696 u56 56),Z7039⟩,⟨(R u93 Z1070 93),(R u113 Z2719 113),(R (R Z5353 u20 20) u27 27),(R Z7607 u104 104)⟩⟩,⟨⟨(R u1 Z89 1),(R u127 (R u93 Z1594 93) 127),Z3327,Z6046⟩,⟨Z347,(R (R Z2159 u44 44) u58 58),Z3813,(R Z6610 u104 104)⟩,⟨(R u80 Z813 80),(R u113 Z2511 113),Z4804,(R Z7148 u104 104)⟩,⟨(R Z1147 u88 88),Z2778,(R (R Z5510 u26 26) u32 32),(R (R Z7773 u58 58) u104 104)⟩⟩,⟨⟨(R u65 Z129 65),(R u103 Z1809 103),Z3458,(R Z6138 u104 104)⟩,⟨(R u80 Z390 80),Z2235,(R Z4034 u56 56),(R (R Z6856 u44 44) u104 104)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2555 113),Z4862,(R Z7364 u52 52)⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),(R u127 Z2828 127),(R (R Z5639 u26 26) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u93 Z1489 93),Z2990,(R (R Z5721 u32 32) u56 56)⟩,⟨Z247,(R u34 Z1937 34),Z3550,Z6366⟩,⟨(R Z562 u76 76),(R u45 Z2333 45),(R Z4518 u32 32),(R Z6973 u88 88)⟩,⟨Z986,Z2673,(R Z5281 u56 56),(R Z7541 u104 104)⟩⟩,⟨⟨(R u1 Z41 1),(R u93 Z1533 93),(R (R Z3207 u125 125) u128 128),Z5978⟩,⟨Z299,Z2041,Z3707,(R Z6474 u88 88)⟩,⟨(R u80 Z708 80),(R u45 Z2395 45),Z4759,Z7086⟩,⟨Z1095,Z2754,(R (R Z5378 u20 20) u56 56),(R (R Z7653 u44 44) u88 88)⟩⟩,⟨⟨(R u1 Z99 1),(R u113 (R u65 Z1704 65) 113),Z3353,(R Z6070 u104 104)⟩,⟨Z357,(R Z2186 u98 98),Z3830,(R Z6658 u52 52)⟩,⟨(R u80 Z823 80),(R u113 Z2517 113),(R Z4828 u26 26),(R Z7207 u104 104)⟩,⟨Z1158,Z2783,(R (R Z5538 u32 32) u56 56),(R (R (R Z7797 u44 44) u52 52) u104 104)⟩⟩,⟨⟨(R Z164 u20 20),(R u34 Z1822 34),Z3464,Z6182⟩,⟨(R u65 Z434 65),Z2279,Z4156,(R (R Z6863 u44 44) u52 52)⟩,⟨Z920,(R u49 Z2588 49),Z5093,(R Z7493 u104 104)⟩,⟨(R Z1354 u92 92),(R u103 Z2832 103),(R (R Z5654 u27 27) u32 32),(R Z1354 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u93 Z1494 93),(R Z2994 u124 124),(R (R Z5739 u32 32) u56 56)⟩,⟨Z263,(R (R Z1972 u98 98) u104 104),Z3633,Z6386⟩,⟨(R u28 (R u12 Z573 12) 28),(R u45 Z2339 45),(R (R Z4540 u32 32) u56 56),(R Z7002 u44 44)⟩,⟨Z1025,(R Z2678 u124 124),(R Z5318 u20 20),(R (R Z7546 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z62 65),(R u29 Z1567 29),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z6002 u44 44)⟩,⟨(R Z322 u39 39),(R (R Z2055 u39 39) u56 56),Z3718,(R Z6570 u104 104)⟩,⟨(R Z748 u16 16),(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z4780 u56 56),(R Z7092 u58 58)⟩,⟨Z1114,Z2764,(R (R Z5439 u26 26) u56 56),(R (R Z7662 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z115 65),(R u34 (R Z1735 u33 33) 34),Z3375,Z6086⟩,⟨Z365,(R (R Z2212 u44 44) u59 59),Z3875,(R Z6798 u104 104)⟩,⟨(R u80 Z827 80),Z2522,(R Z4840 u27 27),Z7307⟩,⟨(R Z1195 u88 88),(R u127 Z2815 127),(R Z5582 u56 56),(R (R Z7803 u52 52) u104 104)⟩⟩,⟨⟨Z180,Z1853,Z3491,(R Z6206 u44 44)⟩,⟨Z491,(R (R Z2293 u76 76) u124 124),Z4314,Z6887⟩,⟨Z926,(R u113 Z2604 113),(R Z5146 u32 32),(R Z7503 u88 88)⟩,⟨Z1358,(R (R Z2889 u88 88) u104 104),(R (R (R Z5659 u27 27) u32 32) u56 56),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u29 Z1508 29),(R u127 Z3042 127),(R Z5775 u56 56)⟩,⟨Z286,(R (R Z1976 u98 98) u104 104),Z3642,(R Z6422 u44 44)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 Z2360 109),Z4565,(R (R Z7010 u52 52) u104 104)⟩,⟨(R Z1039 u92 92),(R u49 Z2682 49),(R Z5330 u20 20),(R (R Z7570 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z67 65),(R u127 (R u93 Z1583 93) 127),Z3318,(R Z6018 u58 58)⟩,⟨(R u103 Z330 103),(R u109 Z2116 109),Z3759,(R Z6590 u58 58)⟩,⟨(R u80 Z806 80),(R u113 Z2506 113),(R Z4790 u20 20),(R Z7139 u52 52)⟩,⟨(R Z1142 u88 88),Z2773,(R Z5462 u32 32),(R (R Z7679 u58 58) u88 88)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1789 u33 33),Z3385,Z6114⟩,⟨(R Z377 u16 16),Z2223,Z3994,(R Z6849 u44 44)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2549 113),(R Z4853 u32 32),(R Z7313 u44 44)⟩,⟨(R Z1199 u88 88),(R u127 (R u103 Z2821 103) 127),(R Z5608 u26 26),(R Z1199 u88 88)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z1866 u98 98) u104 104),Z3501,Z6238⟩,⟨(R Z507 u76 76),(R u109 Z2317 109),Z4334,(R Z6947 u88 88)⟩,⟨Z934,(R u113 Z2614 113),(R (R Z5204 u20 20) u56 56),(R Z7508 u88 88)⟩,⟨(R Z1407 u92 92),Z2893,(R (R Z5698 u27 27) u56 56),(R Z1407 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u93 Z1485 93),Z2979,(R Z5715 u32 32)⟩,⟨(R u1 Z195 1),(R u109 (R u103 Z1912 103) 109),Z3545,Z6278⟩,⟨(R Z559 u76 76),(R u45 Z2330 45),(R Z4462 u26 26),(R Z6956 u58 58)⟩,⟨(R Z962 u27 27),Z2666,(R (R Z5264 u32 32) u56 56),Z7534⟩⟩,⟨⟨(R u1 Z38 1),(R u93 Z1530 93),(R Z3183 u58 58),Z5954⟩,⟨Z295,(R (R (R u103 Z2025 103) u104 104) u111 111),Z3689,(R (R Z6462 u88 88) u104 104)⟩,⟨(R Z693 u16 16),(R u109 Z2365 109),(R Z4716 u56 56),Z7054⟩,⟨(R u93 Z1077 93),(R u113 Z2720 113),(R (R (R Z5359 u20 20) u27 27) u56 56),(R Z7608 u104 104)⟩⟩,⟨⟨(R u1 Z90 1),(R u127 (R u93 Z1595 93) 127),Z3333,Z6050⟩,⟨Z353,Z2165,Z3816,(R Z6614 u104 104)⟩,⟨(R u80 Z817 80),(R u113 Z2513 113),(R Z4809 u56 56),(R (R Z7152 u44 44) u52 52)⟩,⟨Z1148,Z2780,(R (R Z5517 u26 26) u56 56),(R (R Z7776 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z130 65),Z1815,Z3460,(R Z6146 u52 52)⟩,⟨(R (R Z402 u88 88) u104 104),(R Z2237 u111 111),(R Z4036 u56 56),(R (R Z6857 u52 52) u104 104)⟩,⟨(R Z906 u20 20),(R u113 Z2557 113),(R Z4890 u56 56),(R (R Z7371 u52 52) u104 104)⟩,⟨(R u93 Z1281 93),(R u103 Z2829 103),(R (R Z5643 u26 26) u56 56),(R u93 Z1281 93)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u93 Z1490 93),Z2991,(R Z5723 u32 32)⟩,⟨Z255,Z1940,Z3613,(R Z6374 u44 44)⟩,⟨(R Z563 u76 76),(R u45 Z2335 45),(R Z4534 u32 32),(R (R Z6974 u88 88) u104 104)⟩,⟨Z988,(R Z2675 u124 124),(R Z5308 u56 56),(R Z7542 u104 104)⟩⟩,⟨⟨(R u34 (R u1 Z42 1) 34),(R u93 Z1534 93),(R (R Z3208 u125 125) u128 128),(R Z5982 u88 88)⟩,⟨Z300,Z2043,Z3708,(R Z6478 u88 88)⟩,⟨Z722,Z2435,(R Z4764 u56 56),(R Z7087 u104 104)⟩,⟨Z1107,(R Z2757 u56 56),Z5422,(R Z7655 u88 88)⟩⟩,⟨⟨(R u1 Z100 1),(R u113 (R u65 Z1705 65) 113),Z3357,(R Z6074 u44 44)⟩,⟨Z359,(R Z2187 u98 98),Z3854,(R Z6757 u44 44)⟩,⟨(R u80 (R Z824 u76 76) 80),(R u113 Z2518 113),(R Z4829 u26 26),(R Z7209 u52 52)⟩,⟨Z1167,Z2785,(R Z5540 u32 32),(R (R Z7798 u44 44) u104 104)⟩⟩,⟨⟨Z173,Z1825,Z3465,(R Z6186 u88 88)⟩,⟨Z459,(R Z2290 u76 76),(R (R Z4262 u20 20) u26 26),(R (R Z6866 u44 44) u58 58)⟩,⟨Z921,(R u49 Z2591 49),(R (R Z5123 u26 26) u56 56),(R Z7494 u44 44)⟩,⟨(R Z1355 u92 92),(R u127 (R u103 Z2833 103) 127),(R (R Z5656 u27 27) u32 32),(R Z1355 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u93 Z1496 93),(R Z2996 u124 124),(R Z5741 u32 32)⟩,⟨Z267,(R (R Z1973 u98 98) u104 104),Z3635,(R Z6402 u88 88)⟩,⟨(R u28 (R u12 Z579 12) 28),(R u109 Z2356 109),(R Z4546 u32 32),(R Z7003 u52 52)⟩,⟨Z1031,(R Z2679 u124 124),(R Z5320 u20 20),(R Z7552 u52 52)⟩⟩,⟨⟨(R u65 Z63 65),(R u93 Z1580 93),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z6006 u52 52)⟩,⟨(R Z323 u39 39),Z2083,Z3719,(R Z6578 u52 52)⟩,⟨(R u80 Z755 80),(R u49 Z2490 49),(R Z4784 u20 20),(R Z7099 u104 104)⟩,⟨Z1128,Z2768,(R (R Z5450 u27 27) u56 56),(R (R Z7663 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z116 65),(R u34 (R Z1737 u33 33) 34),Z3378,(R Z6090 u58 58)⟩,⟨Z366,(R (R Z2213 u44 44) u59 59),Z3879,(R Z6811 u44 44)⟩,⟨(R u80 (R Z828 u76 76) 80),(R u49 (R u34 Z2528 34) 49),(R (R Z4845 u27 27) u56 56),(R Z7308 u88 88)⟩,⟨(R Z1196 u88 88),(R u103 Z2816 103),(R (R (R Z5587 u26 26) u27 27) u32 32),(R (R (R Z7805 u52 52) u58 58) u104 104)⟩⟩,⟨⟨Z183,Z1854,Z3495,(R Z6210 u52 52)⟩,⟨Z502,(R u45 Z2302 45),Z4316,(R Z6893 u104 104)⟩,⟨Z927,(R u113 Z2605 113),Z5148,(R (R Z7504 u88 88) u104 104)⟩,⟨(R Z1359 u92 92),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z5661 u27 27) u32 32),(R Z1359 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u29 Z1510 29),(R u127 Z3043 127),(R Z5803 u56 56)⟩,⟨Z288,(R u103 Z2015 103),Z3644,(R Z6426 u52 52)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u109 Z2361 109),(R Z4576 u56 56),(R Z7011 u104 104)⟩,⟨(R (R Z1040 u88 88) u92 92),(R u113 Z2708 113),(R (R (R Z5341 u20 20) u26 26) u32 32),(R Z7598 u44 44)⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1590 93),Z3319,(R Z6022 u59 59)⟩,⟨(R u103 Z333 103),(R u109 Z2121 109),Z3763,(R Z6594 u59 59)⟩,⟨(R u80 Z807 80),(R u113 Z2508 113),(R Z4793 u20 20),(R (R Z7145 u44 44) u104 104)⟩,⟨(R Z1143 u88 88),Z2774,Z5464,(R (R Z7769 u44 44) u104 104)⟩⟩,⟨⟨(R u65 Z126 65),(R u103 Z1796 103),Z3395,Z6118⟩,⟨Z380,Z2224,Z3996,(R Z6850 u52 52)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2550 113),(R Z4854 u32 32),(R Z7314 u52 52)⟩,⟨Z1204,(R u127 Z2822 127),(R (R Z5613 u26 26) u56 56),Z1204⟩⟩,⟨⟨Z190,(R (R Z1867 u98 98) u104 104),Z3505,Z6242⟩,⟨Z512,(R u109 Z2322 109),Z4336,Z6950⟩,⟨Z936,(R u113 Z2615 113),(R (R Z5243 u26 26) u56 56),(R (R Z7509 u58 58) u88 88)⟩,⟨(R Z1408 u92 92),(R u113 Z2921 113),(R (R Z5703 u27 27) u56 56),(R Z1408 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14924 ok14924)
